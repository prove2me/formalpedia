-- Prove2me | solution 1 for FullNonlocality.equal_tail_remark
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:00:25.991531+00:00
-- url     : https://prove2.me/submissions/d335dd07-8d99-4b95-a6b5-215db028dff8

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Theorems.hex_13.hex_a3.Thm_FullNonlocality_lc_criterion

set_option autoImplicit false

open Matrix
open scoped Kronecker

open FullNonlocality
open BellDetEff.TwoParty

namespace R3Aux

variable {d : ℕ}

/-- `p_Q(a,b|x,y)` for the Schmidt state, as an explicit double sum. -/
lemma trace_formula (lam : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((A ⊗ₖ B) * pureState (schmidtVec lam)).trace =
      ∑ i, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) * (A i k * B i k) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecMulVec_apply,
    Matrix.kroneckerMap_apply, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [schmidtVec]; ring
    · intro l _ hl
      simp [schmidtVec, Ne.symm hl]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    simp [schmidtVec, Ne.symm hj]
  · simp

/-- For a Hermitian idempotent `P`: `P = P† P` entrywise. -/
lemma proj_entry {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian ∧ P * P = P) (i k : Fin d) :
    P i k = ∑ j, star (P j i) * P j k := by
  have h1 : P i k = (P * P) i k := by rw [hP.2]
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hP.1.apply i j]

/-- Diagonal entries of a projector: `P_ii = ∑_j |P_ji|²`. -/
lemma proj_diag {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian ∧ P * P = P) (i : Fin d) :
    P i i = ((∑ j, ‖P j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [proj_entry hP i i]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma herm_norm {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (i k : Fin d) :
    ‖P i k‖ = ‖P k i‖ := by
  rw [← hP.apply i k, norm_star]

/-- `|P_{i0}|² ≤ P_{00} P_{ii}` for a projector. -/
lemma proj_offdiag {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian ∧ P * P = P)
    (i i0 : Fin d) :
    ‖P i i0‖ ^ 2 ≤ (∑ j, ‖P j i0‖ ^ 2) * (∑ j, ‖P j i‖ ^ 2) := by
  have h1 : ‖P i i0‖ ≤ Real.sqrt (∑ j, ‖P j i‖ ^ 2) * Real.sqrt (∑ j, ‖P j i0‖ ^ 2) := by
    rw [proj_entry hP i i0]
    calc ‖∑ j, star (P j i) * P j i0‖ ≤ ∑ j, ‖star (P j i) * P j i0‖ := norm_sum_le _ _
      _ = ∑ j, ‖P j i‖ * ‖P j i0‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_star]
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h0 : 0 ≤ ‖P i i0‖ := norm_nonneg _
  have hA : 0 ≤ ∑ j, ‖P j i‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have hB : 0 ≤ ∑ j, ‖P j i0‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  calc ‖P i i0‖ ^ 2 ≤ (Real.sqrt (∑ j, ‖P j i‖ ^ 2) * Real.sqrt (∑ j, ‖P j i0‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = (∑ j, ‖P j i‖ ^ 2) * (∑ j, ‖P j i0‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    _ = _ := by ring

/-- The matrix `M_{ij} = ∑_l √λ_l A_{il} B_{jl}` (the vector `(A ⊗ B)|ψ⟩`). -/
noncomputable def Mvec (lam : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℂ :=
  ∑ l, (Real.sqrt (lam l) : ℂ) * (A i l * B j l)

/-- `Tr[(A ⊗ B)|ψ⟩⟨ψ|] = ∑_{ij} |M_{ij}|²` for projectors `A`, `B`. -/
lemma T_eq (lam : Fin d → ℝ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian ∧ A * A = A) (hB : B.IsHermitian ∧ B * B = B) :
    ∑ k, ∑ l, ((Real.sqrt (lam k) : ℂ) * Real.sqrt (lam l)) * (A k l * B k l) =
      ∑ i, ∑ j, star (Mvec lam A B i j) * Mvec lam A B i j := by
  have e : ∀ k l, ((Real.sqrt (lam k) : ℂ) * Real.sqrt (lam l)) * (A k l * B k l) =
      ∑ i, ∑ j, star ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) *
        ((Real.sqrt (lam l) : ℂ) * (A i l * B j l)) := by
    intro k l
    rw [proj_entry hA k l, proj_entry hB k l, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [e]
  have e2 : ∀ i j, star (Mvec lam A B i j) * Mvec lam A B i j =
      ∑ k, ∑ l, star ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) *
        ((Real.sqrt (lam l) : ℂ) * (A i l * B j l)) := by
    intro i j
    simp only [Mvec, star_sum]
    rw [Finset.sum_mul_sum]
  simp only [e2]
  calc _ = ∑ k, ∑ i, ∑ l, ∑ j, star ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) *
        ((Real.sqrt (lam l) : ℂ) * (A i l * B j l)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, star ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) *
        ((Real.sqrt (lam l) : ℂ) * (A i l * B j l)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, star ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) *
        ((Real.sqrt (lam l) : ℂ) * (A i l * B j l)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real part of `Tr[(A ⊗ B)|ψ⟩⟨ψ|]`. -/
lemma re_T (lam : Fin d → ℝ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian ∧ A * A = A) (hB : B.IsHermitian ∧ B * B = B) :
    ((A ⊗ₖ B) * pureState (schmidtVec lam)).trace.re =
      ∑ i, ∑ j, ‖Mvec lam A B i j‖ ^ 2 := by
  rw [trace_formula, T_eq lam hA hB]
  simp only [star_mul_self_eq, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Cauchy–Schwarz: `|∑_k √λ_k A_{0k} B_{0k}|² ≤ A_{00} B_{00} Tr[(A ⊗ B)|ψ⟩⟨ψ|]`. -/
lemma cs_bound (lam : Fin d → ℝ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian ∧ A * A = A) (hB : B.IsHermitian ∧ B * B = B) (i0 : Fin d) :
    ‖∑ k, (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k)‖ ≤
      Real.sqrt ((∑ j, ‖A j i0‖ ^ 2) * (∑ j, ‖B j i0‖ ^ 2)) *
        Real.sqrt (∑ i, ∑ j, ‖Mvec lam A B i j‖ ^ 2) := by
  have hV : ∑ k, (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k) =
      ∑ i, ∑ j, star (A i i0 * B j i0) * Mvec lam A B i j := by
    have e : ∀ k, (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k) =
        ∑ i, ∑ j, star (A i i0 * B j i0) * ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) := by
      intro k
      rw [proj_entry hA i0 k, proj_entry hB i0 k, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      ring
    simp only [e, Mvec, Finset.mul_sum]
    calc _ = ∑ i, ∑ k, ∑ j, star (A i i0 * B j i0) *
          ((Real.sqrt (lam k) : ℂ) * (A i k * B j k)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hV]
  calc ‖∑ i, ∑ j, star (A i i0 * B j i0) * Mvec lam A B i j‖
      ≤ ∑ i, ‖∑ j, star (A i i0 * B j i0) * Mvec lam A B i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (A i i0 * B j i0) * Mvec lam A B i j‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ p : Fin d × Fin d, (‖A p.1 i0‖ * ‖B p.2 i0‖) * ‖Mvec lam A B p.1 p.2‖ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_star, norm_mul]
    _ ≤ Real.sqrt (∑ p : Fin d × Fin d, (‖A p.1 i0‖ * ‖B p.2 i0‖) ^ 2) *
          Real.sqrt (∑ p : Fin d × Fin d, ‖Mvec lam A B p.1 p.2‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        congr 1
        · congr 1
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        · rw [Fintype.sum_prod_type]

/-- The elementary inequality behind (G1)/(35). -/
lemma final_ineq (l0 l1 s t mA mB : ℝ)
    (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (hs : 1 / mA ≤ s) (ht : 1 / mB ≤ t)
    (hs1 : s ≤ 1) (ht1 : t ≤ 1) :
    (Real.sqrt l0 - Real.sqrt l1 * Real.sqrt ((mA - 1) * (mB - 1))) / Real.sqrt (mA * mB) ≤
      Real.sqrt l0 * (Real.sqrt s * Real.sqrt t) -
        Real.sqrt l1 * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) := by
  have hP : 0 < Real.sqrt (mA * mB) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hP]
  have hsm : 1 ≤ s * mA := by
    rw [div_le_iff₀ (by linarith)] at hs; linarith
  have htm : 1 ≤ t * mB := by
    rw [div_le_iff₀ (by linarith)] at ht; linarith
  have hs0 : 0 ≤ s := by
    have : 0 < 1 / mA := by positivity
    linarith
  have ht0 : 0 ≤ t := by
    have : 0 < 1 / mB := by positivity
    linarith
  have h1 : 1 ≤ Real.sqrt s * Real.sqrt t * Real.sqrt (mA * mB) := by
    rw [← Real.sqrt_mul hs0, ← Real.sqrt_mul (by positivity), Real.one_le_sqrt]
    nlinarith
  have h2 : Real.sqrt (1 - s) * Real.sqrt (1 - t) * Real.sqrt (mA * mB) ≤
      Real.sqrt ((mA - 1) * (mB - 1)) := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by nlinarith)]
    apply Real.sqrt_le_sqrt
    have ha : (1 - s) * mA ≤ mA - 1 := by nlinarith
    have hb : (1 - t) * mB ≤ mB - 1 := by nlinarith
    have hb0 : 0 ≤ (1 - t) * mB := by nlinarith
    calc (1 - s) * (1 - t) * (mA * mB) = ((1 - s) * mA) * ((1 - t) * mB) := by ring
      _ ≤ (mA - 1) * (mB - 1) := mul_le_mul ha hb hb0 (by linarith)
  have hsl0 := Real.sqrt_nonneg l0
  have hsl1 := Real.sqrt_nonneg l1
  have k1 := mul_le_mul_of_nonneg_left h1 hsl0
  have k2 := mul_le_mul_of_nonneg_left h2 hsl1
  nlinarith

/-- For a projective measurement on `ℂ^d` some outcome has `⟨0|A_a|0⟩ ≥ 1/d`. -/
lemma exists_big {m : ℕ} (hd : 1 ≤ d) (i0 : Fin d) (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hE : IsProjectiveMeas E) : ∃ a, 1 / (d : ℝ) ≤ ∑ j, ‖E a j i0‖ ^ 2 := by
  set s : Fin m → ℝ := fun a => ∑ j, ‖E a j i0‖ ^ 2 with hs
  set τ : Fin m → ℝ := fun a => ∑ i, ∑ j, ‖E a j i‖ ^ 2 with hτ
  have hsum1 : ∑ a, s a = 1 := by
    have h := congrFun (congrFun hE.2 i0) i0
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h
    simp only [fun a => proj_diag (hE.1 a) i0] at h
    exact_mod_cast h
  have hτsum : ∑ a, τ a = d := by
    have h : ∀ i, ∑ a, ∑ j, ‖E a j i‖ ^ 2 = 1 := by
      intro i
      have h := congrFun (congrFun hE.2 i) i
      simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h
      simp only [fun a => proj_diag (hE.1 a) i] at h
      exact_mod_cast h
    simp only [hτ]
    rw [Finset.sum_comm]
    simp [h]
  have hs0 : ∀ a, 0 ≤ s a := fun a => Finset.sum_nonneg fun j _ => by positivity
  have hτ0 : ∀ a, 0 ≤ τ a := fun a => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by positivity
  have hsτ : ∀ a, s a ≤ s a * τ a := by
    intro a
    calc s a = ∑ i, ‖E a i i0‖ ^ 2 := rfl
      _ ≤ ∑ i, s a * ∑ j, ‖E a j i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => proj_offdiag (hE.1 a) i i0
      _ = s a * τ a := by rw [← Finset.mul_sum]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hsum1
    · exact h
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ s
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  refine ⟨a, ?_⟩
  have : (1 : ℝ) ≤ s a * d := by
    calc (1 : ℝ) = ∑ b, s b := hsum1.symm
      _ ≤ ∑ b, s b * τ b := Finset.sum_le_sum fun b _ => hsτ b
      _ ≤ ∑ b, s a * τ b := Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_right (ha b hb) (hτ0 b)
      _ = s a * d := by rw [← Finset.mul_sum, hτsum]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdpos]
  linarith

/-- The key estimate: `Tr[(A ⊗ B)|ψ⟩⟨ψ|] ≥ c²` for projectors with `⟨0|A|0⟩, ⟨0|B|0⟩ ≥ 1/d`. -/
lemma key_bound (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) (hd : 1 ≤ d) (i0 : Fin d)
    (l1 : ℝ) (hl1 : 0 ≤ l1) (htail : ∀ i, i ≠ i0 → lam i ≤ l1)
    (hpos : Real.sqrt l1 * ((d : ℝ) - 1) < Real.sqrt (lam i0))
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian ∧ A * A = A) (hB : B.IsHermitian ∧ B * B = B)
    (hsA : 1 / (d : ℝ) ≤ ∑ j, ‖A j i0‖ ^ 2) (htB : 1 / (d : ℝ) ≤ ∑ j, ‖B j i0‖ ^ 2) :
    ((Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d) ^ 2 ≤
      ((A ⊗ₖ B) * pureState (schmidtVec lam)).trace.re := by
  set s : ℝ := ∑ j, ‖A j i0‖ ^ 2 with hs
  set t : ℝ := ∑ j, ‖B j i0‖ ^ 2 with ht
  set c : ℝ := (Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d with hc
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 < c := by
    rw [hc]; apply div_pos _ hdpos; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsA
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htB
  -- diagonal entries
  have hA00 : A i0 i0 = (s : ℂ) := proj_diag hA i0
  have hB00 : B i0 i0 = (t : ℂ) := proj_diag hB i0
  -- `s ≤ 1`
  have hs1 : s ≤ 1 := by
    have h1 : ‖A i0 i0‖ ^ 2 ≤ s := by
      rw [hs]
      exact Finset.single_le_sum (f := fun j => ‖A j i0‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i0)
    rw [hA00, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    nlinarith
  have ht1 : t ≤ 1 := by
    have h1 : ‖B i0 i0‖ ^ 2 ≤ t := by
      rw [ht]
      exact Finset.single_le_sum (f := fun j => ‖B j i0‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i0)
    rw [hB00, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    nlinarith
  -- row sums
  have hrowA : ∑ k, ‖A i0 k‖ ^ 2 = s := by
    rw [hs]; refine Finset.sum_congr rfl fun k _ => ?_; rw [herm_norm hA.1]
  have hrowB : ∑ k, ‖B i0 k‖ ^ 2 = t := by
    rw [ht]; refine Finset.sum_congr rfl fun k _ => ?_; rw [herm_norm hB.1]
  have hsplitA := Finset.add_sum_erase Finset.univ (fun k => ‖A i0 k‖ ^ 2) (Finset.mem_univ i0)
  have hsplitB := Finset.add_sum_erase Finset.univ (fun k => ‖B i0 k‖ ^ 2) (Finset.mem_univ i0)
  have hnA : ‖A i0 i0‖ ^ 2 = s ^ 2 := by
    rw [hA00, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnB : ‖B i0 i0‖ ^ 2 = t ^ 2 := by
    rw [hB00, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htailA : ∑ k ∈ Finset.univ.erase i0, ‖A i0 k‖ ^ 2 = s * (1 - s) := by
    rw [hrowA, hnA] at hsplitA; linarith
  have htailB : ∑ k ∈ Finset.univ.erase i0, ‖B i0 k‖ ^ 2 = t * (1 - t) := by
    rw [hrowB, hnB] at hsplitB; linarith
  -- lower bound on `V`
  set V := ∑ k, (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k) with hV
  have hVsplit := Finset.add_sum_erase Finset.univ
    (fun k => (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k)) (Finset.mem_univ i0)
  set Hd := (Real.sqrt (lam i0) : ℂ) * (A i0 i0 * B i0 i0) with hHd
  set Tl := ∑ k ∈ Finset.univ.erase i0, (Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k) with hTl
  have hHdn : ‖Hd‖ = Real.sqrt (lam i0) * (s * t) := by
    rw [hHd, hA00, hB00, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hs0, abs_of_pos ht0]
  have hTln : ‖Tl‖ ≤ Real.sqrt l1 * (Real.sqrt (s * (1 - s)) * Real.sqrt (t * (1 - t))) := by
    calc ‖Tl‖ ≤ ∑ k ∈ Finset.univ.erase i0, ‖(Real.sqrt (lam k) : ℂ) * (A i0 k * B i0 k)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.univ.erase i0, Real.sqrt (lam k) * (‖A i0 k‖ * ‖B i0 k‖) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ k ∈ Finset.univ.erase i0, Real.sqrt l1 * (‖A i0 k‖ * ‖B i0 k‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (htail k (Finset.ne_of_mem_erase hk))) (by positivity)
      _ = Real.sqrt l1 * ∑ k ∈ Finset.univ.erase i0, ‖A i0 k‖ * ‖B i0 k‖ := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt l1 * (Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖A i0 k‖ ^ 2) *
            Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖B i0 k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
      _ = _ := by rw [htailA, htailB]
  have hVlow : Real.sqrt (lam i0) * (s * t) -
      Real.sqrt l1 * (Real.sqrt (s * (1 - s)) * Real.sqrt (t * (1 - t))) ≤ ‖V‖ := by
    have hVeq : V = Hd + Tl := by rw [hV, ← hVsplit]
    have htri : ‖Hd‖ - ‖Tl‖ ≤ ‖Hd + Tl‖ := by
      have := norm_sub_le (Hd + Tl) Tl
      simp only [add_sub_cancel_right] at this
      linarith
    rw [hVeq]; linarith
  -- rewrite the lower bound as `√s √t X`
  set X := Real.sqrt (lam i0) * (Real.sqrt s * Real.sqrt t) -
      Real.sqrt l1 * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) with hX
  have hssq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hlow_eq : Real.sqrt (lam i0) * (s * t) -
      Real.sqrt l1 * (Real.sqrt (s * (1 - s)) * Real.sqrt (t * (1 - t))) =
      Real.sqrt s * Real.sqrt t * X := by
    rw [Real.sqrt_mul hs0.le, Real.sqrt_mul ht0.le, hX]
    nth_rewrite 1 [← hssq, ← htsq]
    ring
  -- `X ≥ c`
  have hXc : c ≤ X := by
    have h := final_ineq (lam i0) l1 s t d d hd1 hd1 hsA htB hs1 ht1
    have e1 : Real.sqrt (((d : ℝ) - 1) * ((d : ℝ) - 1)) = (d : ℝ) - 1 :=
      Real.sqrt_mul_self (by linarith)
    have e2 : Real.sqrt ((d : ℝ) * d) = d := Real.sqrt_mul_self hdpos.le
    rw [e1, e2] at h
    rw [hc, hX]; exact h
  -- Cauchy–Schwarz upper bound
  have hcs := cs_bound lam hA hB i0
  rw [← hV] at hcs
  have hT := re_T lam hA hB
  rw [hT]
  set T := ∑ i, ∑ j, ‖Mvec lam A B i j‖ ^ 2 with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  -- combine: `√s √t c ≤ ‖V‖ ≤ √(st) √T`
  have hst : Real.sqrt (s * t) = Real.sqrt s * Real.sqrt t := Real.sqrt_mul hs0.le t
  rw [hst] at hcs
  have hsqpos : 0 < Real.sqrt s * Real.sqrt t := by positivity
  have h1 : Real.sqrt s * Real.sqrt t * c ≤ Real.sqrt s * Real.sqrt t * Real.sqrt T := by
    calc Real.sqrt s * Real.sqrt t * c ≤ Real.sqrt s * Real.sqrt t * X :=
          mul_le_mul_of_nonneg_left hXc hsqpos.le
      _ = _ := hlow_eq.symm
      _ ≤ ‖V‖ := hVlow
      _ ≤ _ := hcs
  have h2 : c ≤ Real.sqrt T := le_of_mul_le_mul_left h1 hsqpos
  calc c ^ 2 ≤ Real.sqrt T ^ 2 := pow_le_pow_left₀ hc0.le h2 2
    _ = T := Real.sq_sqrt hT0

/-- The quantum distribution of the Schmidt state under projective measurements is a
behaviour. -/
lemma isBehaviour (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) {n n' mA mB : ℕ}
    (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ x, IsProjectiveMeas (A x)) (hB : ∀ y, IsProjectiveMeas (B y)) :
    IsBehaviour (quantumBehaviour (pureState (schmidtVec lam)) A B) := by
  constructor
  · intro a b x y
    simp only [quantumBehaviour]
    rw [re_T lam ((hA x).1 a) ((hB y).1 b)]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  · intro x y
    simp only [quantumBehaviour, ← Complex.re_sum, trace_formula]
    have e : ∑ a, ∑ b, ∑ i, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
        (A x a i k * B y b i k) =
        ∑ i, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
          ((∑ a, A x a) i k * (∑ b, B y b) i k) := by
      have e1 : ∀ i k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
          ((∑ a, A x a) i k * (∑ b, B y b) i k) =
          ∑ a, ∑ b, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) * (A x a i k * B y b i k) := by
        intro i k
        rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      simp only [e1]
      calc _ = ∑ a, ∑ i, ∑ b, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
            (A x a i k * B y b i k) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ k, ∑ b, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
            (A x a i k * B y b i k) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ k, ∑ b, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
            (A x a i k * B y b i k) := Finset.sum_comm
        _ = ∑ i, ∑ k, ∑ a, ∑ b, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
            (A x a i k * B y b i k) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [e, (hA x).2, (hB y).2]
    have e2 : ∀ i, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) *
        ((1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) i k) =
        ((lam i : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, mul_one]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam.1 i)]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    simp only [e2]
    rw [← Complex.ofReal_sum, Complex.ofReal_re, hlam.2]

/-- The local-content bound for projective measurements (with a tail bound `λ_i ≤ l1`). -/
lemma lc_bound (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) (hd : 1 ≤ d) (i0 : Fin d)
    (l1 : ℝ) (hl1 : 0 ≤ l1) (htail : ∀ i, i ≠ i0 → lam i ≤ l1)
    (hpos : Real.sqrt l1 * ((d : ℝ) - 1) < Real.sqrt (lam i0))
    {n n' mA mB : ℕ} (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ x, IsProjectiveMeas (A x)) (hB : ∀ y, IsProjectiveMeas (B y)) :
    ((Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d) ^ 2 ≤
      localContent (quantumBehaviour (pureState (schmidtVec lam)) A B) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hc0 : 0 < ((Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d) ^ 2 := by
    apply pow_pos; apply div_pos _ hdpos; linarith
  have hc1 : ((Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d) ^ 2 ≤ 1 := by
    have hl0 : lam i0 ≤ 1 := by
      have := Finset.single_le_sum (f := lam) (fun i _ => hlam.1 i) (Finset.mem_univ i0)
      rw [hlam.2] at this; exact this
    have hsq : Real.sqrt (lam i0) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hl0
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnum0 : 0 ≤ Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1) := by linarith
    have hnum1 : Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ Real.sqrt l1 * ((d : ℝ) - 1) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      linarith
    have hq : (Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d ≤ 1 := by
      rw [div_le_one hdpos]; linarith
    have hq0 : 0 ≤ (Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) - 1)) / d :=
      div_nonneg hnum0 hdpos.le
    nlinarith
  have hα : ∀ x, ∃ a, 1 / (d : ℝ) ≤ ∑ j, ‖A x a j i0‖ ^ 2 := fun x => exists_big hd i0 _ (hA x)
  have hβ : ∀ y, ∃ b, 1 / (d : ℝ) ≤ ∑ j, ‖B y b j i0‖ ^ 2 := fun y => exists_big hd i0 _ (hB y)
  choose α hα using hα
  choose β hβ using hβ
  refine (lc_criterion _).2.2 (isBehaviour lam hlam A B hA hB) α β _ hc0 hc1 ?_
  intro x y
  simp only [quantumBehaviour]
  exact key_bound lam hlam hd i0 l1 hl1 htail hpos ((hA x).1 (α x)) ((hB y).1 (β y))
    (hα x) (hβ y)

end R3Aux

open R3Aux in
/-- Equal-tail remark (arXiv:2604.26605v1, Sec. VI, after Result 3, p. 8): (i) if
`λ_1 = ⋯ = λ_{d−1}`, so that `λ_0 + λ_1 (d − 1) = 1`, the condition `λ_0 > λ_1 (d − 1)²` is
equivalent to `λ_0 > (d − 1)/d`; (ii) for `d = 3` the state
`√λ_0 |00⟩ + √λ_1 (|11⟩ + |22⟩)` (`λ_1 ≥ 0`) with `λ_0 > 2/3` has nonzero local content under
projective measurements (Scarani's numerical observation). Clause (i) holds for all real `λ_0, λ_1`
with `λ_0 + λ_1 (d − 1) = 1`. -/
theorem solution :
    (∀ (d : ℕ) (l0 l1 : ℝ), 2 ≤ d → l0 + l1 * ((d : ℝ) - 1) = 1 →
      (l1 * ((d : ℝ) - 1) ^ 2 < l0 ↔ ((d : ℝ) - 1) / d < l0)) ∧
    (∀ l0 l1 : ℝ, 0 ≤ l1 → l0 + 2 * l1 = 1 → 2 / 3 < l0 →
      ∀ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix (Fin 3) (Fin 3) ℂ)
        (B : Fin n' → Fin mB → Matrix (Fin 3) (Fin 3) ℂ),
        (∀ x, IsProjectiveMeas (A x)) → (∀ y, IsProjectiveMeas (B y)) →
        0 < localContent (quantumBehaviour (pureState (schmidtVec ![l0, l1, l1])) A B)) := by
  refine ⟨?_, ?_⟩
  · intro d l0 l1 hd hsum
    have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hl0 : l0 = 1 - l1 * ((d : ℝ) - 1) := by linarith
    subst hl0
    rw [div_lt_iff₀ (by linarith)]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro l0 l1 hl1 hsum hl0 n n' mA mB A B hA hB
    have hlam : IsSchmidtCoeffs ![l0, l1, l1] := by
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three]; linarith
    have htail : ∀ i : Fin 3, i ≠ 0 → ![l0, l1, l1] i ≤ l1 := by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · simp
      · simp
    have hpos : Real.sqrt l1 * ((3 : ℕ) - 1 : ℝ) < Real.sqrt (![l0, l1, l1] 0) := by
      simp only [Matrix.cons_val_zero]
      have h4 : 4 * l1 < l0 := by linarith
      have e : Real.sqrt l1 * ((3 : ℕ) - 1 : ℝ) = Real.sqrt (4 * l1) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        push_cast; ring
      rw [e]
      exact Real.sqrt_lt_sqrt (by linarith) h4
    have hb := lc_bound ![l0, l1, l1] hlam (by norm_num) 0 l1 hl1 htail hpos A B hA hB
    have hc : 0 < ((Real.sqrt (![l0, l1, l1] 0) - Real.sqrt l1 * ((3 : ℕ) - 1 : ℝ)) /
        (3 : ℕ)) ^ 2 := by
      apply pow_pos
      apply div_pos _ (by norm_num)
      linarith
    exact lt_of_lt_of_le hc hb
