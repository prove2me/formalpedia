-- Prove2me | solution 1 for FullNonlocality.result_appF_qutrit
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:17:09.70176+00:00
-- url     : https://prove2.me/submissions/3f8e7a5c-e468-4c71-98ea-7e3e0544fb10

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas
import Definitions.hex_b6.hex_4d.Def_FullNonlocality_CondOp
import Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable
import Theorems.hex_4c.hex_5b.Thm_FullNonlocality_theorem_2

set_option autoImplicit false

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace JRS

/-- Combinatorial step: `2 ∑_{i≠j} r_i² r_j² ≤ (∑_{i≠j} r_i r_j)²` for `r ≥ 0`. -/
lemma offdiag_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    2 * ∑ p ∈ (Finset.univ : Finset ι).offDiag, (r p.1 * r p.2) ^ 2 ≤
      (∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2) ^ 2 := by
  set s := (Finset.univ : Finset ι).offDiag with hs
  set b : ι × ι → ℝ := fun p => r p.1 * r p.2 with hb
  have hb0 : ∀ p, 0 ≤ b p := fun p => mul_nonneg (hr _) (hr _)
  have hswap : ∀ p, b p.swap = b p := fun p => by simp [hb, mul_comm]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.swap ∈ s := by
    rw [hs, Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
  have hne : p ≠ p.swap := by
    rw [hs, Finset.mem_offDiag] at hp
    intro h; apply hp.2.2; have := congrArg Prod.fst h; simpa using this
  have : b p * b p + b p * b p.swap ≤ ∑ q ∈ s, b p * b q := by
    have hsub : ({p, p.swap} : Finset (ι × ι)) ⊆ s := by
      intro q hq; simp at hq; rcases hq with rfl | rfl
      · exact hp
      · exact hp'
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun q => b p * b q) (fun q _ _ => mul_nonneg (hb0 p) (hb0 q))
    rw [Finset.sum_pair hne] at this
    exact this
  rw [hswap] at this
  have e : 2 * (r p.1 * r p.2) ^ 2 = b p * b p + b p * b p := by simp [hb]; ring
  linarith [e]

/-- The JRS inequality (proof of Cor. 5.3): if `g ≥ 0`, `∑ g = T` and `∑ g² ≤ T²/2`, then
`g_m ≤ (∑_{i≠m} √g_i)²` for every index `m`. -/
lemma jrs_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (T : ℝ) (hT : ∑ i, g i = T) (hsq : ∑ i, g i ^ 2 ≤ T ^ 2 / 2) (m : ι) :
    g m ≤ (∑ i ∈ Finset.univ.erase m, Real.sqrt (g i)) ^ 2 := by
  set s := (Finset.univ : Finset ι).erase m with hs
  set r : ι → ℝ := fun i => if i = m then 0 else Real.sqrt (g i) with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => by simp only [hr]; split_ifs <;> positivity
  have hrs : ∑ i ∈ s, Real.sqrt (g i) = ∑ i, r i := by
    rw [hs, ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
    simp only [hr, if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  have hr2 : ∀ i, r i ^ 2 = if i = m then 0 else g i := by
    intro i; simp only [hr]; split_ifs
    · simp
    · exact Real.sq_sqrt (hg i)
  set S1 := ∑ i, r i ^ 2 with hS1
  set S2 := ∑ i, r i ^ 4 with hS2
  have hsplit : ∀ f : ι → ℝ, f m = 0 → ∑ x, f x + g m = ∑ x ∈ Finset.univ.erase m, f x + g m := by
    intro f hf
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), hf, add_zero]
  have hgsplit : ∑ x, g x = ∑ x ∈ Finset.univ.erase m, g x + g m :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ m)).symm
  have hg2split : ∑ x, g x ^ 2 = ∑ x ∈ Finset.univ.erase m, g x ^ 2 + g m ^ 2 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ m)).symm
  have hS1' : S1 = T - g m := by
    have h1 := hsplit (fun i => r i ^ 2) (by simp [hr])
    have h2 : ∑ x ∈ Finset.univ.erase m, r x ^ 2 = ∑ x ∈ Finset.univ.erase m, g x :=
      Finset.sum_congr rfl fun i hi => by rw [hr2, if_neg (Finset.ne_of_mem_erase hi)]
    rw [← hS1] at h1
    linarith
  have hS2' : S2 + g m ^ 2 = ∑ i, g i ^ 2 := by
    have h1 := hsplit (fun i => r i ^ 4) (by simp [hr])
    have h2 : ∑ x ∈ Finset.univ.erase m, r x ^ 4 = ∑ x ∈ Finset.univ.erase m, g x ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [show r i ^ 4 = (r i ^ 2) ^ 2 by ring, hr2, if_neg (Finset.ne_of_mem_erase hi)]
    rw [← hS2] at h1
    rw [hg2split]
    linarith
  -- `P = (∑ r)² − ∑ r² = ∑_{i≠j} r_i r_j`
  set P := ∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2 with hP
  have hsum_sq : (∑ i, r i) ^ 2 = S1 + P := by
    rw [sq, Finset.sum_mul_sum, hS1, hP]
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union
      (Finset.disjoint_diag_offDiag _)]
    congr 1
    rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun p _ => mul_nonneg (hr0 _) (hr0 _)
  have hoff : ∑ p ∈ (Finset.univ : Finset ι).offDiag, (r p.1 * r p.2) ^ 2 = S1 ^ 2 - S2 := by
    have : S1 ^ 2 = S2 + ∑ p ∈ (Finset.univ : Finset ι).offDiag, (r p.1 * r p.2) ^ 2 := by
      rw [hS1, sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, hS2]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hkey := offdiag_sq r hr0
  rw [hoff, ← hP] at hkey
  -- quadratic inequality for `g m`
  have hq : (g m - S1) ^ 2 ≤ P ^ 2 := by
    have h1 : (T - 2 * S1) ^ 2 ≤ 2 * (S1 ^ 2 - S2) := by
      have : (S2 + g m ^ 2) ≤ T ^ 2 / 2 := by rw [hS2']; exact hsq
      rw [show g m = T - S1 by linarith] at this
      nlinarith
    have : g m - S1 = T - 2 * S1 := by linarith
    rw [this]; linarith
  have hgm : g m - S1 ≤ P := by
    by_contra h
    have h' := lt_of_not_ge h
    nlinarith
  rw [hrs, hsum_sq]; linarith


/-- Quadratic form in eigen-coordinates. -/
noncomputable def Qf {n : ℕ} (μ : Fin n → ℝ) (ζ : Fin n → ℂ) : ℝ :=
  ∑ i, μ i * Complex.normSq (ζ i)

/-- The coordinate form of the dual inequality: if `∑ μ_i |ζ_i|² ≥ ε ∑ |ζ_i|²` on every
hyperplane `∑_i U_{ki} ζ_i = 0` (`U` unitary), then `∑ μ_i g_i ≥ 0` for every diagonal-type
vector `g ≥ 0` with `∑ g = T`, `∑ g² ≤ T²/2`. -/
lemma coord_dual {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (μ : Fin n → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hloc : ∀ k (ζ : Fin n → ℂ), ∑ i, U k i * ζ i = 0 →
      ε * ∑ i, Complex.normSq (ζ i) ≤ Qf μ ζ)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (T : ℝ) (hT : ∑ i, g i = T)
    (hsq : ∑ i, g i ^ 2 ≤ T ^ 2 / 2) : 0 ≤ ∑ i, μ i * g i := by
  by_cases hall : ∀ i, 0 ≤ μ i
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hall i) (hg i)
  push_neg at hall
  obtain ⟨m, hm⟩ := hall
  -- columns of `U` are unit vectors
  have hcol : ∀ j, ∑ k, Complex.normSq (U k j) = 1 := by
    intro j
    have h := congrFun (congrFun hU j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have : ∑ k, (Complex.normSq (U k j) : ℂ) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    exact_mod_cast this
  -- (i) all other eigenvalues are positive
  have hpos : ∀ i, i ≠ m → 0 < μ i := by
    intro i him
    by_contra hle
    have hle' : μ i ≤ 0 := le_of_not_gt hle
    obtain ⟨k, hk⟩ : ∃ k, U k m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have := hcol m
      simp [hcon] at this
    set ζ : Fin n → ℂ := Pi.single i (U k m) - Pi.single m (U k i) with hζ
    have hc : ∑ j, U k j * ζ j = 0 := by
      simp only [hζ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have h1 := hloc k ζ hc
    have hζi : ζ i = U k m := by simp [hζ, him]
    have hζm : ζ m = -U k i := by simp [hζ, Ne.symm him]
    have hζo : ∀ j, j ≠ i → j ≠ m → ζ j = 0 := by
      intro j hji hjm; simp [hζ, hji, hjm]
    have hsum1 : ∑ j, Complex.normSq (ζ j) = Complex.normSq (U k m) + Complex.normSq (U k i) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩)]
      rw [Finset.sum_eq_zero, hζi, hζm, Complex.normSq_neg]
      · ring
      · intro j hj
        rw [hζo j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)]; simp
    have hsum2 : Qf μ ζ = μ i * Complex.normSq (U k m) + μ m * Complex.normSq (U k i) := by
      unfold Qf
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩)]
      rw [Finset.sum_eq_zero, hζi, hζm, Complex.normSq_neg]
      · ring
      · intro j hj
        rw [hζo j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)]; simp
    rw [hsum1, hsum2] at h1
    have hkm : 0 < Complex.normSq (U k m) := Complex.normSq_pos.mpr hk
    have := Complex.normSq_nonneg (U k i)
    nlinarith
  have hμne : ∀ i, μ i ≠ 0 := fun i => by
    by_cases h : i = m
    · rw [h]; exact hm.ne
    · exact (hpos i h).ne'
  -- (ii) the row sums `∑_i |U_{ki}|²/μ_i` are `≤ 0`
  have hrow : ∀ k, ∑ i, Complex.normSq (U k i) / μ i ≤ 0 := by
    intro k
    by_contra hcon
    have hs : 0 < ∑ i, Complex.normSq (U k i) / μ i := lt_of_not_ge hcon
    set sk := ∑ i, Complex.normSq (U k i) / μ i with hsk
    set a := Complex.normSq (U k m) with ha
    set t : ℂ := U k m / (sk : ℂ) with ht
    set ζ : Fin n → ℂ := fun i =>
      (if i = m then 1 else 0) - t * (starRingEnd ℂ (U k i)) / (μ i : ℂ) with hζ
    have hskne : (sk : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hc : ∑ i, U k i * ζ i = 0 := by
      have e1 : ∀ i, U k i * ζ i = (if i = m then U k m else 0) -
          t * ((Complex.normSq (U k i) / μ i : ℝ) : ℂ) := by
        intro i
        simp only [hζ, mul_sub]
        congr 1
        · split_ifs with h <;> simp [h]
        · push_cast
          rw [Complex.normSq_eq_conj_mul_self]
          field_simp [Complex.ofReal_ne_zero.mpr (hμne i)]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ← Finset.mul_sum]
      rw [← Complex.ofReal_sum, ← hsk, ht]
      field_simp
      ring
    have h1 := hloc k ζ hc
    have hζm : ζ m = ((1 - a / (sk * μ m) : ℝ) : ℂ) := by
      simp only [hζ, ht, ha, if_true]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      field_simp [Complex.ofReal_ne_zero.mpr (hμne m)]
    have hζo : ∀ i, i ≠ m → Complex.normSq (ζ i) = a / sk ^ 2 * Complex.normSq (U k i) / μ i ^ 2 := by
      intro i him
      simp only [hζ, if_neg him, zero_sub, Complex.normSq_neg, Complex.normSq_div,
        Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal, ht, ha]
      field_simp
    have hQ : Qf μ ζ = μ m - a / sk := by
      unfold Qf
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), hζm, Complex.normSq_ofReal]
      have e2 : ∑ i ∈ Finset.univ.erase m, μ i * Complex.normSq (ζ i) =
          a / sk ^ 2 * (sk - a / μ m) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hζo i (Finset.ne_of_mem_erase hi)]]
        have e3 : sk = ∑ i ∈ Finset.univ.erase m, Complex.normSq (U k i) / μ i + a / μ m := by
          rw [hsk, ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
        have : ∀ i ∈ Finset.univ.erase m, μ i * (a / sk ^ 2 * Complex.normSq (U k i) / μ i ^ 2) =
            a / sk ^ 2 * (Complex.normSq (U k i) / μ i) := by
          intro i hi; field_simp [hμne i]
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        congr 1
        linarith [e3]
      rw [e2]
      field_simp [hμne m, hs.ne']
      ring
    have h2 : 0 ≤ ε * ∑ i, Complex.normSq (ζ i) :=
      mul_nonneg hε.le (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    have h3 : 0 ≤ a / sk := div_nonneg (Complex.normSq_nonneg _) hs.le
    linarith
  -- `∑ 1/μ_i ≤ 0`
  have hinv : ∑ i, 1 / μ i ≤ 0 := by
    have : ∑ i, 1 / μ i = ∑ k, ∑ i, Complex.normSq (U k i) / μ i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_div, hcol i]
    rw [this]
    exact Finset.sum_nonpos fun k _ => hrow k
  -- (iii) Cauchy–Schwarz and the JRS inequality
  set s := (Finset.univ : Finset (Fin n)).erase m with hs
  have hD : ∑ i ∈ s, 1 / μ i ≤ -(1 / μ m) := by
    have := hinv
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)] at this
    linarith
  have hcs : (∑ i ∈ s, Real.sqrt (g i)) ^ 2 ≤ (∑ i ∈ s, μ i * g i) * (∑ i ∈ s, 1 / μ i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (μ i * g i))
      (fun i => 1 / Real.sqrt (μ i))
    have e1 : ∀ i ∈ s, Real.sqrt (μ i * g i) * (1 / Real.sqrt (μ i)) = Real.sqrt (g i) := by
      intro i hi
      have hμi := hpos i (Finset.ne_of_mem_erase hi)
      rw [Real.sqrt_mul hμi.le]
      field_simp [Real.sqrt_ne_zero'.mpr hμi]
    have e2 : ∀ i ∈ s, Real.sqrt (μ i * g i) ^ 2 = μ i * g i := fun i hi =>
      Real.sq_sqrt (mul_nonneg (hpos i (Finset.ne_of_mem_erase hi)).le (hg i))
    have e3 : ∀ i ∈ s, (1 / Real.sqrt (μ i)) ^ 2 = 1 / μ i := fun i hi => by
      rw [div_pow, one_pow, Real.sq_sqrt (hpos i (Finset.ne_of_mem_erase hi)).le]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h
  have hj := jrs_ineq g hg T hT hsq m
  have hpos_sum : 0 ≤ ∑ i ∈ s, μ i * g i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hpos i (Finset.ne_of_mem_erase hi)).le (hg i)
  have h4 : g m ≤ (∑ i ∈ s, μ i * g i) * (-(1 / μ m)) :=
    le_trans hj (le_trans hcs (mul_le_mul_of_nonneg_left hD hpos_sum))
  have h5 : -(μ m) * g m ≤ ∑ i ∈ s, μ i * g i := by
    have hμm : 0 < -μ m := by linarith
    have := mul_le_mul_of_nonneg_left h4 hμm.le
    have e : -μ m * ((∑ i ∈ s, μ i * g i) * -(1 / μ m)) = ∑ i ∈ s, μ i * g i := by
      field_simp [hm.ne]
    linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  linarith


lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [show star z * z = (Complex.normSq z : ℂ) from (Complex.normSq_eq_conj_mul_self).symm,
    Complex.ofReal_re]

lemma conj_form {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℂ) :
    star (U *ᵥ ζ) ⬝ᵥ (M *ᵥ (U *ᵥ ζ)) = star ζ ⬝ᵥ ((Uᴴ * M * U) *ᵥ ζ) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma frob_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, Complex.normSq (A i j) = (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (re_star_mul_self _).symm

/-- The matrix form of the dual inequality: if every principal submatrix of `Z` obtained by
deleting one index is positive semidefinite, `G ⪰ 0`, `Re tr G = T` and `‖G‖_F² ≤ T²/2`, then
`Re tr(G Z) ≥ 0`. -/
lemma matrix_dual {n : ℕ} (G Z : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosSemidef) (T : ℝ)
    (hT : G.trace.re = T) (hF : ∑ i, ∑ j, Complex.normSq (G i j) ≤ T ^ 2 / 2)
    (hZ : Z.IsHermitian)
    (hloc : ∀ k (z : Fin n → ℂ), z k = 0 → 0 ≤ (star z ⬝ᵥ (Z *ᵥ z)).re) :
    0 ≤ (G * Z).trace.re := by
  have key : ∀ ε : ℝ, 0 < ε → -(ε * T) ≤ (G * Z).trace.re := by
    intro ε hε
    set Z' := Z + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) with hZ'
    have hZ'h : Z'.IsHermitian := by
      rw [hZ']
      refine hZ.add ?_
      simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    set U : Matrix (Fin n) (Fin n) ℂ := (hZ'h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      with hU
    set μ := hZ'h.eigenvalues with hμ
    have hUU : Uᴴ * U = 1 := by
      have := (hZ'h.eigenvectorUnitary).2
      rw [hU]
      exact Matrix.mem_unitaryGroup_iff'.mp (hZ'h.eigenvectorUnitary).2
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hZ'h.eigenvectorUnitary).2
    have hspec : Z' = U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hZ'h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, hU, hμ]
      rfl
    -- the hyperplane condition in eigen-coordinates
    have hloc' : ∀ k (ζ : Fin n → ℂ), ∑ i, U k i * ζ i = 0 →
        ε * ∑ i, Complex.normSq (ζ i) ≤ Qf μ ζ := by
      intro k ζ hζ
      set z := U *ᵥ ζ with hz
      have hzk : z k = 0 := by rw [hz]; simpa [Matrix.mulVec, dotProduct] using hζ
      have h1 := hloc k z hzk
      have hnorm : star z ⬝ᵥ z = star ζ ⬝ᵥ ζ := by
        have := conj_form U 1 ζ
        rw [Matrix.one_mulVec, Matrix.mul_one, hUU, Matrix.one_mulVec] at this
        rw [hz]; exact this
      have hq : star z ⬝ᵥ (Z' *ᵥ z) = star ζ ⬝ᵥ (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) *ᵥ ζ) := by
        rw [hz, conj_form, hspec]
        rw [show Uᴴ * (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * (Uᴴ * U) by
            simp only [Matrix.mul_assoc]]
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
      have hZz : star z ⬝ᵥ (Z' *ᵥ z) = star z ⬝ᵥ (Z *ᵥ z) + (ε : ℂ) * (star z ⬝ᵥ z) := by
        rw [hZ', Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
      have hdiag : (star ζ ⬝ᵥ (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) *ᵥ ζ)).re = Qf μ ζ := by
        simp only [Qf, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self]
      have hss : (star ζ ⬝ᵥ ζ).re = ∑ i, Complex.normSq (ζ i) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => re_star_mul_self _
      have := congrArg Complex.re hq
      rw [hZz, hnorm, Complex.add_re, Complex.re_ofReal_mul, hss, hdiag] at this
      linarith
    -- the diagonal of `U† G U`
    set A := Uᴴ * G * U with hA
    have hApsd : A.PosSemidef := hG.conjTranspose_mul_mul_same U
    set g : Fin n → ℝ := fun i => (A i i).re with hg
    have hg0 : ∀ i, 0 ≤ g i := by
      intro i
      have := hApsd.re_dotProduct_nonneg (Pi.single i 1)
      simpa [hg, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have htrA : A.trace = G.trace := by
      rw [hA, Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    have hgT : ∑ i, g i = T := by
      rw [← hT, ← htrA]; simp [hg, Matrix.trace, Complex.re_sum]
    have hfrobA : ∑ i, ∑ j, Complex.normSq (A i j) = ∑ i, ∑ j, Complex.normSq (G i j) := by
      rw [frob_eq, frob_eq, hA]
      congr 1
      rw [show (Uᴴ * G * U)ᴴ * (Uᴴ * G * U) = Uᴴ * (Gᴴ * (U * Uᴴ) * G) * U by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]]
      rw [hUU', Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    have hgsq : ∑ i, g i ^ 2 ≤ T ^ 2 / 2 := by
      calc ∑ i, g i ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (A i j) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : g i ^ 2 ≤ Complex.normSq (A i i) := by
              rw [hg, Complex.normSq_apply]; nlinarith [sq_nonneg (A i i).im]
            exact le_trans h1 (Finset.single_le_sum (f := fun j => Complex.normSq (A i j))
              (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
        _ = ∑ i, ∑ j, Complex.normSq (G i j) := hfrobA
        _ ≤ T ^ 2 / 2 := hF
    have hcd := coord_dual U hUU μ ε hε hloc' g hg0 T hgT hgsq
    -- `Re tr(G Z') = ∑ μ_i g_i`
    have htrZ' : (G * Z').trace.re = ∑ i, μ i * g i := by
      rw [hspec]
      rw [show G * (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᴴ) =
        (G * U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))) * Uᴴ by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [show Uᴴ * G * U = A from rfl]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.re_ofReal_mul]
    have htrZ : (G * Z').trace.re = (G * Z).trace.re + ε * T := by
      rw [hZ', Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hT]
    linarith
  by_contra hneg
  have hlt : (G * Z).trace.re < 0 := lt_of_not_ge hneg
  by_cases hT0 : T ≤ 0
  · have := key 1 one_pos
    have hT' : 0 ≤ T := by
      rw [← hT]
      have := hG.trace_nonneg
      exact (Complex.nonneg_iff.mp this).1
    have hT00 : T = 0 := le_antisymm hT0 hT'
    rw [hT00] at this; linarith
  · push_neg at hT0
    have := key (-(G * Z).trace.re / (2 * T)) (by
      apply div_pos (by linarith) (by linarith))
    field_simp at this
    linarith


instance lcsMatrix (n : ℕ) : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → ℂ))

/-- A positive semidefinite matrix factors as `A = C† C` (entrywise). -/
lemma psd_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, ∀ i k, A i k = ∑ r, star (C r i) * C r k := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set μ := hA.1.eigenvalues with hμ
  refine ⟨fun r i => (Real.sqrt (μ r) : ℂ) * star (U i r), ?_⟩
  intro i k
  have h := hA.1.spectral_theorem
  have h2 : A i k = (U * diagonal (fun j => ((μ j : ℝ) : ℂ)) * star U :
      Matrix (Fin n) (Fin n) ℂ) i k := by
    conv_lhs => rw [h]
    simp only [Unitary.conjStarAlgAut_apply, hU, hμ]
    rfl
  rw [h2]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hμr : 0 ≤ μ r := hA.eigenvalues_nonneg r
  have e : ((μ r : ℝ) : ℂ) = (Real.sqrt (μ r) : ℂ) * (Real.sqrt (μ r) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hμr]
  rw [e]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Entries of a PSD matrix are bounded by its (real) trace. -/
lemma psd_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ≤ A.trace.re := by
  obtain ⟨C, hC⟩ := psd_factor hA
  have hd : ∀ i, (A i i).re = ∑ r, Complex.normSq (C r i) := by
    intro i; rw [hC i i, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ => re_star_mul_self _
  have h1 : ‖A i j‖ ≤ ((A i i).re + (A j j).re) / 2 := by
    rw [hC i j, hd i, hd j]
    calc ‖∑ r, star (C r i) * C r j‖ ≤ ∑ r, ‖star (C r i) * C r j‖ := norm_sum_le _ _
      _ = ∑ r, ‖C r i‖ * ‖C r j‖ := by
          refine Finset.sum_congr rfl fun r _ => ?_; rw [norm_mul, norm_star]
      _ ≤ ∑ r, (Complex.normSq (C r i) + Complex.normSq (C r j)) / 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
          nlinarith [sq_nonneg (‖C r i‖ - ‖C r j‖)]
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hnn : ∀ i, 0 ≤ (A i i).re := fun i => by
    rw [hd i]; exact Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have htr : A.trace.re = ∑ i, (A i i).re := by simp [Matrix.trace, Complex.re_sum]
  by_cases hij : i = j
  · subst hij
    rw [htr]
    have := Finset.single_le_sum (f := fun k => (A k k).re) (fun k _ => hnn k) (Finset.mem_univ i)
    linarith
  · have h2 : (A i i).re + (A j j).re ≤ A.trace.re := by
      rw [htr]
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        (f := fun k => (A k k).re) (fun k _ _ => hnn k)
      rwa [Finset.sum_pair hij] at this
    have := hnn i; have := hnn j
    linarith

lemma isClosed_psd (n : ℕ) : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} := by
  have e : {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : Fin n → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h; exact ⟨h.1, h.dotProduct_mulVec_nonneg⟩
    · intro h; exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h.1 h.2
  rw [e]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter fun x => ?_)
  have hc : IsClosed {z : ℂ | 0 ≤ z} := by
    have : {z : ℂ | 0 ≤ z} = {z | 0 ≤ z.re} ∩ {z | z.im = 0} := by
      ext z; simp [Complex.nonneg_iff, eq_comm]
    rw [this]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  exact hc.preimage (by fun_prop)


/-- Decompositions with total trace `T`. -/
def C1 (n : ℕ) (T : ℝ) : Set (Fin n → Matrix (Fin n) (Fin n) ℂ) :=
  {N | (∀ k, (N k).PosSemidef) ∧ (∀ k j, N k k j = 0) ∧ ∑ k, (N k).trace.re = T}

/-- `(n−1)`-incoherent matrices of trace `T`. -/
def K1 (n : ℕ) (T : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) := (fun N => ∑ k, N k) '' C1 n T

lemma C1_compact (n : ℕ) (T : ℝ) : IsCompact (C1 n T) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) |T|) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {N : Fin n → Matrix (Fin n) (Fin n) ℂ | ∀ k, (N k).PosSemidef} := by
      have : {N : Fin n → Matrix (Fin n) (Fin n) ℂ | ∀ k, (N k).PosSemidef} =
          ⋂ k, (fun N => N k) ⁻¹' {A | A.PosSemidef} := by ext N; simp
      rw [this]; exact isClosed_iInter fun k => (isClosed_psd n).preimage (continuous_apply k)
    have h2 : IsClosed {N : Fin n → Matrix (Fin n) (Fin n) ℂ | ∀ k j, N k k j = 0} := by
      have : {N : Fin n → Matrix (Fin n) (Fin n) ℂ | ∀ k j, N k k j = 0} =
          ⋂ k, ⋂ j, {N | N k k j = 0} := by ext N; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_iInter fun j => isClosed_eq (by fun_prop)
        continuous_const
    have h3 : IsClosed {N : Fin n → Matrix (Fin n) (Fin n) ℂ | ∑ k, (N k).trace.re = T} :=
      isClosed_eq (by
        refine continuous_finsetSum _ fun k _ => ?_
        exact Complex.continuous_re.comp ((continuous_id.matrix_trace).comp (continuous_apply k)))
        continuous_const
    exact h1.inter (h2.inter h3)
  · rintro N ⟨hpsd, -, hsum⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro k i j
    have htr : ∀ l, 0 ≤ (Matrix.trace (N l : Matrix (Fin n) (Fin n) ℂ)).re := fun l =>
      (Complex.nonneg_iff.mp (hpsd l).trace_nonneg).1
    have h1 : (Matrix.trace (N k : Matrix (Fin n) (Fin n) ℂ)).re ≤ T := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun l => (Matrix.trace (N l : Matrix (Fin n) (Fin n) ℂ)).re)
        (fun l _ => htr l) (Finset.mem_univ k)
    exact le_trans (psd_entry_le (hpsd k) i j) (le_trans h1 (le_abs_self T))

lemma K1_closed (n : ℕ) (T : ℝ) : IsClosed (K1 n T) :=
  ((C1_compact n T).image (continuous_finsetSum _ fun k _ => continuous_apply k)).isClosed

lemma K1_convex (n : ℕ) (T : ℝ) : Convex ℝ (K1 n T) := by
  rintro _ ⟨N, ⟨hN1, hN2, hN3⟩, rfl⟩ _ ⟨M, ⟨hM1, hM2, hM3⟩, rfl⟩ a b ha hb hab
  refine ⟨fun k => a • N k + b • M k, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact ((hN1 k).smul ha).add ((hM1 k).smul hb)
  · intro k j; simp [hN2 k j, hM2 k j]
  · simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hN3, hM3]
    rw [← add_mul, hab, one_mul]
  · simp only [Finset.sum_add_distrib, ← Finset.smul_sum]

lemma trace_mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (M * vecMulVec z (star z)).trace = star z ⬝ᵥ (M *ᵥ z) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


/-- Every real-linear functional on complex matrices is `A ↦ Re tr(Y A)`. -/
lemma functional_repr {n : ℕ} (f : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, ∀ A, f A = (Y * A).trace.re := by
  refine ⟨Matrix.of fun j i => (f (Matrix.single i j 1) : ℂ) -
    Complex.I * f (Matrix.single i j Complex.I), fun A => ?_⟩
  have hs : ∀ i j, Matrix.single i j (A i j) =
      (A i j).re • Matrix.single i j (1 : ℂ) + (A i j).im • Matrix.single i j Complex.I := by
    intro i j
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs
    · apply Complex.ext <;> simp
    · simp
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [hs, map_sum, map_add, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

lemma re_trace_conjTranspose_mul {n : ℕ} (Y K : Matrix (Fin n) (Fin n) ℂ) (hK : K.IsHermitian) :
    (Yᴴ * K).trace.re = (Y * K).trace.re := by
  have : (Yᴴ * K).trace = star ((K * Y).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hK.eq]
  rw [this, Matrix.trace_mul_comm K Y]
  simp

/-- **JRS, Cor. 5.3 (incoherence form).** If `G ⪰ 0` has `Re tr G = T` and
`‖G‖_F² ≤ T²/2`, then `G` is a sum of PSD matrices `N_k` with vanishing `k`-th row. -/
theorem incoherent_of_frob {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosSemidef) (T : ℝ)
    (hT : G.trace.re = T) (hF : ∑ i, ∑ j, Complex.normSq (G i j) ≤ T ^ 2 / 2) :
    G ∈ K1 n T := by
  have hT0 : 0 ≤ T := by rw [← hT]; exact (Complex.nonneg_iff.mp hG.trace_nonneg).1
  rcases eq_or_lt_of_le hT0 with hT0 | hTpos
  · -- `T = 0`: `G = 0`
    have hG0 : G = 0 := by
      have := hG.trace_eq_zero_iff.mp (by
        apply Complex.ext
        · simpa [← hT0] using hT
        · have := (Complex.nonneg_iff.mp hG.trace_nonneg).2; simpa using this.symm)
      exact this
    refine ⟨fun _ => 0, ⟨fun k => Matrix.PosSemidef.zero, fun k j => rfl, ?_⟩, ?_⟩
    · simp [← hT0]
    · simp [hG0]
  by_contra hnot
  obtain ⟨f, u, hfG, hfK⟩ := geometric_hahn_banach_point_closed (K1_convex n T) (K1_closed n T)
    hnot
  obtain ⟨Y, hY⟩ := functional_repr f
  set Z : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (Y + Yᴴ) - ((u / T : ℝ) : ℂ) • 1 with hZ
  have hZh : Z.IsHermitian := by
    rw [hZ, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one]
    simp [add_comm]
  have hZK : ∀ K : Matrix (Fin n) (Fin n) ℂ, K.IsHermitian →
      (Z * K).trace.re = f K - u / T * K.trace.re := by
    intro K hK
    rw [hY K, hZ, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add,
      Complex.sub_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul]
    have h1 : ((1 / 2 : ℂ) * ((Y * K).trace + (Yᴴ * K).trace)).re = (Y * K).trace.re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        Complex.add_re, re_trace_conjTranspose_mul Y K hK]
      ring
    rw [h1]
  -- `Z` is `(n−1)`-locally PSD
  have hloc : ∀ k (z : Fin n → ℂ), z k = 0 → 0 ≤ (star z ⬝ᵥ (Z *ᵥ z)).re := by
    intro k z hzk
    by_cases hz0 : z = 0
    · simp [hz0]
    set t := (star z ⬝ᵥ z).re with ht
    have htpos : 0 < t := by
      rw [ht]
      have := dotProduct_star_self_pos_iff.mpr hz0
      simpa [dotProduct_comm] using (Complex.pos_iff.mp this).1
    set K := vecMulVec z (star z) with hK
    have hKpsd : K.PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    have hKtr : K.trace.re = t := by
      rw [hK, ht]; simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
    -- `(T/t) K ∈ K1`
    have hmem : (T / t) • K ∈ K1 n T := by
      refine ⟨fun l => if l = k then (T / t) • K else 0, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro l
        dsimp only
        split_ifs
        · rw [← Complex.coe_smul]; exact hKpsd.smul (by positivity)
        · exact Matrix.PosSemidef.zero
      · intro l j
        dsimp only
        split_ifs with h
        · subst h; simp [hK, vecMulVec_apply, hzk]
        · rfl
      · rw [Finset.sum_eq_single k]
        · simp only [if_true]
          rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hKtr]
          field_simp
        · intro l _ hl; simp [hl]
        · simp
      · simp
    have h1 := hfK _ hmem
    rw [map_smul, smul_eq_mul] at h1
    have h2 : u * t / T < f K := by
      rw [div_lt_iff₀ hTpos]
      have : T / t * f K * t = T * f K := by field_simp
      nlinarith [this]
    have h3 := hZK K hKpsd.1
    rw [← trace_mul_vecMulVec, ← hK, h3, hKtr]
    have : u / T * t = u * t / T := by ring
    linarith
  have hd := matrix_dual G Z hG T hT hF hZh hloc
  rw [Matrix.trace_mul_comm, hZK G hG.1, hT] at hd
  have : u / T * T = u := by field_simp
  linarith


section PInv
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### A spectral pseudo-inverse -/

noncomputable def UU (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  (hS.eigenvectorUnitary : Matrix ι ι ℂ)

noncomputable def DD (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  diagonal (fun i => ((hS.eigenvalues i : ℝ) : ℂ))

noncomputable def DDi (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  diagonal (fun i => (((hS.eigenvalues i)⁻¹ : ℝ) : ℂ))

noncomputable def Sp (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ :=
  UU S hS * DDi S hS * star (UU S hS)

lemma S_eq (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : S = UU S hS * DD S hS * star (UU S hS) := by
  conv_lhs => rw [hS.spectral_theorem]
  rfl

lemma UU_star_mul (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : star (UU S hS) * UU S hS = 1 :=
  Unitary.coe_star_mul_self _

lemma conj_mul (U D E : Matrix ι ι ℂ) (hU : star U * U = 1) :
    U * D * star U * (U * E * star U) = U * (D * E) * star U := by
  calc U * D * star U * (U * E * star U) = U * D * (star U * U) * E * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (D * E) * star U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma DD_DDi_DD (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    DD S hS * DDi S hS * DD S hS = DD S hS := by
  simp only [DD, DDi, diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : hS.eigenvalues i = 0
  · simp [h]
  · push_cast; field_simp

lemma S_Sp_S (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : S * Sp S hS * S = S := by
  have hU := UU_star_mul S hS
  have hSe := S_eq S hS
  have hSp : Sp S hS = UU S hS * DDi S hS * star (UU S hS) := rfl
  rw [hSp]
  calc S * (UU S hS * DDi S hS * star (UU S hS)) * S
      = (UU S hS * DD S hS * star (UU S hS)) * (UU S hS * DDi S hS * star (UU S hS)) *
          (UU S hS * DD S hS * star (UU S hS)) := by rw [← hSe]
    _ = UU S hS * (DD S hS * DDi S hS * DD S hS) * star (UU S hS) := by
        rw [conj_mul _ _ _ hU, conj_mul _ _ _ hU]
    _ = S := by rw [DD_DDi_DD, ← hSe]

lemma Sp_S_comm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Sp S hS * S = S * Sp S hS := by
  have hU := UU_star_mul S hS
  have hSe := S_eq S hS
  have hSp : Sp S hS = UU S hS * DDi S hS * star (UU S hS) := rfl
  rw [hSp]
  calc UU S hS * DDi S hS * star (UU S hS) * S
      = (UU S hS * DDi S hS * star (UU S hS)) * (UU S hS * DD S hS * star (UU S hS)) := by
        rw [← hSe]
    _ = UU S hS * (DDi S hS * DD S hS) * star (UU S hS) := conj_mul _ _ _ hU
    _ = UU S hS * (DD S hS * DDi S hS) * star (UU S hS) := by
        congr 2; simp only [DD, DDi, diagonal_mul_diagonal]; congr 1; funext i; ring
    _ = (UU S hS * DD S hS * star (UU S hS)) * (UU S hS * DDi S hS * star (UU S hS)) :=
        (conj_mul _ _ _ hU).symm
    _ = S * (UU S hS * DDi S hS * star (UU S hS)) := by rw [← hSe]

lemma Sp_herm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (Sp S hS)ᴴ = Sp S hS := by
  unfold Sp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  simp [DDi, Matrix.diagonal_conjTranspose]

/-- The orthogonal projection onto the range of `S`. -/
noncomputable def QQ (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : Matrix ι ι ℂ := S * Sp S hS

lemma QQ_idem (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : QQ S hS * QQ S hS = QQ S hS := by
  unfold QQ
  rw [← Matrix.mul_assoc, S_Sp_S]

lemma QQ_herm (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (QQ S hS)ᴴ = QQ S hS := by
  unfold QQ
  rw [Matrix.conjTranspose_mul, Sp_herm, hS, Sp_S_comm]

lemma one_sub_QQ_S (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (1 - QQ S hS) * S = 0 := by
  unfold QQ
  rw [Matrix.sub_mul, Matrix.one_mul, S_Sp_S, sub_self]

lemma one_sub_QQ_psd (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : (1 - QQ S hS).PosSemidef := by
  have h : 1 - QQ S hS = (1 - QQ S hS)ᴴ * (1 - QQ S hS) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, QQ_herm, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, QQ_idem]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _


end PInv


lemma mul_conjTranspose_eq_zero {ι κ : Type} [Fintype ι] [Fintype κ] {X : Matrix ι κ ℂ}
    (h : X * Xᴴ = 0) : X = 0 := by
  ext i j
  have hd := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hd
  have hre := congrArg Complex.re hd
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hterm : ∀ k, (X i k * star (X i k)).re = Complex.normSq (X i k) := fun k => by
    rw [mul_comm]; exact re_star_mul_self _
  simp only [hterm] at hre
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (X i k))).mp hre j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp this

/-- From an `(n−1)`-incoherent decomposition of the Gram matrix to an antidistinguishing
measurement (pseudo-inverse construction). -/
theorem antidist_of_incoherent {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (φ : Fin n → ι → ℂ) (N : Fin n → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ k, (N k).PosSemidef)
    (hN0 : ∀ k j, N k k j = 0) (hsum : ∑ k, N k = Matrix.of fun x y => star (φ x) ⬝ᵥ φ y) :
    ∃ M : Fin n → Matrix ι ι ℂ, (∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1 ∧
      ∀ k, star (φ k) ⬝ᵥ (M k *ᵥ φ k) = 0 := by
  set V : Matrix ι (Fin n) ℂ := Matrix.of fun b x => φ x b with hV
  have hG : Vᴴ * V = Matrix.of fun x y => star (φ x) ⬝ᵥ φ y := by
    ext x y; simp [hV, Matrix.mul_apply, dotProduct]
  set S := V * Vᴴ with hS
  have hSh : S.IsHermitian := by
    rw [hS, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set P := Sp S hSh with hP
  set Q := QQ S hSh with hQ
  set k0 : Fin n := ⟨0, hn⟩
  refine ⟨fun k => P * (V * N k * Vᴴ) * P + (if k = k0 then 1 - Q else 0), ?_, ?_, ?_⟩
  · intro k
    have h1 : (P * (V * N k * Vᴴ) * P).PosSemidef := by
      have := (hN k).conjTranspose_mul_mul_same (Vᴴ * P)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Sp_herm] at this
      simpa [Matrix.mul_assoc] using this
    dsimp only
    split_ifs
    · exact h1.add (one_sub_QQ_psd S hSh)
    · simpa using h1
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0 (fun _ => 1 - Q)]
    simp only [Finset.mem_univ, if_true]
    have hsumV : ∑ i, P * (V * N i * Vᴴ) * P = P * (V * (∑ i, N i) * Vᴴ) * P := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsumV, hsum, ← hG]
    have : P * (V * (Vᴴ * V) * Vᴴ) * P = (P * S) * (S * P) := by
      rw [hS]; simp only [Matrix.mul_assoc]
    rw [this, Sp_S_comm S hSh]
    show Q * Q + (1 - Q) = 1
    rw [QQ_idem]
    abel
  · intro k
    -- `(1 − Q) V = 0`
    have hQV : (1 - Q) * V = 0 := by
      apply mul_conjTranspose_eq_zero
      have := one_sub_QQ_S S hSh
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V, ← hS, this,
        Matrix.zero_mul]
    have hφ : φ k = V *ᵥ Pi.single k 1 := by
      ext b; simp [hV, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hQφ : (1 - Q) *ᵥ φ k = 0 := by
      rw [hφ, Matrix.mulVec_mulVec, hQV, Matrix.zero_mulVec]
    have hQφ' : Q *ᵥ φ k = φ k := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hQφ; exact hQφ.symm
    set y := Vᴴ *ᵥ (P *ᵥ φ k) with hy
    have hVy : V *ᵥ y = φ k := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hS]
      exact hQφ'
    set u := Pi.single k (1 : ℂ) - y with hu
    have hVu : V *ᵥ u = 0 := by
      rw [hu, Matrix.mulVec_sub, ← hφ, hVy, sub_self]
    -- `N k u = 0`
    have hNu : N k *ᵥ u = 0 := by
      have hGu : star u ⬝ᵥ ((∑ l, N l) *ᵥ u) = 0 := by
        rw [hsum, ← hG, ← Matrix.mulVec_mulVec, hVu, Matrix.mulVec_zero, dotProduct_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), Matrix.add_mulVec, dotProduct_add]
        at hGu
      have hR : (∑ l ∈ Finset.univ.erase k, N l).PosSemidef :=
        Matrix.posSemidef_sum _ fun l _ => hN l
      have h1 := hR.dotProduct_mulVec_nonneg u
      have h2 := (hN k).dotProduct_mulVec_nonneg u
      have h3 : star u ⬝ᵥ (N k *ᵥ u) = 0 := by
        have := (add_eq_zero_iff_of_nonneg h1 h2).mp hGu
        exact this.2
      exact ((hN k).dotProduct_mulVec_zero_iff u).mp h3
    have hNe : N k *ᵥ Pi.single k 1 = 0 := by
      ext j
      have hh := (hN k).1
      have : N k j k = star (N k k j) := by
        rw [← Matrix.conjTranspose_apply, hh.eq]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, this, hN0 k j]
    have hNy : N k *ᵥ y = 0 := by
      have : y = Pi.single k 1 - u := by rw [hu]; abel
      rw [this, Matrix.mulVec_sub, hNe, hNu, sub_self]
    dsimp only
    rw [Matrix.add_mulVec, dotProduct_add]
    have t1 : star (φ k) ⬝ᵥ ((P * (V * N k * Vᴴ) * P) *ᵥ φ k) = 0 := by
      have e : (P * (V * N k * Vᴴ) * P) *ᵥ φ k = P *ᵥ (V *ᵥ (N k *ᵥ y)) := by
        rw [hy]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [e, hNy, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
    rw [t1, zero_add]
    split_ifs
    · rw [hQφ, dotProduct_zero]
    · simp

end JRS

namespace AppE

open FullNonlocality Matrix
open scoped ComplexOrder Kronecker

/-- Bob's (unnormalized) post-measurement vector for Alice's rank-one element `|E⟩⟨E|`. -/
noncomputable def postVec {ιA ιB : Type} [Fintype ιA] (ψ : ιA × ιB → ℂ) (E : ιA → ℂ) : ιB → ℂ :=
  fun b => ∑ a, star (E a) * ψ (a, b)

lemma condOp_pure {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (E : ιA → ℂ) :
    condOp (pureState ψ) (vecMulVec E (star E)) =
      vecMulVec (postVec ψ E) (star (postVec ψ E)) := by
  ext b b'
  simp only [condOp, pureState, Matrix.mul_apply, Matrix.kroneckerMap_apply, vecMulVec_apply,
    Matrix.one_apply, Fintype.sum_prod_type, postVec, Pi.star_apply, star_sum, star_mul',
    star_star, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

/-- An orthonormal family of `d` vectors in `ℂ^d` is complete. -/
lemma onb_complete {d : ℕ} (v : Fin d → Fin d → ℂ)
    (hv : ∀ a a', star (v a) ⬝ᵥ v a' = if a = a' then 1 else 0) :
    ∑ a, vecMulVec (v a) (star (v a)) = 1 := by
  set W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j a => v a j with hW
  have h1 : Wᴴ * W = 1 := by
    ext a a'
    have := hv a a'
    simp only [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← this]; simp [dotProduct]
  have h2 : W * Wᴴ = 1 := mul_eq_one_comm.mp h1
  ext j j'
  have := congrFun (congrFun h2 j) j'
  simp only [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at this
  rw [Matrix.sum_apply]; simp only [vecMulVec_apply, Pi.star_apply]
  rw [← this]

/-- MUB normalization: rotate so that the first basis is the standard basis. -/
lemma mub_normalize {n d : ℕ} (hn : 1 ≤ n) (e : Fin n → Fin d → Fin d → ℂ)
    (he : IsMUBFamily e) :
    ∃ e' : Fin n → Fin d → Fin d → ℂ, IsMUBFamily e' ∧ ∀ a, e' ⟨0, hn⟩ a = Pi.single a 1 := by
  set U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j a => e ⟨0, hn⟩ a j with hU
  have h1 : Uᴴ * U = 1 := by
    ext a a'
    have := he.1 ⟨0, hn⟩ a a'
    simp only [hU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← this]; simp [dotProduct]
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.mp h1
  have hdot : ∀ u v : Fin d → ℂ, star (Uᴴ *ᵥ u) ⬝ᵥ (Uᴴ *ᵥ v) = star u ⬝ᵥ v := by
    intro u v
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  refine ⟨fun x a => Uᴴ *ᵥ e x a, ⟨fun x a a' => ?_, fun x x' hxx' a a' => ?_⟩, fun a => ?_⟩
  · rw [hdot]; exact he.1 x a a'
  · rw [hdot]; exact he.2 x x' hxx' a a'
  · ext b
    have := he.1 ⟨0, hn⟩ b a
    simp only [Matrix.mulVec, dotProduct, hU, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [show (∑ x, star (e ⟨0, hn⟩ b x) * e ⟨0, hn⟩ a x) = star (e ⟨0, hn⟩ b) ⬝ᵥ e ⟨0, hn⟩ a by
      simp [dotProduct], this]
    simp [Pi.single_apply, eq_comm]


/-- Frobenius counting: unit diagonal, `|G_{xy}|² ≤ L` for pairs through `0`, `≤ F` otherwise. -/
lemma count_bound {n : ℕ} (hn : 2 ≤ n) (G : Matrix (Fin n) (Fin n) ℂ) (L F : ℝ)
    (hdiag : ∀ x, Complex.normSq (G x x) = 1)
    (h0 : ∀ x y, x ≠ y → (x.val = 0 ∨ y.val = 0) → Complex.normSq (G x y) ≤ L)
    (h1 : ∀ x y, x ≠ y → x.val ≠ 0 → y.val ≠ 0 → Complex.normSq (G x y) ≤ F) :
    ∑ x, ∑ y, Complex.normSq (G x y) ≤
      n + 2 * ((n : ℝ) - 1) * L + ((n : ℝ) - 1) * ((n : ℝ) - 2) * F := by
  set x0 : Fin n := ⟨0, by omega⟩ with hx0
  have hcard1 : ∀ x : Fin n, ((Finset.univ.erase x).card : ℝ) = n - 1 := by
    intro x; rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega)]; simp
  have hrow0 : ∑ y, Complex.normSq (G x0 y) ≤ 1 + ((n : ℝ) - 1) * L := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x0), hdiag]
    have : ∑ y ∈ Finset.univ.erase x0, Complex.normSq (G x0 y) ≤
        ∑ y ∈ Finset.univ.erase x0, L :=
      Finset.sum_le_sum fun y hy => h0 x0 y (Ne.symm (Finset.ne_of_mem_erase hy)) (Or.inl rfl)
    rw [Finset.sum_const, nsmul_eq_mul, hcard1] at this
    linarith
  have hrow : ∀ x, x ≠ x0 → ∑ y, Complex.normSq (G x y) ≤ 1 + L + ((n : ℝ) - 2) * F := by
    intro x hx
    have hxv : x.val ≠ 0 := fun h => hx (Fin.ext h)
    have hmem : x0 ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hx, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hdiag,
      ← Finset.sum_erase_add _ _ hmem]
    have hc : (((Finset.univ.erase x).erase x0).card : ℝ) = n - 2 := by
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
    have hA : ∑ y ∈ (Finset.univ.erase x).erase x0, Complex.normSq (G x y) ≤
        ∑ y ∈ (Finset.univ.erase x).erase x0, F := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy0 : y ≠ x0 := Finset.ne_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      exact h1 x y (Ne.symm hyx) hxv (fun h => hy0 (Fin.ext h))
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hA
    have hB := h0 x x0 hx (Or.inr rfl)
    linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x0)]
  have hS : ∑ x ∈ Finset.univ.erase x0, ∑ y, Complex.normSq (G x y) ≤
      ∑ x ∈ Finset.univ.erase x0, (1 + L + ((n : ℝ) - 2) * F) :=
    Finset.sum_le_sum fun x hx => hrow x (Finset.ne_of_mem_erase hx)
  rw [Finset.sum_const, nsmul_eq_mul, hcard1] at hS
  nlinarith [hrow0, hS]


lemma post_unit {n d : ℕ} (hn : 1 ≤ n) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (e : Fin n → Fin d → Fin d → ℂ) (he : IsMUBFamily e) (he0 : ∀ a, e ⟨0, hn⟩ a = Pi.single a 1)
    (x : Fin n) (a : Fin d) :
    star (postMeasVecD lam e x a) ⬝ᵥ postMeasVecD lam e x a = 1 := by
  by_cases hx : x.val = 0
  · simp only [postMeasVecD, if_pos hx]
    simp [dotProduct, Pi.single_apply]
  · have hd : (d : ℝ) ≠ 0 := by
      intro h
      have : d = 0 := by exact_mod_cast h
      subst this
      have := hlam.2; simp at this
    have hx0 : (⟨0, hn⟩ : Fin n) ≠ x := fun h => hx (by rw [← h])
    have hent : ∀ j, Complex.normSq (e x a j) = 1 / d := by
      intro j
      have := he.2 ⟨0, hn⟩ x hx0 j a
      rw [he0 j] at this
      have e1 : star (Pi.single j (1 : ℂ)) ⬝ᵥ e x a = e x a j := by
        simp [dotProduct, Pi.single_apply]
      rw [e1, ← Complex.normSq_eq_norm_sq] at this
      exact this
    simp only [postMeasVecD, if_neg hx]
    simp only [dotProduct, Pi.star_apply, star_mul', star_star]
    have : ∀ j, star ((Real.sqrt (lam j) : ℂ)) * star ((Real.sqrt d : ℂ)) * e x a j *
        ((Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x a j)) = (lam j : ℂ) := by
      intro j
      have h1 : star (Real.sqrt (lam j) : ℂ) = (Real.sqrt (lam j) : ℂ) := Complex.conj_ofReal _
      have h2 : star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) := Complex.conj_ofReal _
      rw [h1, h2]
      have h3 : e x a j * star (e x a j) = ((1 / d : ℝ) : ℂ) := by
        rw [mul_comm, show star (e x a j) * e x a j = (Complex.normSq (e x a j) : ℂ) from
          (Complex.normSq_eq_conj_mul_self).symm, hent]
      calc (Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * e x a j *
            ((Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x a j))
          = ((Real.sqrt (lam j) * Real.sqrt (lam j)) * (Real.sqrt d * Real.sqrt d) : ℝ) *
              (e x a j * star (e x a j)) := by push_cast; ring
        _ = (lam j : ℂ) := by
          rw [h3, Real.mul_self_sqrt (hlam.1 j), Real.mul_self_sqrt (Nat.cast_nonneg d)]
          have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
          push_cast; field_simp
    simp only [this]
    rw [← Complex.ofReal_sum, hlam.2]; simp

lemma postVec_eq {n d : ℕ} (hn : 1 ≤ n) (lam : Fin d → ℝ) (e : Fin n → Fin d → Fin d → ℂ)
    (he0 : ∀ a, e ⟨0, hn⟩ a = Pi.single a 1) (x : Fin n) (a : Fin d) :
    ∃ c : ℂ, postVec (schmidtVec lam) (e x a) = c • postMeasVecD lam e x a := by
  have hpv : ∀ E : Fin d → ℂ, postVec (schmidtVec lam) E =
      fun b => star (E b) * (Real.sqrt (lam b) : ℂ) := by
    intro E; ext b
    simp only [postVec, schmidtVec]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · simp
  by_cases hx : x.val = 0
  · have hxe : x = ⟨0, hn⟩ := Fin.ext hx
    refine ⟨(Real.sqrt (lam a) : ℂ), ?_⟩
    rw [hpv]; ext b
    simp only [postMeasVecD, if_pos hx, hxe, he0, Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  · by_cases hd : d = 0
    · subst hd; exact ⟨0, funext fun b => Fin.elim0 b⟩
    refine ⟨((1 / Real.sqrt d : ℝ) : ℂ), ?_⟩
    rw [hpv]; ext b
    simp only [postMeasVecD, if_neg hx, Pi.smul_apply, smul_eq_mul]
    have hsd : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    push_cast
    field_simp

end AppE

namespace AppF

open FullNonlocality Matrix
open scoped ComplexOrder Kronecker

/-- `ω = e^{2πi/3}`. -/
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
/-- `ω² = e^{-2πi/3}`. -/
noncomputable def om2 : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

lemma s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma om_mul_om : om * om = om2 := by
  apply Complex.ext <;> simp [om, om2, Complex.mul_re, Complex.mul_im] <;> nlinarith [s3]
lemma om_mul_om2 : om * om2 = 1 := by
  apply Complex.ext <;> simp [om, om2, Complex.mul_re, Complex.mul_im] <;> nlinarith [s3]
lemma om2_mul_om : om2 * om = 1 := by rw [mul_comm, om_mul_om2]
lemma om2_mul_om2 : om2 * om2 = om := by
  apply Complex.ext <;> simp [om, om2, Complex.mul_re, Complex.mul_im] <;> nlinarith [s3]
lemma one_add_om : 1 + om + om2 = 0 := by
  apply Complex.ext <;> simp [om, om2] <;> ring
lemma star_om : star om = om2 := by
  apply Complex.ext <;> simp [om, om2]
lemma star_om2 : star om2 = om := by
  apply Complex.ext <;> simp [om, om2]
lemma normSq_om : Complex.normSq om = 1 := by
  simp [om, Complex.normSq_apply]; nlinarith [s3]
lemma normSq_om2 : Complex.normSq om2 = 1 := by
  simp [om2, Complex.normSq_apply]; nlinarith [s3]

/-- `w m = ω^m` for `m ∈ ℤ/3`. -/
noncomputable def w : Fin 3 → ℂ := ![1, om, om2]

lemma w_mul (m m' : Fin 3) : w m * w m' = w (m + m') := by
  fin_cases m <;> fin_cases m' <;>
    simp [w, om_mul_om, om_mul_om2, om2_mul_om, om2_mul_om2] <;> rfl

lemma star_w (m : Fin 3) : star (w m) = w (-m) := by
  fin_cases m <;> simp [w, star_om, star_om2] <;> rfl

lemma normSq_w (m : Fin 3) : Complex.normSq (w m) = 1 := by
  fin_cases m <;> simp [w, normSq_om, normSq_om2]

lemma sum_w (k : Fin 3) : ∑ j : Fin 3, w (j * k) = if k = 0 then 3 else 0 := by
  fin_cases k
  · simp [Fin.sum_univ_three, w]
  · simp [Fin.sum_univ_three, w]
    exact one_add_om
  · simp [Fin.sum_univ_three, w]
    linear_combination one_add_om

lemma w_orth (a a' : Fin 3) :
    ∑ j : Fin 3, star (w (j * a)) * w (j * a') = if a = a' then 3 else 0 := by
  have : ∀ j : Fin 3, star (w (j * a)) * w (j * a') = w (j * (a' - a)) := by
    intro j
    have e : -(j * a) + j * a' = j * (a' - a) := by
      revert j a a'; decide
    rw [star_w, w_mul, e]
  simp only [this, sum_w]
  by_cases h : a = a'
  · subst h; simp
  · have : a' - a ≠ 0 := fun h' => h (by
      have := sub_eq_zero.mp h'; exact this.symm)
    simp [h, this]


/-- Sign pattern: bases `x = 2, 3, 4` flip row `2, 1, 0` of the Fourier matrix. -/
def sgz (x : Fin 5) (j : Fin 3) : ℤ :=
  if (x.val = 2 ∧ j.val = 2) ∨ (x.val = 3 ∧ j.val = 1) ∨ (x.val = 4 ∧ j.val = 0) then -1 else 1

lemma sgz_sq (x : Fin 5) (j : Fin 3) : sgz x j * sgz x j = 1 := by
  revert x j; decide

lemma sgz_prod : ∀ x x' : Fin 5, x.val ≠ 0 → x'.val ≠ 0 → x ≠ x' →
    ∃ j0 : Fin 3, ∃ b : Bool, ∀ j, sgz x j * sgz x' j =
      (if b then 1 else -1) * (if j = j0 then -1 else 1) := by
  decide

/-- Alice's basis vectors: the standard basis (`x = 0`), the Fourier basis (`x = 1`) and
three sign-flipped Fourier bases. -/
noncomputable def A (x : Fin 5) (a : Fin 3) : Fin 3 → ℂ :=
  if x.val = 0 then Pi.single a 1 else fun j => (sgz x j : ℂ) * w (j * a) / (Real.sqrt 3 : ℂ)

lemma sqrt3C : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, s3]; norm_num

lemma sqrt3C_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

lemma star_sgz (x : Fin 5) (j : Fin 3) : star ((sgz x j : ℤ) : ℂ) = (sgz x j : ℂ) := by
  simp

lemma entry_prod (s s' : ℤ) (u v : ℂ) :
    star ((s : ℂ) * u / (Real.sqrt 3 : ℂ)) * ((s' : ℂ) * v / (Real.sqrt 3 : ℂ)) =
      ((s * s' : ℤ) : ℂ) * (star u * v) / 3 := by
  have hs : star (s : ℂ) = s := by simp
  have h3 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
  rw [star_div₀, star_mul', hs, h3, div_mul_div_comm, sqrt3C]
  push_cast; ring

lemma star_w_mul_self (m : Fin 3) : star (w m) * w m = 1 := by
  rw [show star (w m) * w m = (Complex.normSq (w m) : ℂ) from
    (Complex.normSq_eq_conj_mul_self).symm, normSq_w]; simp

lemma A_entry (x : Fin 5) (hx : x.val ≠ 0) (a j : Fin 3) :
    star (A x a j) * A x a j = 1 / 3 := by
  simp only [A, if_neg hx]
  rw [entry_prod, sgz_sq, star_w_mul_self]; simp

lemma A_orth (x : Fin 5) (a a' : Fin 3) :
    star (A x a) ⬝ᵥ A x a' = if a = a' then 1 else 0 := by
  by_cases hx : x.val = 0
  · simp only [A, if_pos hx]
    by_cases h : a = a'
    · subst h; simp [dotProduct, Pi.single_apply]
    · rw [if_neg h]; simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = a
      · subst hj; simp [Pi.single_apply, Ne.symm h]
      · simp [Pi.single_apply, hj]
  · simp only [A, if_neg hx, dotProduct, Pi.star_apply]
    simp only [entry_prod, sgz_sq, Int.cast_one, one_mul, ← Finset.sum_div, w_orth]
    split_ifs <;> simp

lemma A_cross (x x' : Fin 5) (hx : x.val ≠ 0) (hx' : x'.val ≠ 0) (hne : x ≠ x') (a a' : Fin 3) :
    ‖star (A x a) ⬝ᵥ A x' a'‖ ≤ if a = a' then 1 / 3 else 2 / 3 := by
  obtain ⟨j0, b, hb⟩ := sgz_prod x x' hx hx' hne
  set ε : ℂ := if b then 1 else -1 with hε
  have hεn : ‖ε‖ = 1 := by rw [hε]; split_ifs <;> simp
  have hdot : star (A x a) ⬝ᵥ A x' a' =
      ε / 3 * ((if a = a' then 3 else 0) - 2 * (star (w (j0 * a)) * w (j0 * a'))) := by
    simp only [A, if_neg hx, if_neg hx', dotProduct, Pi.star_apply, entry_prod]
    have h2 : ∀ j : Fin 3, ((sgz x j * sgz x' j : ℤ) : ℂ) = ε * (if j = j0 then -1 else 1) := by
      intro j
      rw [hb j, hε]
      split_ifs <;> simp
    simp only [h2]
    have e : ∀ j : Fin 3, ε * (if j = j0 then (-1 : ℂ) else 1) * (star (w (j * a)) * w (j * a')) / 3 =
        ε / 3 * (star (w (j * a)) * w (j * a') -
          (if j = j0 then 2 * (star (w (j * a)) * w (j * a')) else 0)) := by
      intro j; split_ifs <;> ring
    simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, w_orth, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [hdot, norm_mul, norm_div, hεn]
  have hw1 : ∀ m, ‖w m‖ = 1 := fun m => by
    have := normSq_w m
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (w m)]
  have hw : ‖star (w (j0 * a)) * w (j0 * a')‖ = 1 := by
    rw [norm_mul, norm_star, hw1, hw1]; norm_num
  split_ifs with h
  · subst h
    rw [star_w_mul_self]; norm_num
  · rw [zero_sub, norm_neg, norm_mul, hw]; norm_num


/-- Bob's normalized post-measurement vectors. -/
noncomputable def v (lam : Fin 3 → ℝ) (x : Fin 5) (a : Fin 3) : Fin 3 → ℂ :=
  if x.val = 0 then Pi.single a 1
  else fun b => (Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * star (A x a b)

lemma norm_A (x : Fin 5) (hx : x.val ≠ 0) (a j : Fin 3) : ‖A x a j‖ = 1 / Real.sqrt 3 := by
  have h := A_entry x hx a j
  have h2 : (Complex.normSq (A x a j) : ℂ) = 1 / 3 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact h
  have h3 : Complex.normSq (A x a j) = 1 / 3 := by
    have := congrArg Complex.re h2; simpa using this
  rw [Complex.normSq_eq_norm_sq] at h3
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have h4 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have := norm_nonneg (A x a j)
  have h5 : 0 ≤ 1 / Real.sqrt 3 := by positivity
  nlinarith [sq_nonneg (‖A x a j‖ - 1 / Real.sqrt 3), sq_nonneg (‖A x a j‖ + 1 / Real.sqrt 3)]

lemma v_unit (lam : Fin 3 → ℝ) (hlam : IsSchmidtCoeffs lam) (x : Fin 5) (a : Fin 3) :
    star (v lam x a) ⬝ᵥ v lam x a = 1 := by
  by_cases hx : x.val = 0
  · simp only [v, if_pos hx]; simp [dotProduct, Pi.single_apply]
  · simp only [v, if_neg hx, dotProduct, Pi.star_apply]
    have : ∀ b, star ((Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * star (A x a b)) *
        ((Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * star (A x a b)) = (lam b : ℂ) := by
      intro b
      have h1 : star (Real.sqrt (lam b) : ℂ) = (Real.sqrt (lam b) : ℂ) := Complex.conj_ofReal _
      have h2 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
      rw [star_mul', star_mul', h1, h2, star_star]
      have h3 : A x a b * star (A x a b) = 1 / 3 := by rw [mul_comm]; exact A_entry x hx a b
      have h4 : (Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ) = (lam b : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam.1 b)]
      calc (Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * A x a b *
            ((Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * star (A x a b))
          = ((Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ)) *
              ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (A x a b * star (A x a b)) := by ring
        _ = (lam b : ℂ) := by rw [h3, h4, sqrt3C]; ring
    simp only [this]
    rw [← Complex.ofReal_sum, hlam.2]; simp

lemma postVec_v (lam : Fin 3 → ℝ) (x : Fin 5) (a : Fin 3) :
    ∃ c : ℂ, AppE.postVec (schmidtVec lam) (A x a) = c • v lam x a := by
  have hpv : ∀ E : Fin 3 → ℂ, AppE.postVec (schmidtVec lam) E =
      fun b => star (E b) * (Real.sqrt (lam b) : ℂ) := by
    intro E; ext b
    simp only [AppE.postVec, schmidtVec]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · simp
  by_cases hx : x.val = 0
  · refine ⟨(Real.sqrt (lam a) : ℂ), ?_⟩
    rw [hpv]; ext b
    simp only [v, A, if_pos hx, Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  · refine ⟨((1 / Real.sqrt 3 : ℝ) : ℂ), ?_⟩
    rw [hpv]; ext b
    simp only [v, if_neg hx, Pi.smul_apply, smul_eq_mul]
    have hsd : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3C_ne
    push_cast
    field_simp

lemma ov0 (lam : Fin 3 → ℝ) (hlam : IsSchmidtCoeffs lam) (x' : Fin 5) (hx' : x'.val ≠ 0)
    (a a' : Fin 3) : ‖star (v lam 0 a) ⬝ᵥ v lam x' a'‖ ≤ Real.sqrt (lamMax lam) := by
  have e : star (v lam 0 a) ⬝ᵥ v lam x' a' = (Real.sqrt (lam a) : ℂ) * (Real.sqrt 3 : ℂ) *
      star (A x' a' a) := by
    simp only [v, if_neg hx', Fin.val_zero, if_true]
    simp [dotProduct, Pi.single_apply]
  rw [e, norm_mul, norm_mul, norm_star, norm_A x' hx' a' a, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [mul_assoc, mul_one_div_cancel hs, mul_one]
  exact Real.sqrt_le_sqrt (le_ciSup (Finite.bddAbove_range lam) a)

lemma ovB (lam : Fin 3 → ℝ) (hlam : IsSchmidtCoeffs lam) (x x' : Fin 5) (hx : x.val ≠ 0)
    (hx' : x'.val ≠ 0) (a a' : Fin 3) :
    ‖star (v lam x a) ⬝ᵥ v lam x' a'‖ ≤
      1 - 3 * lamMin lam * (1 - ‖star (A x a) ⬝ᵥ A x' a'‖) := by
  set m := lamMin lam with hm
  have hle : ∀ b, m ≤ lam b := fun b => ciInf_le (Finite.bddBelow_range lam) b
  have hm0 : 0 ≤ m := by
    obtain ⟨b, hb⟩ := exists_eq_ciInf_of_finite (f := lam)
    rw [hm, lamMin, ← hb]; exact hlam.1 b
  set u : Fin 3 → ℂ := fun b => A x a b * star (A x' a' b) with hu
  have hun : ∀ b, ‖u b‖ = 1 / 3 := by
    intro b
    rw [hu]; simp only
    rw [norm_mul, norm_star, norm_A x hx, norm_A x' hx']
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hsum : ∑ b, u b = star (star (A x a) ⬝ᵥ A x' a') := by
    simp only [hu, dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  have hdot : star (v lam x a) ⬝ᵥ v lam x' a' = ∑ b, (3 * lam b : ℝ) * u b := by
    simp only [v, if_neg hx, if_neg hx', dotProduct, Pi.star_apply, hu]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : star (Real.sqrt (lam b) : ℂ) = (Real.sqrt (lam b) : ℂ) := Complex.conj_ofReal _
    have h2 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
    rw [star_mul', star_mul', h1, h2, star_star]
    have h4 : (Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ) = (lam b : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam.1 b)]
    push_cast
    calc (Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * A x a b *
          ((Real.sqrt (lam b) : ℂ) * (Real.sqrt 3 : ℂ) * star (A x' a' b))
        = ((Real.sqrt (lam b) : ℂ) * (Real.sqrt (lam b) : ℂ)) *
            ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (A x a b * star (A x' a' b)) := by ring
      _ = 3 * (lam b : ℂ) * (A x a b * star (A x' a' b)) := by rw [h4, sqrt3C]; ring
  have hsplit : ∑ b, (3 * lam b : ℝ) * u b =
      ((3 * m : ℝ) : ℂ) * ∑ b, u b + ∑ b, ((3 * (lam b - m) : ℝ) : ℂ) * u b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  rw [hdot, hsplit]
  calc ‖((3 * m : ℝ) : ℂ) * ∑ b, u b + ∑ b, ((3 * (lam b - m) : ℝ) : ℂ) * u b‖
      ≤ ‖((3 * m : ℝ) : ℂ) * ∑ b, u b‖ + ‖∑ b, ((3 * (lam b - m) : ℝ) : ℂ) * u b‖ :=
        norm_add_le _ _
    _ ≤ 3 * m * ‖star (A x a) ⬝ᵥ A x' a'‖ + ∑ b, (lam b - m) := by
        gcongr
        · rw [norm_mul, hsum, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
          rw [norm_mul, hun, Complex.norm_real, Real.norm_of_nonneg (by linarith [hle b])]
          ring
    _ = 1 - 3 * m * (1 - ‖star (A x a) ⬝ᵥ A x' a'‖) := by
        rw [Finset.sum_sub_distrib, hlam.2]; simp; ring

end AppF


open AppE AppF JRS FullNonlocality Matrix in
/-- Result (Appendix F) (arXiv:2604.26605v1, Eq. (F6), p. 14). -/
theorem solution (lam : Fin 3 → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hmin : (22 - Real.sqrt 259) / 18 ≤ lamMin lam) :
    IsFullyNonlocalState (pureState (schmidtVec lam)) := by
  have hρ : IsDensityMatrix (pureState (schmidtVec lam)) := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, schmidtVec]
    have : ∀ i : Fin 3, ∑ j : Fin 3, (if i = j then (Real.sqrt (lam i) : ℂ) else 0) *
        star (if i = j then (Real.sqrt (lam i) : ℂ) else 0) = (lam i : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam.1 i)]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    simp only [this]
    rw [← Complex.ofReal_sum, hlam.2]; simp
  refine (theorem_2 _ hρ).mpr ⟨5, 3, fun x a => vecMulVec (A x a) (star (A x a)),
    fun x => ⟨fun a => Matrix.posSemidef_vecMulVec_self_star _, onb_complete (A x) (A_orth x)⟩,
    fun α => ?_⟩
  simp only [condOp_pure]
  set V : Fin 5 → Fin 3 → ℂ := fun x => v lam x (α x) with hV
  have hunit : ∀ x, star (V x) ⬝ᵥ V x = 1 := fun x => v_unit lam hlam x (α x)
  set G : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun x y => star (V x) ⬝ᵥ V y with hG
  have hGpsd : G.PosSemidef := by
    set W : Matrix (Fin 3) (Fin 5) ℂ := Matrix.of fun j x => V x j with hW
    have : G = Wᴴ * W := by
      ext x y; simp [hG, hW, Matrix.mul_apply, dotProduct]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self W
  have hGtr : G.trace.re = 5 := by
    simp [Matrix.trace, hG, hunit, Fin.sum_univ_five]
  set m := lamMin lam with hm
  have hle : ∀ b, m ≤ lam b := fun b => ciInf_le (Finite.bddBelow_range lam) b
  have hsum3 : lam 0 + lam 1 + lam 2 = 1 := by
    have := hlam.2; rw [Fin.sum_univ_three] at this; exact this
  have hm0 : 0 ≤ m := by
    obtain ⟨b, hb⟩ := exists_eq_ciInf_of_finite (f := lam)
    rw [hm, lamMin, ← hb]; exact hlam.1 b
  have hm13 : m ≤ 1 / 3 := by linarith [hle 0, hle 1, hle 2]
  have hL : lamMax lam ≤ 1 - 2 * m := by
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := lam)
    rw [lamMax, ← hk]
    fin_cases k <;> simp <;> linarith [hle 0, hle 1, hle 2]
  have hsym : ∀ x y, Complex.normSq (G x y) = Complex.normSq (G y x) := by
    intro x y
    have hn : ‖G x y‖ = ‖G y x‖ := by
      simp only [hG, Matrix.of_apply]
      rw [← norm_star]; congr 1
      simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hdiag : ∀ x, Complex.normSq (G x x) = 1 := by
    intro x; simp [hG, hunit]
  have b0 : ∀ y : Fin 5, y.val ≠ 0 → Complex.normSq (G 0 y) ≤ lamMax lam := by
    intro y hy
    have h1 := ov0 lam hlam y hy (α 0) (α y)
    have hL0 : 0 ≤ lamMax lam := le_trans (hlam.1 0) (le_ciSup (Finite.bddAbove_range lam) 0)
    rw [Complex.normSq_eq_norm_sq]
    calc ‖G 0 y‖ ^ 2 ≤ Real.sqrt (lamMax lam) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = lamMax lam := Real.sq_sqrt hL0
  have b0' : ∀ y : Fin 5, y.val ≠ 0 → Complex.normSq (G y 0) ≤ lamMax lam := by
    intro y hy; rw [hsym]; exact b0 y hy
  have bgen : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → x ≠ y →
      ‖G x y‖ ≤ 1 - 3 * m * (1 - (if α x = α y then 1 / 3 else 2 / 3)) := by
    intro x y hx hy hxy
    have h1 := ovB lam hlam x y hx hy (α x) (α y)
    have h2 := A_cross x y hx hy hxy (α x) (α y)
    have : 1 - 3 * m * (1 - ‖star (A x (α x)) ⬝ᵥ A y (α y)‖) ≤
        1 - 3 * m * (1 - (if α x = α y then 1 / 3 else 2 / 3)) := by nlinarith
    exact le_trans h1 this
  have bw : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → x ≠ y →
      Complex.normSq (G x y) ≤ (1 - m) ^ 2 := by
    intro x y hx hy hxy
    have h1 := bgen x y hx hy hxy
    have h2 : ‖G x y‖ ≤ 1 - m := by
      refine le_trans h1 ?_
      split_ifs <;> nlinarith
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have bs : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → x ≠ y → α x = α y →
      Complex.normSq (G x y) ≤ (1 - 2 * m) ^ 2 := by
    intro x y hx hy hxy hα
    have h1 := bgen x y hx hy hxy
    rw [if_pos hα] at h1
    have h2 : ‖G x y‖ ≤ 1 - 2 * m := by nlinarith
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hq : 5 + 8 * lamMax lam + 10 * (1 - m) ^ 2 + 2 * (1 - 2 * m) ^ 2 ≤ 25 / 2 := by
    have h259 : Real.sqrt 259 * Real.sqrt 259 = 259 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 259 := Real.sqrt_nonneg _
    have hr : Real.sqrt 259 < 22 := by nlinarith
    -- `18 m² − 44 m + 25/2 = 18 (m − r₁)(m − r₂)` with `r₁ ≤ m ≤ 1/3 ≤ r₂`
    have hfac : (m - (22 - Real.sqrt 259) / 18) * (m - (22 + Real.sqrt 259) / 18) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · linarith
      · nlinarith
    nlinarith
  have pig : ∀ a1 a2 a3 a4 : Fin 3,
      a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a2 = a3 ∨ a2 = a4 ∨ a3 = a4 := by decide
  have hF : ∑ x, ∑ y, Complex.normSq (G x y) ≤ (5 : ℝ) ^ 2 / 2 := by
    simp only [Fin.sum_univ_five]
    rcases pig (α 1) (α 2) (α 3) (α 4) with h | h | h | h | h | h
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 1 2 (by decide) (by decide) (by decide) h, bs 2 1 (by decide) (by decide) (by decide) h.symm]
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 1 3 (by decide) (by decide) (by decide) h, bs 3 1 (by decide) (by decide) (by decide) h.symm]
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 1 4 (by decide) (by decide) (by decide) h, bs 4 1 (by decide) (by decide) (by decide) h.symm]
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 2 3 (by decide) (by decide) (by decide) h, bs 3 2 (by decide) (by decide) (by decide) h.symm]
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 2 4 (by decide) (by decide) (by decide) h, bs 4 2 (by decide) (by decide) (by decide) h.symm]
    · linarith [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, b0 1 (by decide), b0' 1 (by decide), b0 2 (by decide), b0' 2 (by decide), b0 3 (by decide), b0' 3 (by decide), b0 4 (by decide), b0' 4 (by decide), bw 1 2 (by decide) (by decide) (by decide), bw 1 3 (by decide) (by decide) (by decide), bw 1 4 (by decide) (by decide) (by decide), bw 2 1 (by decide) (by decide) (by decide), bw 2 3 (by decide) (by decide) (by decide), bw 2 4 (by decide) (by decide) (by decide), bw 3 1 (by decide) (by decide) (by decide), bw 3 2 (by decide) (by decide) (by decide), bw 3 4 (by decide) (by decide) (by decide), bw 4 1 (by decide) (by decide) (by decide), bw 4 2 (by decide) (by decide) (by decide), bw 4 3 (by decide) (by decide) (by decide), bs 3 4 (by decide) (by decide) (by decide) h, bs 4 3 (by decide) (by decide) (by decide) h.symm]
  obtain ⟨N, ⟨hNpsd, hN0, -⟩, hNsum⟩ := incoherent_of_frob G hGpsd 5 hGtr hF
  obtain ⟨M, hMpsd, hMsum, hMzero⟩ := antidist_of_incoherent (by norm_num) V N hNpsd hN0 hNsum
  refine ⟨M, ⟨hMpsd, hMsum⟩, fun i => ?_⟩
  obtain ⟨c, hc⟩ := postVec_v lam i (α i)
  dsimp only
  rw [hc, trace_mul_vecMulVec, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  have := hMzero i
  simp only [hV] at this
  rw [this]; simp
