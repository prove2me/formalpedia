-- Prove2me | solution 1 for FullNonlocality.result_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:56:02.720251+00:00
-- url     : https://prove2.me/submissions/bbb2df61-a787-4fcd-86c2-680a26630c2b

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

open FullNonlocality
open BellDetEff.TwoParty

namespace R4Aux

variable {d : ℕ}

/-- A positive semidefinite matrix factors as `A = Cᴴ C` (entrywise). -/
lemma psd_factor {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ C : Matrix (Fin d) (Fin d) ℂ, ∀ i k, A i k = ∑ r, star (C r i) * C r k := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  set μ := hA.1.eigenvalues with hμ
  refine ⟨fun r i => (Real.sqrt (μ r) : ℂ) * star (U i r), ?_⟩
  intro i k
  have h := hA.1.spectral_theorem
  have h2 : A i k = (U * diagonal (fun j => ((μ j : ℝ) : ℂ)) * star U :
      Matrix (Fin d) (Fin d) ℂ) i k := by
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

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The amplitude `∑_k √λ_k C_{rk} D_{sk}`. -/
noncomputable def amp (lam : Fin d → ℝ) (C D : Matrix (Fin d) (Fin d) ℂ) (r s : Fin d) : ℂ :=
  ∑ k, (Real.sqrt (lam k) : ℂ) * (C r k * D s k)

/-- `Tr[(A ⊗ B)|ψ⟩⟨ψ|] = ∑_{r,s} |∑_k √λ_k C_{rk} D_{sk}|²` for `A = C†C`, `B = D†D`. -/
lemma re_trace_factor (lam : Fin d → ℝ) {A B C D : Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i k, A i k = ∑ r, star (C r i) * C r k)
    (hB : ∀ i k, B i k = ∑ s, star (D s i) * D s k) :
    ((A ⊗ₖ B) * pureState (schmidtVec lam)).trace.re = ∑ r, ∑ s, ‖amp lam C D r s‖ ^ 2 := by
  have e : ∀ i k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) * (A i k * B i k) =
      ∑ r, ∑ s, star ((Real.sqrt (lam i) : ℂ) * (C r i * D s i)) *
        ((Real.sqrt (lam k) : ℂ) * (C r k * D s k)) := by
    intro i k
    rw [hA i k, hB i k, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 : ∀ r s, star (amp lam C D r s) * amp lam C D r s =
      ∑ i, ∑ k, star ((Real.sqrt (lam i) : ℂ) * (C r i * D s i)) *
        ((Real.sqrt (lam k) : ℂ) * (C r k * D s k)) := by
    intro r s
    simp only [amp, star_sum]
    rw [Finset.sum_mul_sum]
  have key : ∑ i, ∑ k, ((Real.sqrt (lam i) : ℂ) * Real.sqrt (lam k)) * (A i k * B i k) =
      ∑ r, ∑ s, star (amp lam C D r s) * amp lam C D r s := by
    simp only [e, e2]
    calc _ = ∑ i, ∑ r, ∑ k, ∑ s, star ((Real.sqrt (lam i) : ℂ) * (C r i * D s i)) *
          ((Real.sqrt (lam k) : ℂ) * (C r k * D s k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ r, ∑ s, ∑ k, star ((Real.sqrt (lam i) : ℂ) * (C r i * D s i)) *
          ((Real.sqrt (lam k) : ℂ) * (C r k * D s k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ s, ∑ k, star ((Real.sqrt (lam i) : ℂ) * (C r i * D s i)) *
          ((Real.sqrt (lam k) : ℂ) * (C r k * D s k)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [trace_formula, key]
  simp only [star_mul_self_eq, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Diagonal entries of `C†C`. -/
lemma diag_factor {A C : Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i k, A i k = ∑ r, star (C r i) * C r k) (i : Fin d) :
    A i i = ((∑ r, ‖C r i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hA i i]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [star_mul_self_eq]
  push_cast; ring

/-- For a POVM `E = (C_a†C_a)_a`: `∑_a ∑_r |C_{a,ri}|² = 1`. -/
lemma povm_col_sum {m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hC : ∀ a i k, E a i k = ∑ r, star (C a r i) * C a r k) (hsum : ∑ a, E a = 1)
    (i : Fin d) : ∑ a, ∑ r, ‖C a r i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hsum i) i
  simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h
  simp only [fun a => diag_factor (hC a) i] at h
  exact_mod_cast h

/-- For a POVM `E = (C_a†C_a)_a`: `∑_a ∑_r ∑_k |C_{a,rk}|² = d`. -/
lemma povm_total {m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hC : ∀ a i k, E a i k = ∑ r, star (C a r i) * C a r k) (hsum : ∑ a, E a = 1) :
    ∑ a, ∑ r, ∑ k, ‖C a r k‖ ^ 2 = d := by
  have h : ∀ k, ∑ a, ∑ r, ‖C a r k‖ ^ 2 = 1 := povm_col_sum E C hC hsum
  calc ∑ a, ∑ r, ∑ k, ‖C a r k‖ ^ 2 = ∑ a, ∑ k, ∑ r, ‖C a r k‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ r, ‖C a r k‖ ^ 2 := Finset.sum_comm
    _ = ∑ _k : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun k _ => h k
    _ = d := by simp

/-- The pair estimate: if `∑_k |c_k|² ≤ D2 |c_{i0}|²` and `∑_k |e_k|² ≤ D2 |e_{i0}|²`, then
`|∑_k √λ_k c_k e_k| ≥ (√λ_{i0} − √l1 (D2 − 1)) |c_{i0}| |e_{i0}|`. -/
lemma pair_bound (lam : Fin d → ℝ) (i0 : Fin d) (l1 : ℝ) (htail : ∀ k, k ≠ i0 → lam k ≤ l1)
    (D2 : ℝ) (hD2 : 1 ≤ D2) (c e : Fin d → ℂ)
    (hc : ∑ k, ‖c k‖ ^ 2 ≤ D2 * ‖c i0‖ ^ 2) (he : ∑ k, ‖e k‖ ^ 2 ≤ D2 * ‖e i0‖ ^ 2) :
    (Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1)) * (‖c i0‖ * ‖e i0‖) ≤
      ‖∑ k, (Real.sqrt (lam k) : ℂ) * (c k * e k)‖ := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k => (Real.sqrt (lam k) : ℂ) * (c k * e k)) (Finset.mem_univ i0)
  set Hd := (Real.sqrt (lam i0) : ℂ) * (c i0 * e i0) with hHd
  set Tl := ∑ k ∈ Finset.univ.erase i0, (Real.sqrt (lam k) : ℂ) * (c k * e k) with hTl
  have hHdn : ‖Hd‖ = Real.sqrt (lam i0) * (‖c i0‖ * ‖e i0‖) := by
    rw [hHd, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcs := Finset.add_sum_erase Finset.univ (fun k => ‖c k‖ ^ 2) (Finset.mem_univ i0)
  have hes := Finset.add_sum_erase Finset.univ (fun k => ‖e k‖ ^ 2) (Finset.mem_univ i0)
  have htc : ∑ k ∈ Finset.univ.erase i0, ‖c k‖ ^ 2 ≤ (D2 - 1) * ‖c i0‖ ^ 2 := by
    linarith
  have hte : ∑ k ∈ Finset.univ.erase i0, ‖e k‖ ^ 2 ≤ (D2 - 1) * ‖e i0‖ ^ 2 := by
    linarith
  have hsc : Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖c k‖ ^ 2) ≤
      Real.sqrt (D2 - 1) * ‖c i0‖ := by
    calc Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖c k‖ ^ 2) ≤
        Real.sqrt ((D2 - 1) * ‖c i0‖ ^ 2) := Real.sqrt_le_sqrt htc
      _ = Real.sqrt (D2 - 1) * ‖c i0‖ := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
  have hse : Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖e k‖ ^ 2) ≤
      Real.sqrt (D2 - 1) * ‖e i0‖ := by
    calc Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖e k‖ ^ 2) ≤
        Real.sqrt ((D2 - 1) * ‖e i0‖ ^ 2) := Real.sqrt_le_sqrt hte
      _ = Real.sqrt (D2 - 1) * ‖e i0‖ := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)]
  have hTln : ‖Tl‖ ≤ Real.sqrt l1 * ((D2 - 1) * (‖c i0‖ * ‖e i0‖)) := by
    calc ‖Tl‖ ≤ ∑ k ∈ Finset.univ.erase i0, ‖(Real.sqrt (lam k) : ℂ) * (c k * e k)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.univ.erase i0, Real.sqrt (lam k) * (‖c k‖ * ‖e k‖) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ k ∈ Finset.univ.erase i0, Real.sqrt l1 * (‖c k‖ * ‖e k‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (htail k (Finset.ne_of_mem_erase hk))) (by positivity)
      _ = Real.sqrt l1 * ∑ k ∈ Finset.univ.erase i0, ‖c k‖ * ‖e k‖ := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt l1 * (Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖c k‖ ^ 2) *
            Real.sqrt (∑ k ∈ Finset.univ.erase i0, ‖e k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt l1 * ((Real.sqrt (D2 - 1) * ‖c i0‖) * (Real.sqrt (D2 - 1) * ‖e i0‖)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul hsc hse (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt l1 * ((D2 - 1) * (‖c i0‖ * ‖e i0‖)) := by
          have : Real.sqrt (D2 - 1) * Real.sqrt (D2 - 1) = D2 - 1 :=
            Real.mul_self_sqrt (by linarith)
          rw [show Real.sqrt l1 * ((Real.sqrt (D2 - 1) * ‖c i0‖) * (Real.sqrt (D2 - 1) * ‖e i0‖)) =
            Real.sqrt l1 * ((Real.sqrt (D2 - 1) * Real.sqrt (D2 - 1)) * (‖c i0‖ * ‖e i0‖)) by ring,
            this]
  have hVeq : ∑ k, (Real.sqrt (lam k) : ℂ) * (c k * e k) = Hd + Tl := by rw [← hsplit]
  have htri : ‖Hd‖ - ‖Tl‖ ≤ ‖Hd + Tl‖ := by
    have := norm_sub_le (Hd + Tl) Tl
    simp only [add_sub_cancel_right] at this
    linarith
  rw [hVeq]
  nlinarith [hHdn, hTln, htri]

/-- Squared form of the pair estimate. -/
lemma pair_bound_sq (lam : Fin d → ℝ) (i0 : Fin d) (l1 : ℝ) (htail : ∀ k, k ≠ i0 → lam k ≤ l1)
    (D2 : ℝ) (hD2 : 1 ≤ D2) (hκ : 0 ≤ Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1))
    (c e : Fin d → ℂ)
    (hc : ∑ k, ‖c k‖ ^ 2 ≤ D2 * ‖c i0‖ ^ 2) (he : ∑ k, ‖e k‖ ^ 2 ≤ D2 * ‖e i0‖ ^ 2) :
    (Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1)) ^ 2 * (‖c i0‖ ^ 2 * ‖e i0‖ ^ 2) ≤
      ‖∑ k, (Real.sqrt (lam k) : ℂ) * (c k * e k)‖ ^ 2 := by
  have h := pair_bound lam i0 l1 htail D2 hD2 c e hc he
  have h0 : 0 ≤ (Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1)) * (‖c i0‖ * ‖e i0‖) :=
    mul_nonneg hκ (by positivity)
  calc (Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1)) ^ 2 * (‖c i0‖ ^ 2 * ‖e i0‖ ^ 2) =
      ((Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1)) * (‖c i0‖ * ‖e i0‖)) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ h0 h 2

/-- The weight carried by the "bad" rows is at most `T / D2`. -/
lemma bad_sum {m : ℕ} (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (i0 : Fin d) (D2 T : ℝ)
    (hD2 : 0 < D2) (htot : ∑ a, ∑ r, ∑ k, ‖C a r k‖ ^ 2 = T) :
    ∑ a, ∑ r ∈ Finset.univ.filter (fun r => ¬ (∑ k, ‖C a r k‖ ^ 2 ≤ D2 * ‖C a r i0‖ ^ 2)),
      ‖C a r i0‖ ^ 2 ≤ T / D2 := by
  rw [← htot, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_div]
  have h2 : ∀ r ∈ Finset.univ.filter (fun r => ¬ (∑ k, ‖C a r k‖ ^ 2 ≤ D2 * ‖C a r i0‖ ^ 2)),
      ‖C a r i0‖ ^ 2 ≤ (∑ k, ‖C a r k‖ ^ 2) / D2 := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [le_div_iff₀ hD2]
    linarith [not_le.mp hr.2]
  refine le_trans (Finset.sum_le_sum h2) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro r _ _
  exact div_nonneg (Finset.sum_nonneg fun k _ => by positivity) hD2.le


/-- `∑_{α} ∏_{x'} W_{x'}(α_{x'}) · [α_x = a] = W_x(a)` when every `W_{x'}` sums to `1`. -/
lemma sum_prod_indicator {n m : ℕ} (W : Fin n → Fin m → ℝ) (hW : ∀ x, ∑ k, W x k = 1)
    (x : Fin n) (a : Fin m) :
    ∑ α : Fin n → Fin m, (∏ x', W x' (α x')) * (if α x = a then 1 else 0) = W x a := by
  set g : Fin n → Fin m → ℝ := fun x' k =>
    W x' k * (if x' = x then (if k = a then 1 else 0) else 1) with hg
  have h1 : ∀ α : Fin n → Fin m, (∏ x', W x' (α x')) * (if α x = a then 1 else 0) =
      ∏ x', g x' (α x') := by
    intro α
    simp only [hg, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp
  have h2 : ∑ α : Fin n → Fin m, ∏ x', g x' (α x') = ∏ x', ∑ k, g x' k := by
    rw [← Finset.sum_prod_piFinset, Fintype.piFinset_univ]
  have h3 : ∀ x', ∑ k, g x' k = if x' = x then W x a else 1 := by
    intro x'
    by_cases hx : x' = x
    · subst hx; simp [hg]
    · simp [hg, hx, hW x']
  simp only [h1, h2, h3]
  rw [Finset.prod_ite_eq']
  simp

/-- A product of probability vectors is a probability vector on the strategies. -/
lemma sum_prod_one {n m : ℕ} (W : Fin n → Fin m → ℝ) (hW : ∀ x, ∑ k, W x k = 1) :
    ∑ α : Fin n → Fin m, ∏ x', W x' (α x') = 1 := by
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin m)) W
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp [hW]

/-- If `p ≥ c · (W_A ⊗ W_B)` entrywise for probability vectors `W_A(·|x)`, `W_B(·|y)` and
`0 ≤ c < 1`, then `LC(p) ≥ c`. -/
lemma lc_of_product_bound {n n' mA mB : ℕ} (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (hp : IsBehaviour p) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (WA : Fin n → Fin mA → ℝ) (WB : Fin n' → Fin mB → ℝ)
    (hWA0 : ∀ x a, 0 ≤ WA x a) (hWA1 : ∀ x, ∑ a, WA x a = 1)
    (hWB0 : ∀ y b, 0 ≤ WB y b) (hWB1 : ∀ y, ∑ b, WB y b = 1)
    (hbound : ∀ a b x y, c * (WA x a * WB y b) ≤ p a b x y) :
    c ≤ localContent p := by
  set pL : Fin mA → Fin mB → Fin n → Fin n' → ℝ := fun a b x y => WA x a * WB y b with hpL
  have hloc : IsLocal pL := by
    refine ⟨fun α β => (∏ x, WA x (α x)) * (∏ y, WB y (β y)), ⟨?_, ?_⟩, ?_⟩
    · intro α β
      exact mul_nonneg (Finset.prod_nonneg fun x _ => hWA0 x _)
        (Finset.prod_nonneg fun y _ => hWB0 y _)
    · rw [← Finset.sum_mul_sum, sum_prod_one WA hWA1, sum_prod_one WB hWB1, mul_one]
    · funext a b x y
      simp only [hpL, localMix, deterministic]
      have e : ∀ (α : Fin n → Fin mA) (β : Fin n' → Fin mB),
          (∏ x, WA x (α x)) * (∏ y, WB y (β y)) * (if α x = a ∧ β y = b then (1 : ℝ) else 0) =
          ((∏ x, WA x (α x)) * (if α x = a then 1 else 0)) *
            ((∏ y, WB y (β y)) * (if β y = b then 1 else 0)) := by
        intro α β
        by_cases h1 : α x = a <;> by_cases h2 : β y = b <;> simp [h1, h2]
      simp only [e]
      rw [← Finset.sum_mul_sum, sum_prod_indicator WA hWA1, sum_prod_indicator WB hWB1]
  set pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
    fun a b x y => (p a b x y - c * pL a b x y) / (1 - c) with hpNL
  have h1c : 0 < 1 - c := by linarith
  have hNL : IsBehaviour pNL := by
    constructor
    · intro a b x y
      apply div_nonneg _ h1c.le
      have := hbound a b x y
      simp only [hpL]; linarith
    · intro x y
      simp only [hpNL, hpL]
      have e1 : ∀ a, ∑ b, (p a b x y - c * (WA x a * WB y b)) / (1 - c) =
          (∑ b, p a b x y - c * WA x a * ∑ b, WB y b) / (1 - c) := by
        intro a
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      simp only [e1, hWB1 y, mul_one]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hWA1 x, mul_one]
      have hs : ∑ a, ∑ b, p a b x y = 1 := hp.2 x y
      rw [hs]
      field_simp
  have hmem : c ∈ LocalWeights p := by
    refine ⟨hc0, hc1.le, pL, pNL, hloc, hNL, fun a b x y => ?_⟩
    simp only [hpNL]
    field_simp
    ring
  have hbdd : BddAbove (LocalWeights p) := ⟨1, fun q hq => hq.2.1⟩
  exact le_csSup hbdd hmem


/-- The quantum distribution of the Schmidt state under POVMs is a behaviour. -/
lemma isBehaviour (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) {n n' mA mB : ℕ}
    (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ)
    (CA : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
    (CB : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ)
    (hCA : ∀ x a i k, A x a i k = ∑ r, star (CA x a r i) * CA x a r k)
    (hCB : ∀ y b i k, B y b i k = ∑ s, star (CB y b s i) * CB y b s k)
    (hA : ∀ x, ∑ a, A x a = 1) (hB : ∀ y, ∑ b, B y b = 1) :
    IsBehaviour (quantumBehaviour (pureState (schmidtVec lam)) A B) := by
  constructor
  · intro a b x y
    simp only [quantumBehaviour]
    rw [re_trace_factor lam (hCA x a) (hCB y b)]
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
    rw [e, hA x, hB y]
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

/-- The good rows of a factor carry weight at least `1 − d/D2`. -/
lemma good_weight {m : ℕ} (E : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hC : ∀ a i k, E a i k = ∑ r, star (C a r i) * C a r k) (hsum : ∑ a, E a = 1)
    (i0 : Fin d) (D2 : ℝ) (hD2 : 0 < D2) :
    1 - d / D2 ≤ ∑ a, ∑ r ∈ Finset.univ.filter
      (fun r => ∑ k, ‖C a r k‖ ^ 2 ≤ D2 * ‖C a r i0‖ ^ 2), ‖C a r i0‖ ^ 2 := by
  have htot := povm_col_sum E C hC hsum i0
  have hbad := bad_sum C i0 D2 d hD2 (povm_total E C hC hsum)
  have hsplit : ∀ a, ∑ r, ‖C a r i0‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r => ∑ k, ‖C a r k‖ ^ 2 ≤ D2 * ‖C a r i0‖ ^ 2),
        ‖C a r i0‖ ^ 2 +
      ∑ r ∈ Finset.univ.filter (fun r => ¬ (∑ k, ‖C a r k‖ ^ 2 ≤ D2 * ‖C a r i0‖ ^ 2)),
        ‖C a r i0‖ ^ 2 := fun a => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp only [hsplit, Finset.sum_add_distrib] at htot
  linarith

/-- The main estimate, for a general index `i0` and tail bound `l1`. -/
lemma main_lc (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (i0 : Fin d) (l1 : ℝ) (htail : ∀ k, k ≠ i0 → lam k ≤ l1)
    (hκ : 0 < Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) ^ 2 - 1))
    {n n' mA mB : ℕ} (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ x, IsPOVM (A x)) (hB : ∀ y, IsPOVM (B y)) :
    ((Real.sqrt (lam i0) - Real.sqrt l1 * ((d : ℝ) ^ 2 - 1)) / (d : ℝ) ^ 2) ^ 2 ≤
      localContent (quantumBehaviour (pureState (schmidtVec lam)) A B) := by
  choose CA hCA using fun x a => psd_factor ((hA x).1 a)
  choose CB hCB using fun y b => psd_factor ((hB y).1 b)
  set D2 : ℝ := (d : ℝ) ^ 2 with hD2def
  set κ : ℝ := Real.sqrt (lam i0) - Real.sqrt l1 * (D2 - 1) with hκdef
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD2 : 4 ≤ D2 := by rw [hD2def]; nlinarith
  have hD2pos : 0 < D2 := by linarith
  have hdD2 : (d : ℝ) / D2 ≤ 1 / 2 := by
    rw [hD2def, div_le_iff₀ (by positivity)]; nlinarith
  set GA : Fin n → Fin mA → ℝ := fun x a => ∑ r ∈ Finset.univ.filter
    (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2), ‖CA x a r i0‖ ^ 2 with hGA
  set GB : Fin n' → Fin mB → ℝ := fun y b => ∑ s ∈ Finset.univ.filter
    (fun s => ∑ k, ‖CB y b s k‖ ^ 2 ≤ D2 * ‖CB y b s i0‖ ^ 2), ‖CB y b s i0‖ ^ 2 with hGB
  have hGA0 : ∀ x a, 0 ≤ GA x a := fun x a => Finset.sum_nonneg fun r _ => by positivity
  have hGB0 : ∀ y b, 0 ≤ GB y b := fun y b => Finset.sum_nonneg fun r _ => by positivity
  have hZA : ∀ x, 1 / 2 ≤ ∑ a, GA x a := by
    intro x
    have h := good_weight (A x) (CA x) (hCA x) (hA x).2 i0 D2 hD2pos
    simp only [hGA]
    linarith
  have hZB : ∀ y, 1 / 2 ≤ ∑ b, GB y b := by
    intro y
    have h := good_weight (B y) (CB y) (hCB y) (hB y).2 i0 D2 hD2pos
    simp only [hGB]
    linarith
  set WA : Fin n → Fin mA → ℝ := fun x a => GA x a / ∑ a', GA x a' with hWA
  set WB : Fin n' → Fin mB → ℝ := fun y b => GB y b / ∑ b', GB y b' with hWB
  have hWA0 : ∀ x a, 0 ≤ WA x a := fun x a =>
    div_nonneg (hGA0 x a) (by linarith [hZA x])
  have hWB0 : ∀ y b, 0 ≤ WB y b := fun y b =>
    div_nonneg (hGB0 y b) (by linarith [hZB y])
  have hWA1 : ∀ x, ∑ a, WA x a = 1 := by
    intro x
    simp only [hWA]
    rw [← Finset.sum_div, div_self (by linarith [hZA x])]
  have hWB1 : ∀ y, ∑ b, WB y b = 1 := by
    intro y
    simp only [hWB]
    rw [← Finset.sum_div, div_self (by linarith [hZB y])]
  have hp := isBehaviour lam hlam A B CA CB hCA hCB (fun x => (hA x).2) (fun y => (hB y).2)
  -- `κ ≤ 1`
  have hl0 : lam i0 ≤ 1 := by
    have := Finset.single_le_sum (f := lam) (fun i _ => hlam.1 i) (Finset.mem_univ i0)
    rw [hlam.2] at this; exact this
  have hsq1 : Real.sqrt (lam i0) ≤ 1 := by rw [Real.sqrt_le_one]; exact hl0
  have hl1 : 0 ≤ Real.sqrt l1 * (D2 - 1) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκdef]; linarith
  have hκ0 : 0 < κ := hκ
  have hc0 : 0 ≤ (κ / D2) ^ 2 := sq_nonneg _
  have hc1 : (κ / D2) ^ 2 < 1 := by
    have h1 : κ / D2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hD2pos]; nlinarith
    have h2 : 0 ≤ κ / D2 := div_nonneg hκ0.le hD2pos.le
    nlinarith
  refine lc_of_product_bound _ hp _ hc0 hc1 WA WB hWA0 hWA1 hWB0 hWB1 ?_
  intro a b x y
  -- lower bound on `p`
  have hpq : κ ^ 2 * (GA x a * GB y b) ≤
      quantumBehaviour (pureState (schmidtVec lam)) A B a b x y := by
    simp only [quantumBehaviour]
    rw [re_trace_factor lam (hCA x a) (hCB y b)]
    have step1 : ∑ r ∈ Finset.univ.filter
        (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2),
        ∑ s ∈ Finset.univ.filter
        (fun s => ∑ k, ‖CB y b s k‖ ^ 2 ≤ D2 * ‖CB y b s i0‖ ^ 2),
          κ ^ 2 * (‖CA x a r i0‖ ^ 2 * ‖CB y b s i0‖ ^ 2) ≤
        ∑ r ∈ Finset.univ.filter
        (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2),
        ∑ s ∈ Finset.univ.filter
        (fun s => ∑ k, ‖CB y b s k‖ ^ 2 ≤ D2 * ‖CB y b s i0‖ ^ 2),
          ‖amp lam (CA x a) (CB y b) r s‖ ^ 2 := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
      rw [Finset.mem_filter] at hr hs
      exact pair_bound_sq lam i0 l1 htail D2 (by linarith) hκ0.le
        (fun k => CA x a r k) (fun k => CB y b s k) hr.2 hs.2
    have step2 : ∑ r ∈ Finset.univ.filter
        (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2),
        ∑ s ∈ Finset.univ.filter
        (fun s => ∑ k, ‖CB y b s k‖ ^ 2 ≤ D2 * ‖CB y b s i0‖ ^ 2),
          ‖amp lam (CA x a) (CB y b) r s‖ ^ 2 ≤
        ∑ r, ∑ s, ‖amp lam (CA x a) (CB y b) r s‖ ^ 2 := by
      calc _ ≤ ∑ r ∈ Finset.univ.filter
            (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2),
            ∑ s, ‖amp lam (CA x a) (CB y b) r s‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun s _ _ => by positivity)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun r _ _ => Finset.sum_nonneg fun s _ => by positivity)
    have step0 : κ ^ 2 * (GA x a * GB y b) = ∑ r ∈ Finset.univ.filter
        (fun r => ∑ k, ‖CA x a r k‖ ^ 2 ≤ D2 * ‖CA x a r i0‖ ^ 2),
        ∑ s ∈ Finset.univ.filter
        (fun s => ∑ k, ‖CB y b s k‖ ^ 2 ≤ D2 * ‖CB y b s i0‖ ^ 2),
          κ ^ 2 * (‖CA x a r i0‖ ^ 2 * ‖CB y b s i0‖ ^ 2) := by
      simp only [hGA, hGB]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [step0]
    exact le_trans step1 step2
  -- compare with `c · W_A W_B`
  have hZA' := hZA x
  have hZB' := hZB y
  have hcomp : (κ / D2) ^ 2 * (WA x a * WB y b) ≤ κ ^ 2 * (GA x a * GB y b) := by
    simp only [hWA, hWB]
    set ZA := ∑ a', GA x a'
    set ZB := ∑ b', GB y b'
    have hZApos : 0 < ZA := by linarith
    have hZBpos : 0 < ZB := by linarith
    have hG : 0 ≤ GA x a * GB y b := mul_nonneg (hGA0 x a) (hGB0 y b)
    have e : (κ / D2) ^ 2 * (GA x a / ZA * (GB y b / ZB)) =
        κ ^ 2 * (GA x a * GB y b) / (D2 ^ 2 * (ZA * ZB)) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hbig : 1 ≤ D2 ^ 2 * (ZA * ZB) := by
      have h1 : 1 / 4 ≤ ZA * ZB := by nlinarith
      have h2 : 16 ≤ D2 ^ 2 := by nlinarith
      nlinarith
    have hk : 0 ≤ κ ^ 2 * (GA x a * GB y b) := mul_nonneg (sq_nonneg _) hG
    nlinarith
  exact le_trans hcomp hpq

end R4Aux

open R4Aux in
theorem solution (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hanti : Antitone lam) (hent : 0 < lam ⟨1, by omega⟩)
    (hgap : lam ⟨1, by omega⟩ * ((d : ℝ) ^ 2 - 1) ^ 2 < lam ⟨0, by omega⟩) :
    0 < ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1)) /
        (d : ℝ) ^ 2) ^ 2 ∧
    ∀ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n' → Fin mB → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, IsPOVM (A x)) → (∀ y, IsPOVM (B y)) →
      ((Real.sqrt (lam ⟨0, by omega⟩) - Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1)) /
          (d : ℝ) ^ 2) ^ 2 ≤
        localContent (quantumBehaviour (pureState (schmidtVec lam)) A B) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  have hpos : Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1) <
      Real.sqrt (lam ⟨0, by omega⟩) := by
    have h1 : Real.sqrt (lam ⟨1, by omega⟩) * ((d : ℝ) ^ 2 - 1) =
        Real.sqrt (lam ⟨1, by omega⟩ * ((d : ℝ) ^ 2 - 1) ^ 2) := by
      rw [Real.sqrt_mul (hlam.1 _), Real.sqrt_sq (by linarith)]
    rw [h1]
    exact Real.sqrt_lt_sqrt (mul_nonneg (hlam.1 _) (sq_nonneg _)) hgap
  have htail : ∀ i : Fin d, i ≠ ⟨0, by omega⟩ → lam i ≤ lam ⟨1, by omega⟩ := by
    intro i hi
    apply hanti
    rw [Fin.le_def]
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only
    omega
  refine ⟨?_, ?_⟩
  · apply pow_pos
    apply div_pos _ (by positivity)
    linarith
  · intro n n' mA mB A B hA hB
    exact main_lc hd lam hlam ⟨0, by omega⟩ (lam ⟨1, by omega⟩) htail (by linarith) A B hA hB
