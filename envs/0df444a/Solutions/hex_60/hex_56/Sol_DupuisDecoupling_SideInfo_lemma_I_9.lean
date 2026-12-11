-- Prove2me | solution 1 for DupuisDecoupling.SideInfo.lemma_I_9
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:06:52.593675+00:00
-- url     : https://prove2.me/submissions/1ec6d8e2-d920-4ce9-b9ed-6e085cfec529

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic

set_option autoImplicit false

open scoped BigOperators
open Real Finset

private lemma eta_mono : MonotoneOn negMulLog (Set.Icc 0 (1 / exp 1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_negMulLog.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact ((hasDerivAt_negMulLog hx.1.ne').differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hlog := Real.log_le_log hx.1 hx.2.le
    rw [one_div, Real.log_inv, Real.log_exp] at hlog
    rw [deriv_negMulLog hx.1.ne']
    linarith

private lemma eta_add_id_mono : MonotoneOn (fun x : ℝ ↦ negMulLog x + x) (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_negMulLog.add continuous_id).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (((hasDerivAt_negMulLog hx.1.ne').add (hasDerivAt_id x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [((hasDerivAt_negMulLog hx.1.ne').add (hasDerivAt_id x)).deriv]
    have := Real.log_nonpos hx.1.le hx.2.le
    linarith

private lemma eta_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hd : y - x ≤ 1 / exp 1) : |negMulLog y - negMulLog x| ≤ negMulLog (y - x) := by
  by_cases heq : x = y
  · simp [heq]
  have hlt := lt_of_le_of_ne hxy heq
  have hdiff := sub_pos.mpr hlt
  have hypos := hx.trans_lt hlt
  have hdlog := Real.log_le_log hdiff (by linarith : y - x ≤ y)
  have hlogd : Real.log (y - x) ≤ -1 := by
    have hh := Real.log_le_log hdiff hd
    rwa [one_div, Real.log_inv, Real.log_exp] at hh
  have hlow := eta_add_id_mono ⟨hx, hxy.trans hy⟩ ⟨hypos.le, hy⟩ hxy
  have hdiff_le : y - x ≤ negMulLog (y - x) := by
    rw [negMulLog_def]
    nlinarith [mul_nonneg hdiff.le (show 0 ≤ -1 - Real.log (y - x) by linarith)]
  apply abs_le.mpr
  refine ⟨by linarith, ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxlog := Real.log_le_log (lt_of_le_of_ne hx (Ne.symm hx0)) hxy
  have h1 := mul_le_mul_of_nonneg_left hxlog hx
  have h2 := mul_le_mul_of_nonneg_left hdlog hdiff.le
  simp only [negMulLog_def] at *
  linarith only [h1, h2, show y * log y = x * log y + (y - x) * log y by ring]

private lemma eta_sum_le {ι : Type} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    ∑ i, negMulLog (d i) ≤ (∑ i, d i) * log (Fintype.card ι) + negMulLog (∑ i, d i) := by
  let n : ℝ := Fintype.card ι
  let t : ℝ := ∑ i, d i
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _i : ι, n⁻¹ = 1 := by simp [n, ne_of_gt hn]
  have hj := concaveOn_negMulLog.le_map_sum (t := (univ : Finset ι))
    (w := fun _ ↦ n⁻¹) (p := d) (fun _ _ ↦ inv_nonneg.mpr hn.le) hw (fun i _ ↦ hd i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  change n⁻¹ * (∑ i, negMulLog (d i)) ≤ negMulLog (n⁻¹ * t) at hj
  have hmul := mul_le_mul_of_nonneg_left hj hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, inv_mul_eq_div] at hmul
  change ∑ i, negMulLog (d i) ≤ t * log n + negMulLog t
  refine hmul.trans_eq ?_
  by_cases ht : t = 0
  · simp [ht]
  simp only [negMulLog_def, Real.log_div ht hn.ne']
  field_simp
  ring

private lemma classical_bound {ι : Type} [Fintype ι] [Nonempty ι] (p q : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    {T : ℝ} (hT : ∑ i, |p i - q i| ≤ T) (hclose : T ≤ 1 / exp 1) :
    |(∑ i, negMulLog (p i)) - ∑ i, negMulLog (q i)| ≤
      T * log (Fintype.card ι) + negMulLog T := by
  let d (i : ι) := |p i - q i|
  have hd : ∀ i, 0 ≤ d i := fun _ ↦ abs_nonneg _
  have hsum : 0 ≤ ∑ i, d i := sum_nonneg fun i _ ↦ hd i
  have hdi (i : ι) : d i ≤ 1 / exp 1 :=
    (single_le_sum (fun j _ ↦ hd j) (mem_univ i)).trans (hT.trans hclose)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ ↦ ?_).trans
    ((eta_sum_le d hd).trans ?_))
  · rcases le_total (q i) (p i) with h | h
    · have he : d i = p i - q i := abs_of_nonneg (sub_nonneg.mpr h)
      exact he ▸ eta_step (hq i).1 h (hp i).2 (he ▸ hdi i)
    · have he : d i = q i - p i := by simp [d, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      rw [abs_sub_comm, he]
      exact eta_step (hp i).1 h (hq i).2 (he ▸ hdi i)
  · exact add_le_add (mul_le_mul_of_nonneg_right hT (log_natCast_nonneg _))
      (eta_mono ⟨hsum, hT.trans hclose⟩ ⟨hsum.trans hT, hclose⟩ hT)
open Matrix Unitary
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma trace_unitary (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private lemma psd_unitary (U : unitary (Matrix ι ι ℂ)) {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : (conjStarAlgAut ℂ _ U X).PosSemidef := by
  rw [conjStarAlgAut_apply]
  exact hX.mul_mul_conjTranspose_same _

omit [DecidableEq ι] in
private lemma sum_diag_re (X : Matrix ι ι ℂ) : (∑ i, (X i i).re) = X.trace.re := by
  exact (map_sum Complex.reAddGroupHom _ _).symm

omit [DecidableEq ι] in
private lemma diagonal_mem_unit {X : Matrix ι ι ℂ} (hX : WildeQIT.IsDensityOperator X)
    (i : ι) : (X i i).re ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg (j : ι) : 0 ≤ (X j j).re :=
    (RCLike.nonneg_iff.mp (hX.1.diag_nonneg (i := j))).1
  have hsum : (∑ j, (X j j).re) = 1 := by rw [sum_diag_re, hX.2]; rfl
  exact ⟨hnonneg i, hsum ▸ single_le_sum (fun j _ ↦ hnonneg j) (mem_univ i)⟩

private lemma diag_conj (U : unitary (Matrix ι ι ℂ)) (v : ι → ℝ) (i : ι) :
    (conjStarAlgAut ℂ _ U (diagonal fun j ↦ (v j : ℂ)) i i).re =
      ∑ j, Complex.normSq ((U : Matrix ι ι ℂ) i j) * v j := by
  rw [conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  change (((U : Matrix ι ι ℂ) i j * (v j : ℂ)) * star ((U : Matrix ι ι ℂ) i j)).re = _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.mul_re]
  simp

private lemma diag_weights (U : unitary (Matrix ι ι ℂ)) (i : ι) :
    ∑ j, Complex.normSq ((U : Matrix ι ι ℂ) i j) = 1 := by
  have h := diag_conj U (fun _ ↦ 1) i
  simpa using h.symm

private lemma entropy_diagonal_upper (U : unitary (Matrix ι ι ℂ)) {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) :
    (cfc negMulLog X).trace.re ≤ ∑ i, negMulLog (conjStarAlgAut ℂ _ U X i i).re := by
  let W := U * hX.1.eigenvectorUnitary
  let v := hX.1.eigenvalues
  rw [← trace_unitary U, ← sum_diag_re]
  apply sum_le_sum
  intro i _
  have h₁ : (conjStarAlgAut ℂ _ U (cfc negMulLog X) i i).re =
      ∑ j, Complex.normSq ((W : Matrix ι ι ℂ) i j) * negMulLog (v j) := by
    rw [hX.1.cfc_eq, IsHermitian.cfc, ← conjStarAlgAut_mul_apply]
    exact diag_conj W (negMulLog ∘ v) i
  have h₂ : (conjStarAlgAut ℂ _ U X i i).re =
      ∑ j, Complex.normSq ((W : Matrix ι ι ℂ) i j) * v j := by
    conv_lhs => rw [hX.1.spectral_theorem, ← conjStarAlgAut_mul_apply]
    exact diag_conj W v i
  rw [h₁, h₂]
  simpa only [smul_eq_mul] using concaveOn_negMulLog.le_map_sum
    (t := univ) (w := fun j ↦ Complex.normSq ((W : Matrix ι ι ℂ) i j)) (p := v)
    (fun j _ ↦ Complex.normSq_nonneg _) (diag_weights W i) (fun j _ ↦ hX.eigenvalues_nonneg j)

private lemma entropy_trace_eq_sum {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (cfc negMulLog X).trace.re = ∑ i, negMulLog (hX.eigenvalues i) := by
  rw [hX.cfc_eq, IsHermitian.cfc, trace_unitary, ← sum_diag_re]
  simp

private lemma diag_traceNorm_le (U : unitary (Matrix ι ι ℂ)) {D : Matrix ι ι ℂ}
    (hD : D.IsHermitian) :
    (∑ i, |(conjStarAlgAut ℂ _ U D i i).re|) ≤ WildeQIT.traceNorm D := by
  let V := conjStarAlgAut ℂ _ U
  have hminus : (CFC.abs D - D).PosSemidef := by
    rw [CFC.abs_sub_self D (ha := hD), two_smul]
    exact (CFC.negPart_nonneg D).posSemidef.add (CFC.negPart_nonneg D).posSemidef
  have hplus : (CFC.abs D + D).PosSemidef := by
    rw [CFC.abs_add_self D (ha := hD), two_smul]
    exact (CFC.posPart_nonneg D).posSemidef.add (CFC.posPart_nonneg D).posSemidef
  change (∑ i, |(V D i i).re|) ≤ (CFC.abs D).trace.re
  rw [← trace_unitary U, ← sum_diag_re]
  apply sum_le_sum
  intro i _
  have hm := (RCLike.nonneg_iff.mp ((psd_unitary U hminus).diag_nonneg (i := i))).1
  have hp := (RCLike.nonneg_iff.mp ((psd_unitary U hplus).diag_nonneg (i := i))).1
  change 0 ≤ (V (CFC.abs D - D) i i).re at hm
  change 0 ≤ (V (CFC.abs D + D) i i).re at hp
  simp only [map_sub, map_add, Matrix.sub_apply, Matrix.add_apply, Complex.sub_re,
    Complex.add_re] at hm hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma entropy_difference_le [Nonempty ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (hclose : WildeQIT.traceNorm (ρ - σ) ≤ 1 / exp 1) :
    (cfc negMulLog σ).trace.re - (cfc negMulLog ρ).trace.re ≤
      WildeQIT.traceNorm (ρ - σ) * log (Fintype.card ι) +
        negMulLog (WildeQIT.traceNorm (ρ - σ)) := by
  let U := star hρ.1.1.eigenvectorUnitary
  let V := conjStarAlgAut ℂ _ U
  let p (i : ι) := (V ρ i i).re
  let q (i : ι) := (V σ i i).re
  have hp : ∀ i, p i ∈ Set.Icc 0 1 :=
    diagonal_mem_unit ⟨psd_unitary U hρ.1, (trace_unitary U ρ).trans hρ.2⟩
  have hq : ∀ i, q i ∈ Set.Icc 0 1 :=
    diagonal_mem_unit ⟨psd_unitary U hσ.1, (trace_unitary U σ).trans hσ.2⟩
  have hd : (∑ i, |p i - q i|) ≤ WildeQIT.traceNorm (ρ - σ) := by
    have hbound := diag_traceNorm_le U (hρ.1.1.sub hσ.1.1)
    simpa only [p, q, V, map_sub, Matrix.sub_apply, Complex.sub_re] using hbound
  have hσ' : (cfc negMulLog σ).trace.re ≤ ∑ i, negMulLog (q i) :=
    entropy_diagonal_upper U hσ.1
  have hρ' : (cfc negMulLog ρ).trace.re = ∑ i, negMulLog (p i) := by
    rw [entropy_trace_eq_sum hρ.1.1]
    simp [p, V, U, hρ.1.1.conjStarAlgAut_star_eigenvectorUnitary]
  have h := classical_bound p q hp hq hd hclose
  rw [abs_sub_comm] at h
  exact (sub_le_sub hσ' hρ'.ge).trans ((le_abs_self _).trans h)

private lemma traceNorm_neg (D : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-D) = WildeQIT.traceNorm D := by
  change (CFC.abs (-D)).trace.re = (CFC.abs D).trace.re
  rw [CFC.abs_neg]

open DupuisDecoupling.SideInfo

theorem solution {A : Type} [Fintype A] [DecidableEq A] (ρ σ : Matrix A A ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (hclose : WildeQIT.traceNorm (ρ - σ) ≤ 1 / Real.exp 1) :
    |vnEntropy ρ - vnEntropy σ| ≤
      WildeQIT.traceNorm (ρ - σ) * Real.logb 2 (Fintype.card A) +
        -(WildeQIT.traceNorm (ρ - σ) * Real.logb 2 (WildeQIT.traceNorm (ρ - σ))) := by
  cases isEmpty_or_nonempty A with
  | inl hA =>
    have h := hρ.2
    simp [Matrix.trace] at h
  | inr hA =>
    let _ := hA
    have hsym : WildeQIT.traceNorm (σ - ρ) = WildeQIT.traceNorm (ρ - σ) := by
      rw [← neg_sub ρ σ, traceNorm_neg]
    have h₁ := entropy_difference_le hρ hσ hclose
    have h₂ := entropy_difference_le hσ hρ (hsym.symm ▸ hclose)
    rw [hsym] at h₂
    have hlog : 0 < log 2 := Real.log_pos (by norm_num)
    simp only [vnEntropy, ← sub_div, abs_div, abs_of_pos hlog, Real.logb, ← mul_div_assoc,
      ← neg_div, ← add_div, negMulLog_eq_neg] at *
    apply (div_le_div_iff_of_pos_right hlog).mpr
    exact abs_le.mpr ⟨by linarith only [h₁], h₂⟩
