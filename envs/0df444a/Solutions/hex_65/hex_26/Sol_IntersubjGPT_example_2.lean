-- Prove2me | solution 1 for IntersubjGPT.example_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:03.659512+00:00
-- url     : https://prove2.me/submissions/77b7972a-c732-4f30-8dcc-8804a793afde

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma e2_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma e2_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply e2_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith

/-- In finite dimension, `0 ≤ b ≤ a` implies `range b ⊆ range a`. -/
private lemma e2_range_le [FiniteDimensional ℂ H] {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.range (b : H →ₗ[ℂ] H) ≤ LinearMap.range (a : H →ₗ[ℂ] H) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsa := ((ContinuousLinearMap.nonneg_iff_isPositive a).mp ha).isSymmetric
  have hsb := ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).isSymmetric
  exact (ContinuousLinearMap.ker_le_ker_iff_range_le_range hsb hsa).mp (e2_ker_le hb hba)

/-- A POVM whose distinct elements have trivially intersecting ranges is intersubjective
(finite dimension). -/
private lemma e2_isIS [FiniteDimensional ℂ H] {X : Type*} [Fintype X] (A : X → H →L[ℂ] H)
    (hA : IsPOVM A)
    (hr : ∀ x x', x ≠ x' →
      LinearMap.range (A x : H →ₗ[ℂ] H) ⊓ LinearMap.range (A x' : H →ₗ[ℂ] H) = ⊥) :
    IsIntersubjective (qEffects H) 1 A := by
  classical
  intro B hB
  obtain ⟨⟨hBeff, _⟩, hB1, hB2⟩ := hB
  have hoff : ∀ x x', x ≠ x' → B (x, x') = 0 := by
    intro x x' hxx'
    have hb0 : 0 ≤ B (x, x') := (hBeff (x, x')).1
    have hle1 : B (x, x') ≤ A x := by
      rw [← hB1 x]
      exact Finset.single_le_sum (f := fun y => B (x, y)) (fun i _ => (hBeff (x, i)).1)
        (Finset.mem_univ x')
    have hle2 : B (x, x') ≤ A x' := by
      rw [← hB2 x']
      exact Finset.single_le_sum (f := fun y => B (y, x')) (fun i _ => (hBeff (i, x')).1)
        (Finset.mem_univ x)
    have hbot : LinearMap.range (B (x, x') : H →ₗ[ℂ] H) = ⊥ := by
      rw [eq_bot_iff, ← hr x x' hxx']
      exact le_inf (e2_range_le hb0 hle1) (e2_range_le hb0 hle2)
    ext v
    have hv : (B (x, x') : H →ₗ[ℂ] H) v ∈ LinearMap.range (B (x, x') : H →ₗ[ℂ] H) :=
      LinearMap.mem_range_self _ v
    rw [hbot, Submodule.mem_bot] at hv
    simpa using hv
  have hdiag : ∑ x, B (x, x) = ∑ x, A x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hB1 x, Finset.sum_eq_single x (fun y _ hy => hoff x y (Ne.symm hy))
      (fun h => absurd (Finset.mem_univ x) h)]
  rw [hdiag, hA.2, one_smul]

end General

section Qubit

private lemma e2_ket0_0 : ket0 0 = 1 := by simp [ket0]
private lemma e2_ket0_1 : ket0 1 = 0 := by simp [ket0]
private lemma e2_ket1_0 : ket1 0 = 0 := by simp [ket1]
private lemma e2_ket1_1 : ket1 1 = 1 := by simp [ket1]
private lemma e2_ketPlus_0 : ketPlus 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketPlus, ket0, ket1]
private lemma e2_ketPlus_1 : ketPlus 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketPlus, ket0, ket1]
private lemma e2_ketMinus_0 : ketMinus 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketMinus, ket0, ket1]
private lemma e2_ketMinus_1 : ketMinus 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketMinus, ket0, ket1]

private lemma e2_s_mul_s :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [this]; push_cast; ring

private lemma e2_t_mul_t : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← mul_inv, h]; norm_num

private lemma e2_s_ne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := e2_s_mul_s
  rw [h, zero_mul] at this
  norm_num at this

private lemma e2_inner (v z : Qubit) :
    ⟪v, z⟫_ℂ = (starRingEnd ℂ) (v 0) * z 0 + (starRingEnd ℂ) (v 1) * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Two non-proportional qubit vectors span lines meeting only in `0`. -/
private lemma e2_span_inf_eq_bot (v u : Qubit) (hdet : v 0 * u 1 - v 1 * u 0 ≠ 0) :
    (ℂ ∙ v) ⊓ (ℂ ∙ u) = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hw1, hw2⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw2
  have h0 := congrArg (fun w : Qubit => w 0) hb
  have h1 := congrArg (fun w : Qubit => w 1) hb
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  have : a * (v 0 * u 1 - v 1 * u 0) = 0 := by linear_combination (-(u 1)) * h0 + u 0 * h1
  rcases mul_eq_zero.mp this with ha | ha
  · rw [Submodule.mem_bot, ha, zero_smul]
  · exact absurd ha hdet

private lemma e2_range_ketBra_le (k : ℂ) (v : Qubit) :
    LinearMap.range ((k • ketBra v : Qubit →L[ℂ] Qubit) : Qubit →ₗ[ℂ] Qubit) ≤ ℂ ∙ v := by
  rintro w ⟨z, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨k * ⟪v, z⟫_ℂ, ?_⟩
  simp [ketBra, InnerProductSpace.rankOne_apply, smul_smul]

private lemma e2_nonneg (v : Qubit) : 0 ≤ ((1 / 2 : ℝ) : ℂ) • ketBra v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self v).smul_of_nonneg
    (Complex.zero_le_real.mpr (by norm_num))

end Qubit

private lemma e2_nonneg1 (v : Qubit) : 0 ≤ ketBra v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact InnerProductSpace.isPositive_rankOne_self v

theorem solution :
    let B : Fin 4 → Qubit →L[ℂ] Qubit := ![ketBra ket0, ketBra ket1, 0, 0]
    let C : Fin 4 → Qubit →L[ℂ] Qubit := ![0, 0, ketBra ketPlus, ketBra ketMinus]
    let A := mixture (1 / 2) B C
    IsPOVM A ∧ IsIntersubjective (qEffects Qubit) 1 A ∧
      A ∉ Set.extremePoints ℝ (Meas (qEffects Qubit) 1 (Fin 4)) := by
  intro B C A
  let vec : Fin 4 → Qubit := ![ket0, ket1, ketPlus, ketMinus]
  have hAv : ∀ x, A x = ((1 / 2 : ℝ) : ℂ) • ketBra (vec x) := by
    intro x
    fin_cases x <;>
      simp [A, B, C, vec, mixture, ← Complex.coe_smul] <;> norm_num
  have hpos : ∀ x, 0 ≤ A x := fun x => by rw [hAv]; exact e2_nonneg _
  have hsum : ∑ x, A x = 1 := by
    rw [Fin.sum_univ_four, hAv, hAv, hAv, hAv]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    fin_cases i
    · simp [vec, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ket0_0, e2_ket0_1,
        e2_ket1_0, e2_ket1_1, e2_ketPlus_0, e2_ketPlus_1, e2_ketMinus_0, e2_ketMinus_1]
      linear_combination (z.ofLp 0) * e2_t_mul_t
    · simp [vec, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ket0_0, e2_ket0_1,
        e2_ket1_0, e2_ket1_1, e2_ketPlus_0, e2_ketPlus_1, e2_ketMinus_0, e2_ketMinus_1]
      linear_combination (z.ofLp 1) * e2_t_mul_t
  have hPOVM : IsPOVM A := by
    refine ⟨fun x => ⟨hpos x, ?_⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := A) (fun i _ => hpos i) (Finset.mem_univ x)
  have hdet : ∀ x x', x ≠ x' → vec x 0 * vec x' 1 - vec x 1 * vec x' 0 ≠ 0 := by
    have hs := e2_s_ne
    intro x x' hxx'
    fin_cases x <;> fin_cases x' <;>
      simp [vec, e2_ket0_0, e2_ket0_1, e2_ket1_0, e2_ket1_1, e2_ketPlus_0, e2_ketPlus_1,
        e2_ketMinus_0, e2_ketMinus_1] at hxx' ⊢
    all_goals first
      | exact hs
      | (intro h; rw [e2_t_mul_t] at h; norm_num at h)
  have hr : ∀ x x', x ≠ x' →
      LinearMap.range (A x : Qubit →ₗ[ℂ] Qubit) ⊓ LinearMap.range (A x' : Qubit →ₗ[ℂ] Qubit) = ⊥ := by
    intro x x' hxx'
    rw [eq_bot_iff, ← e2_span_inf_eq_bot (vec x) (vec x') (hdet x x' hxx'), hAv, hAv]
    exact inf_le_inf (e2_range_ketBra_le _ _) (e2_range_ketBra_le _ _)
  refine ⟨hPOVM, e2_isIS A hPOVM hr, ?_⟩
  -- `A = ½ B + ½ C` with `B, C` POVMs and `B ≠ A`
  intro hext
  have hBpos : ∀ x, 0 ≤ B x := by
    intro x; fin_cases x
    · exact e2_nonneg1 _
    · exact e2_nonneg1 _
    · exact le_refl _
    · exact le_refl _
  have hCpos : ∀ x, 0 ≤ C x := by
    intro x; fin_cases x
    · exact le_refl _
    · exact le_refl _
    · exact e2_nonneg1 _
    · exact e2_nonneg1 _
  have hBsum : ∑ x, B x = 1 := by
    rw [Fin.sum_univ_four]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    fin_cases i
    · simp [B, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ket0_0, e2_ket0_1,
        e2_ket1_0, e2_ket1_1]
    · simp [B, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ket0_0, e2_ket0_1,
        e2_ket1_0, e2_ket1_1]
  have hCsum : ∑ x, C x = 1 := by
    rw [Fin.sum_univ_four]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    fin_cases i
    · simp [C, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ketPlus_0, e2_ketPlus_1,
        e2_ketMinus_0, e2_ketMinus_1]
      linear_combination (2 * z.ofLp 0) * e2_t_mul_t
    · simp [C, ketBra, InnerProductSpace.rankOne_apply, e2_inner, e2_ketPlus_0, e2_ketPlus_1,
        e2_ketMinus_0, e2_ketMinus_1]
      linear_combination (2 * z.ofLp 1) * e2_t_mul_t
  have hBmeas : B ∈ Meas (qEffects Qubit) 1 (Fin 4) := by
    refine ⟨fun x => ⟨hBpos x, ?_⟩, hBsum⟩
    rw [← hBsum]
    exact Finset.single_le_sum (f := B) (fun i _ => hBpos i) (Finset.mem_univ x)
  have hCmeas : C ∈ Meas (qEffects Qubit) 1 (Fin 4) := by
    refine ⟨fun x => ⟨hCpos x, ?_⟩, hCsum⟩
    rw [← hCsum]
    exact Finset.single_le_sum (f := C) (fun i _ => hCpos i) (Finset.mem_univ x)
  have hseg : A ∈ openSegment ℝ B C := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext x
    simp only [A, mixture, Pi.add_apply, Pi.smul_apply]
    norm_num
  have hBA : B = A := hext.2 hBmeas hCmeas hseg
  have h := congrArg (fun T : Fin 4 → Qubit →L[ℂ] Qubit => ((T 0) ket0) 0) hBA
  have hn : ‖ket0‖ = 1 := by simp [ket0]
  simp [A, B, C, mixture, ketBra, InnerProductSpace.rankOne_apply, hn] at h
  rw [e2_ket0_0] at h
  norm_num at h
