-- Prove2me | solution 1 for IntersubjGPT.example_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:21:52.941621+00:00
-- url     : https://prove2.me/submissions/7d3b67e5-3f09-4490-93de-bd0343a56df5

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma e1_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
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
private lemma e1_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply e1_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith

end General

section Qubit

private lemma e1_ket0_0 : ket0 0 = 1 := by simp [ket0]
private lemma e1_ket0_1 : ket0 1 = 0 := by simp [ket0]
private lemma e1_ket1_0 : ket1 0 = 0 := by simp [ket1]
private lemma e1_ket1_1 : ket1 1 = 1 := by simp [ket1]
private lemma e1_pp_0 : ketPhiPlus 0 = 1 / 2 := by simp [ketPhiPlus, ket0, ket1]
private lemma e1_pp_1 : ketPhiPlus 1 = (Real.sqrt 3 : ℂ) / 2 := by simp [ketPhiPlus, ket0, ket1]
private lemma e1_pm_0 : ketPhiMinus 0 = 1 / 2 := by simp [ketPhiMinus, ket0, ket1]
private lemma e1_pm_1 : ketPhiMinus 1 = -((Real.sqrt 3 : ℂ) / 2) := by
  simp [ketPhiMinus, ket0, ket1]

private lemma e1_r3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma e1_r3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
  intro h; have := e1_r3; rw [h, zero_mul] at this; norm_num at this

private lemma e1_inner (v z : Qubit) :
    ⟪v, z⟫_ℂ = (starRingEnd ℂ) (v 0) * z 0 + (starRingEnd ℂ) (v 1) * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma e1_vec_eq_zero (e : Qubit) (h0 : e 0 = 0) (h1 : e 1 = 0) : e = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma e1_nonneg (v : Qubit) : 0 ≤ ((2 / 3 : ℝ) : ℂ) • ketBra v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self v).smul_of_nonneg
    (Complex.zero_le_real.mpr (by norm_num))

end Qubit

theorem solution :
    let A : Fin 3 → Qubit →L[ℂ] Qubit :=
      ![((2 / 3 : ℝ) : ℂ) • ketBra ket0, ((2 / 3 : ℝ) : ℂ) • ketBra ketPhiPlus,
        ((2 / 3 : ℝ) : ℂ) • ketBra ketPhiMinus]
    IsPOVM A ∧ A ∈ Set.extremePoints ℝ (Meas (qEffects Qubit) 1 (Fin 3)) ∧ ¬ IsPVM A := by
  intro A
  let vec : Fin 3 → Qubit := ![ket0, ketPhiPlus, ketPhiMinus]
  have hAv : ∀ x, A x = ((2 / 3 : ℝ) : ℂ) • ketBra (vec x) := by
    intro x; fin_cases x <;> rfl
  have hpos : ∀ x, 0 ≤ A x := fun x => by rw [hAv]; exact e1_nonneg _
  have hsum : ∑ x, A x = 1 := by
    rw [Fin.sum_univ_three]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    fin_cases i
    · simp [A, ketBra, InnerProductSpace.rankOne_apply, e1_inner, e1_ket0_0, e1_ket0_1,
        e1_pp_0, e1_pp_1, e1_pm_0, e1_pm_1, map_ofNat]
      ring
    · simp [A, ketBra, InnerProductSpace.rankOne_apply, e1_inner, e1_ket0_0, e1_ket0_1,
        e1_pp_0, e1_pp_1, e1_pm_0, e1_pm_1, map_ofNat]
      linear_combination (z.ofLp 1 / 3) * e1_r3
  have hPOVM : IsPOVM A := by
    refine ⟨fun x => ⟨hpos x, ?_⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := A) (fun i _ => hpos i) (Finset.mem_univ x)
  -- vectors in the kernels of the three elements
  let w : Fin 3 → Qubit := ![ket1, ((Real.sqrt 3 / 2 : ℝ) : ℂ) • ket0 - ((1 / 2 : ℝ) : ℂ) • ket1,
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) • ket0 + ((1 / 2 : ℝ) : ℂ) • ket1]
  have hw0 : ∀ y, (w y) 0 = ![0, (Real.sqrt 3 : ℂ) / 2, (Real.sqrt 3 : ℂ) / 2] y := by
    intro y; fin_cases y <;> simp [w, e1_ket0_0, e1_ket1_0]
  have hw1 : ∀ y, (w y) 1 = ![1, -(1 / 2 : ℂ), (1 / 2 : ℂ)] y := by
    intro y; fin_cases y <;> simp [w, e1_ket0_1, e1_ket1_1]
  have hAw : ∀ x, A x (w x) = 0 := by
    intro x
    fin_cases x
    · simp [A, w, ketBra, InnerProductSpace.rankOne_apply, e1_inner, e1_ket0_0, e1_ket0_1,
        e1_ket1_0, e1_ket1_1]
    · have : ⟪ketPhiPlus, w 1⟫_ℂ = 0 := by
        rw [e1_inner, hw0, hw1]
        simp [e1_pp_0, e1_pp_1, map_ofNat]
        ring
      rw [hAv, ContinuousLinearMap.smul_apply]
      show ((2 / 3 : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ ketPhiPlus ketPhiPlus) (w 1) = 0
      rw [InnerProductSpace.rankOne_apply, this, zero_smul, smul_zero]
    · have : ⟪ketPhiMinus, w 2⟫_ℂ = 0 := by
        rw [e1_inner, hw0, hw1]
        simp [e1_pm_0, e1_pm_1, map_ofNat]
        ring
      rw [hAv, ContinuousLinearMap.smul_apply]
      show ((2 / 3 : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ ketPhiMinus ketPhiMinus) (w 2) = 0
      rw [InnerProductSpace.rankOne_apply, this, zero_smul, smul_zero]
  -- two distinct kernel vectors only have `0` as a common orthogonal vector
  have i0 : ∀ e : Qubit, ⟪w 0, e⟫_ℂ = e 1 := by
    intro e; rw [e1_inner, hw0, hw1]; try simp
  have i1 : ∀ e : Qubit, ⟪w 1, e⟫_ℂ = (Real.sqrt 3 : ℂ) / 2 * e 0 - 1 / 2 * e 1 := by
    intro e; rw [e1_inner, hw0, hw1]; simp [map_ofNat]; try ring
  have i2 : ∀ e : Qubit, ⟪w 2, e⟫_ℂ = (Real.sqrt 3 : ℂ) / 2 * e 0 + 1 / 2 * e 1 := by
    intro e; rw [e1_inner, hw0, hw1]; simp [map_ofNat]; try ring
  have hr2 : (Real.sqrt 3 : ℂ) / 2 ≠ 0 := div_ne_zero e1_r3_ne two_ne_zero
  -- two distinct kernel vectors only have `0` as a common orthogonal vector
  have hind : ∀ x y, x ≠ y → ∀ e : Qubit, ⟪w x, e⟫_ℂ = 0 → ⟪w y, e⟫_ℂ = 0 → e = 0 := by
    intro x y hxy e hx hy
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    all_goals obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
    all_goals try exact absurd rfl hxy
    · rw [i0] at hx; rw [i1] at hy
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hy + 1 / 2 * hx
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) hx
    · rw [i0] at hx; rw [i2] at hy
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hy - 1 / 2 * hx
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) hx
    · rw [i1] at hx; rw [i0] at hy
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hx + 1 / 2 * hy
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) hy
    · rw [i1] at hx; rw [i2] at hy
      have h1 : e 1 = 0 := by linear_combination hy - hx
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hx + 1 / 2 * h1
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) h1
    · rw [i2] at hx; rw [i0] at hy
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hx - 1 / 2 * hy
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) hy
    · rw [i2] at hx; rw [i1] at hy
      have h1 : e 1 = 0 := by linear_combination hx - hy
      have h0 : (Real.sqrt 3 : ℂ) / 2 * e 0 = 0 := by linear_combination hx - 1 / 2 * h1
      exact e1_vec_eq_zero e ((mul_eq_zero.mp h0).resolve_left hr2) h1
  refine ⟨hPOVM, ⟨hPOVM, ?_⟩, ?_⟩
  · intro B hB C hC hseg
    obtain ⟨s, t, hs, ht, _, hBC⟩ := hseg
    have hB0 : ∀ x, 0 ≤ B x := fun x => (hB.1 x).1
    have hBw : ∀ x, B x (w x) = 0 := by
      intro x
      have hy : s • B x + t • C x = A x := congrFun hBC x
      have hsB0 : 0 ≤ s • B x := smul_nonneg hs.le (hB0 x)
      have htC0 : 0 ≤ t • C x := smul_nonneg ht.le (hC.1 x).1
      have hsBle : s • B x ≤ A x := by rw [← hy]; exact le_add_of_nonneg_right htC0
      have hker := e1_ker_le hsB0 hsBle
      have hm : w x ∈ LinearMap.ker ((A x : Qubit →L[ℂ] Qubit) : Qubit →ₗ[ℂ] Qubit) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hAw x
      have := hker hm
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply,
        smul_eq_zero] at this
      rcases this with h | h
      · exact absurd h hs.ne'
      · exact h
    have hBo : ∀ x z, ⟪w x, B x z⟫_ℂ = 0 := by
      intro x z
      have := (IsSelfAdjoint.of_nonneg (hB0 x)).isSymmetric (w x) z
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hBw x, inner_zero_left]
    have hAo : ∀ x z, ⟪w x, A x z⟫_ℂ = 0 := by
      intro x z
      have := (IsSelfAdjoint.of_nonneg (hpos x)).isSymmetric (w x) z
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hAw x, inner_zero_left]
    let E : Fin 3 → Qubit →L[ℂ] Qubit := fun x => B x - A x
    have hEw : ∀ x, E x (w x) = 0 := by intro x; simp [E, hBw x, hAw x]
    have hEo : ∀ x z, ⟪w x, E x z⟫_ℂ = 0 := by
      intro x z; simp [E, inner_sub_right, hBo x z, hAo x z]
    have hEs : ∀ z, E 0 z + E 1 z + E 2 z = 0 := by
      intro z
      have h1 : ∑ x, B x z = z := by rw [← ContinuousLinearMap.sum_apply, hB.2]; rfl
      have h2 : ∑ x, A x z = z := by rw [← ContinuousLinearMap.sum_apply, hsum]; rfl
      rw [Fin.sum_univ_three] at h1 h2
      simp only [E, ContinuousLinearMap.sub_apply]
      rw [show B 0 z - A 0 z + (B 1 z - A 1 z) + (B 2 z - A 2 z) =
        (B 0 z + B 1 z + B 2 z) - (A 0 z + A 1 z + A 2 z) by abel, h1, h2, sub_self]
    -- `E` vanishes on the kernel vectors
    have hEW : ∀ x y, E x (w y) = 0 := by
      have b0 : E 1 (w 0) = 0 := by
        have hs0 := hEs (w 0)
        rw [hEw 0, zero_add] at hs0
        refine hind 1 2 (by decide) _ (hEo 1 _) ?_
        rw [eq_neg_of_add_eq_zero_left hs0, inner_neg_right, hEo 2, neg_zero]
      have b0' : E 2 (w 0) = 0 := by
        have hs0 := hEs (w 0)
        rw [hEw 0, b0, zero_add, zero_add] at hs0
        exact hs0
      have b1 : E 0 (w 1) = 0 := by
        have hs1 := hEs (w 1)
        rw [hEw 1, add_zero] at hs1
        refine hind 0 2 (by decide) _ (hEo 0 _) ?_
        rw [eq_neg_of_add_eq_zero_left hs1, inner_neg_right, hEo 2, neg_zero]
      have b1' : E 2 (w 1) = 0 := by
        have hs1 := hEs (w 1)
        rw [hEw 1, b1, zero_add, zero_add] at hs1
        exact hs1
      have b2 : E 0 (w 2) = 0 := by
        have hs2 := hEs (w 2)
        rw [hEw 2, add_zero] at hs2
        refine hind 0 1 (by decide) _ (hEo 0 _) ?_
        rw [eq_neg_of_add_eq_zero_left hs2, inner_neg_right, hEo 1, neg_zero]
      have b2' : E 1 (w 2) = 0 := by
        have hs2 := hEs (w 2)
        rw [hEw 2, b2, zero_add, add_zero] at hs2
        exact hs2
      intro x y
      fin_cases x <;> fin_cases y
      · exact hEw 0
      · exact b1
      · exact b2
      · exact b0
      · exact hEw 1
      · exact b2'
      · exact b0'
      · exact b1'
      · exact hEw 2
    -- hence `E = 0`
    have hk1 : ket1 = w 0 := rfl
    have hk0 : ket0 = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (w 1 + w 2) := by
      apply e1_vec_eq_zero (ket0 - ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (w 1 + w 2)) ?_ ?_ |> sub_eq_zero.mp
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hw0]
        simp [e1_ket0_0]
        try field_simp
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hw1]
        simp [e1_ket0_1]
    have hE : ∀ x, E x = 0 := by
      intro x
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : z = z 0 • ket0 + z 1 • ket1 := by
        ext i; fin_cases i <;> simp [e1_ket0_0, e1_ket0_1, e1_ket1_0, e1_ket1_1]
      rw [hz, map_add, map_smul, map_smul, hk0, hk1, map_smul, map_add, hEW, hEW, hEW]
      simp
    funext x
    have := hE x
    simp only [E, sub_eq_zero] at this
    exact this
  · intro hPVM
    have hidem : A 0 * A 0 = A 0 := (hPVM.2 0).isIdempotentElem
    have h := congrArg (fun T : Qubit →L[ℂ] Qubit => (T ket0) 0) hidem
    have hn : ‖ket0‖ = 1 := by simp [ket0]
    simp [A, ketBra, InnerProductSpace.rankOne_apply, hn] at h
    rw [e1_ket0_0] at h
    norm_num at h
