-- Prove2me | solution 1 for Arxiv2003_13288.qca_dipole_self_energy
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T21:03:20.11595+00:00
-- url     : https://prove2.me/submissions/b5dff7d6-8500-4ae1-8671-9d8243ac5430

import Mathlib
import Definitions.hex_76.hex_67.Def_Arxiv2003_13288_Basic

open MeasureTheory Filter Topology
open Arxiv2003_13288

namespace SolQCA

/-! ### 1. Spherical coordinates change of variables on `E3` -/

private noncomputable def sphFun (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

private noncomputable def sphUnit (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private noncomputable def sphBox (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ε < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi}

private lemma measurableSet_sphBox (ε : ℝ) : MeasurableSet (sphBox ε) := by
  have h0 : Measurable (fun x : Fin 3 → ℝ => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Fin 3 → ℝ => x 1) := measurable_pi_apply 1
  have h2 : Measurable (fun x : Fin 3 → ℝ => x 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h0).inter <|
    (measurableSet_lt measurable_const h1).inter <|
    (measurableSet_lt h1 measurable_const).inter <|
    (measurableSet_lt measurable_const h2).inter
    (measurableSet_lt h2 measurable_const)

private lemma norm_toLp_sphFun (x : Fin 3 → ℝ) (hx0 : 0 ≤ x 0) :
    ‖WithLp.toLp 2 (sphFun x)‖ = x 0 := by
  have hsq : ‖WithLp.toLp 2 (sphFun x)‖ ^ 2 = (x 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, sphFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq (x 1)
    have h2 := Real.sin_sq_add_cos_sq (x 2)
    nlinarith [sq_nonneg (x 0 * Real.sin (x 1)), sq_nonneg (x 0)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (sphFun x))]

private noncomputable def sphJac (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.sin (x 1) * Real.cos (x 2), x 0 * Real.cos (x 1) * Real.cos (x 2),
      -(x 0 * Real.sin (x 1) * Real.sin (x 2))],
    ![Real.sin (x 1) * Real.sin (x 2), x 0 * Real.cos (x 1) * Real.sin (x 2),
      x 0 * Real.sin (x 1) * Real.cos (x 2)],
    ![Real.cos (x 1), -(x 0 * Real.sin (x 1)), 0]]

private lemma hasFDerivAt_sphFun (x : Fin 3 → ℝ) :
    HasFDerivAt sphFun (Matrix.toLin' (sphJac x)).toContinuousLinearMap x := by
  have hp0 : HasFDerivAt (fun v : Fin 3 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 3 → ℝ => v 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun v : Fin 3 → ℝ => v 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have hs1 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.sin (v 1))
      (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hp1
  have hc1 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.cos (v 1))
      (-(Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1
  have hs2 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.sin (v 2))
      (Real.cos (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hp2
  have hc2 : HasFDerivAt (fun v : Fin 3 → ℝ => Real.cos (v 2))
      (-(Real.sin (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hp2
  have hd0 := (hp0.mul hs1).mul hc2
  have hd1 := (hp0.mul hs1).mul hs2
  have hd2 := hp0.mul hc1
  let d0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (x 0 * Real.sin (x 1)) • (-(Real.sin (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) +
      Real.cos (x 2) • (x 0 • (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
        Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  let d1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (x 0 * Real.sin (x 1)) • (Real.cos (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) +
      Real.sin (x 2) • (x 0 • (Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
        Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  let d2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    x 0 • (-(Real.sin (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) +
      Real.cos (x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have heq : (Matrix.toLin' (sphJac x)).toContinuousLinearMap =
      ContinuousLinearMap.pi ![d0, d1, d2] := by
    ext v i
    fin_cases i
    · change (sphJac x).mulVec v 0 = d0 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d0,
        FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · change (sphJac x).mulVec v 1 = d1 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d1,
        FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · change (sphJac x).mulVec v 2 = d2 v
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphJac,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d2,
        FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  rw [heq, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

private lemma det_sphJac (x : Fin 3 → ℝ) :
    (Matrix.toLin' (sphJac x)).toContinuousLinearMap.det = (x 0) ^ 2 * Real.sin (x 1) := by
  change (Matrix.toLin' (sphJac x)).det = _
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp only [sphJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq (x 1)
  have h2 := Real.sin_sq_add_cos_sq (x 2)
  calc
    _ = (x 0) ^ 2 * Real.sin (x 1) *
          (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) *
          (Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) := by ring
    _ = (x 0) ^ 2 * Real.sin (x 1) := by rw [h1, h2, mul_one, mul_one]

private lemma injOn_sphFun (ε : ℝ) (hε : 0 ≤ ε) : Set.InjOn sphFun (sphBox ε) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1_pos, hx1_lt, hx2_pos, hx2_lt⟩
  rcases hy with ⟨hy0, hy1_pos, hy1_lt, hy2_pos, hy2_lt⟩
  have hx0_pos : 0 < x 0 := lt_of_le_of_lt hε hx0
  have hy0_pos : 0 < y 0 := lt_of_le_of_lt hε hy0
  have h0 : x 0 = y 0 := by
    have hnx := norm_toLp_sphFun x hx0_pos.le
    have hny := norm_toLp_sphFun y hy0_pos.le
    rw [hxy] at hnx
    linarith
  have h2val : x 0 * Real.cos (x 1) = y 0 * Real.cos (y 1) := by
    simpa [sphFun] using congr_fun hxy 2
  have hcos1 : Real.cos (x 1) = Real.cos (y 1) := by
    rw [h0] at h2val
    exact mul_left_cancel₀ hy0_pos.ne' h2val
  have h1 : x 1 = y 1 := Real.injOn_cos ⟨hx1_pos.le, hx1_lt.le⟩ ⟨hy1_pos.le, hy1_lt.le⟩ hcos1
  have hs1_pos : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1_pos hx1_lt
  have h0val : x 0 * Real.sin (x 1) * Real.cos (x 2) = y 0 * Real.sin (y 1) * Real.cos (y 2) := by
    simpa [sphFun] using congr_fun hxy 0
  have h1val : x 0 * Real.sin (x 1) * Real.sin (x 2) = y 0 * Real.sin (y 1) * Real.sin (y 2) := by
    simpa [sphFun] using congr_fun hxy 1
  have hmul_ne : x 0 * Real.sin (x 1) ≠ 0 := mul_ne_zero hx0_pos.ne' hs1_pos.ne'
  rw [← h0, ← h1] at h0val h1val
  have hcos2 : Real.cos (x 2) = Real.cos (y 2) := mul_left_cancel₀ hmul_ne h0val
  have hsin2 : Real.sin (x 2) = Real.sin (y 2) := mul_left_cancel₀ hmul_ne h1val
  have hexp : Complex.exp ((x 2 : ℂ) * Complex.I) = Complex.exp ((y 2 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨n, hn⟩
  have hdiff : x 2 = y 2 + (n : ℝ) * (2 * Real.pi) := by
    have hIm := congr_arg Complex.im hn
    simp at hIm
    linarith
  have hn0 : n = 0 := by
    by_contra hne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have h2 : x 2 = y 2 := by rw [hn0] at hdiff; simp at hdiff; exact hdiff
  ext i
  fin_cases i <;> assumption

private lemma sphFun_image_ae_eq (ε : ℝ) (hε : 0 ≤ ε) :
    sphFun '' sphBox ε =ᵐ[volume] {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} := by
  have hsub : sphFun '' sphBox ε ⊆ {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} := by
    rintro v ⟨x, hx, rfl⟩
    change ε < ‖WithLp.toLp 2 (sphFun x)‖
    rw [norm_toLp_sphFun x (le_trans hε hx.1.le)]
    exact hx.1
  have hdiff : {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} \ (sphFun '' sphBox ε) ⊆
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) : Set (Fin 3 → ℝ)) := by
    intro v ⟨hv_norm, hv_not⟩
    change v 1 = 0
    by_contra hv1
    apply hv_not
    set r : ℝ := ‖WithLp.toLp 2 v‖ with hr_def
    have hr_gt : ε < r := hv_norm
    have hr_pos : 0 < r := lt_of_le_of_lt hε hr_gt
    have hr_sq : r ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [hr_def, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hv1_sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
    have hv2_lt : |v 2| < r := by
      have : (v 2) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (v 0)]
      rw [← sq_abs (v 2), ← sq_abs r, abs_of_pos hr_pos] at this
      nlinarith [abs_nonneg (v 2)]
    have hratio_gt : -1 < v 2 / r := by
      rw [lt_div_iff₀ hr_pos]; linarith [(abs_lt.mp hv2_lt).1]
    have hratio_lt : v 2 / r < 1 := by
      rw [div_lt_iff₀ hr_pos]; linarith [(abs_lt.mp hv2_lt).2]
    set θ : ℝ := Real.arccos (v 2 / r)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hratio_lt
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hratio_gt
    have hcosθ : Real.cos θ = v 2 / r := Real.cos_arccos hratio_gt.le hratio_lt.le
    have hsinθ_sq : (r * Real.sin θ) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at this
      have hsin2 : Real.sin θ ^ 2 = 1 - (v 2 / r) ^ 2 := by linarith
      calc (r * Real.sin θ) ^ 2 = r ^ 2 * Real.sin θ ^ 2 := by ring
        _ = r ^ 2 * (1 - (v 2 / r) ^ 2) := by rw [hsin2]
        _ = r ^ 2 - (v 2) ^ 2 := by field_simp [hr_pos.ne']
        _ = (v 0) ^ 2 + (v 1) ^ 2 := by linarith
    have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    set z : ℂ := ⟨v 0, v 1⟩
    have hz_norm : ‖z‖ = r * Real.sin θ := by
      have hz_sq : ‖z‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z]; ring
      nlinarith [norm_nonneg z, mul_pos hr_pos hsinθ_pos]
    have hz_ne : z ≠ 0 := by
      intro hz0
      have : z.im = 0 := by rw [hz0]; rfl
      exact hv1 this
    have hsin_arg : Real.sin z.arg = v 1 / (r * Real.sin θ) := by
      rw [Complex.sin_arg, hz_norm]
    have hcos_arg : Real.cos z.arg = v 0 / (r * Real.sin θ) := by
      rw [Complex.cos_arg hz_ne, hz_norm]
    have harg_mem := Complex.arg_mem_Ioc z
    set φ : ℝ := if 0 < v 1 then z.arg else z.arg + 2 * Real.pi
    have hφ_pos : 0 < φ := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]
        have hsp : 0 < Real.sin z.arg := by
          rw [hsin_arg]; exact div_pos h (mul_pos hr_pos hsinθ_pos)
        by_contra hle
        push Not at hle
        have hsn : 0 ≤ Real.sin (-z.arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [harg_mem.1])
        rw [Real.sin_neg] at hsn
        linarith
      · simp only [φ, h, ↓reduceIte]
        linarith [harg_mem.1, Real.pi_pos]
    have hφ_lt : φ < 2 * Real.pi := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]
        linarith [harg_mem.2, Real.pi_pos]
      · simp only [φ, h, ↓reduceIte]
        have hv1_neg : v 1 < 0 := lt_of_le_of_ne (le_of_not_gt h) hv1
        have hsn : Real.sin z.arg < 0 := by
          rw [hsin_arg]; exact div_neg_of_neg_of_pos hv1_neg (mul_pos hr_pos hsinθ_pos)
        have harg_neg : z.arg < 0 := by
          by_contra hge
          push Not at hge
          have hsp : 0 ≤ Real.sin z.arg := Real.sin_nonneg_of_nonneg_of_le_pi hge harg_mem.2
          linarith
        linarith
    have hcosφ : Real.cos φ = v 0 / (r * Real.sin θ) := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]; exact hcos_arg
      · simp only [φ, h, ↓reduceIte, Real.cos_add_two_pi]; exact hcos_arg
    have hsinφ : Real.sin φ = v 1 / (r * Real.sin θ) := by
      by_cases h : 0 < v 1
      · simp only [φ, h, ↓reduceIte]; exact hsin_arg
      · simp only [φ, h, ↓reduceIte, Real.sin_add_two_pi]; exact hsin_arg
    refine ⟨![r, θ, φ], ⟨hr_gt, hθ_pos, hθ_lt, hφ_pos, hφ_lt⟩, ?_⟩
    have hrs_ne : r * Real.sin θ ≠ 0 := (mul_pos hr_pos hsinθ_pos).ne'
    ext i
    fin_cases i
    · change r * Real.sin θ * Real.cos φ = v 0
      rw [hcosφ]; field_simp [hrs_ne]
    · change r * Real.sin θ * Real.sin φ = v 1
      rw [hsinφ]; field_simp [hrs_ne]
    · change r * Real.cos θ = v 2
      rw [hcosθ]; field_simp [hr_pos.ne']
  have hker_ne_top : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ≠ ⊤ := by
    intro htop
    have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
      rw [htop]; trivial
    simp at hmem
  have hker_zero :
      volume (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) :
        Set (Fin 3 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hker_ne_top
  have hmeas_zero : volume ({v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖} \ (sphFun '' sphBox ε)) = 0 :=
    measure_mono_null hdiff hker_zero
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hmeas_zero⟩

private noncomputable def tripleEquiv : (ℝ × (ℝ × ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm

private lemma tripleEquiv_apply (p : ℝ × (ℝ × ℝ)) :
    tripleEquiv p = ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_tripleEquiv :
    MeasurePreserving tripleEquiv volume volume := by
  unfold tripleEquiv
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma tripleEquiv_preimage_sphBox (ε : ℝ) :
    tripleEquiv ⁻¹' sphBox ε =
      Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) := by
  ext ⟨r, θ, φ⟩
  simp only [Set.mem_preimage, tripleEquiv_apply, sphBox, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo]
  tauto

private lemma setIntegral_exterior_eq_spherical {ε : ℝ} (hε : 0 ≤ ε) (f : E3 → ℂ)
    (hint : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))) :
    ∫ y in {y : E3 | ε < ‖y‖}, f y =
      ∫ r in Set.Ioi ε, ∫ θ in Set.Ioo 0 Real.pi, ∫ φ in Set.Ioo 0 (2 * Real.pi),
        ((r ^ 2 * Real.sin θ : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![r, θ, φ])) := by
  have h1 : ∫ y in {y : E3 | ε < ‖y‖}, f y =
      ∫ v in {v : Fin 3 → ℝ | ε < ‖WithLp.toLp 2 v‖}, f (WithLp.toLp 2 v) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    simpa [Set.preimage] using
      (hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
        f {y : E3 | ε < ‖y‖}).symm
  rw [h1, ← setIntegral_congr_set (sphFun_image_ae_eq ε hε)]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_sphBox ε)
    (fun x _ => (hasFDerivAt_sphFun x).hasFDerivWithinAt) (injOn_sphFun ε hε)]
  have hcongr : ∫ x in sphBox ε,
      |(Matrix.toLin' (sphJac x)).toContinuousLinearMap.det| • f (WithLp.toLp 2 (sphFun x)) =
      ∫ x in sphBox ε, ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)) := by
    refine setIntegral_congr_fun (measurableSet_sphBox ε) (fun x hx => ?_)
    rw [det_sphJac, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1).le), Complex.real_smul]
  rw [hcongr]
  have h2 : ∫ x in sphBox ε, ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)) =
      ∫ p in tripleEquiv ⁻¹' sphBox ε,
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) := by
    have h := (measurePreserving_tripleEquiv.setIntegral_preimage_emb
      tripleEquiv.measurableEmbedding
      (fun x => ((x 0 ^ 2 * Real.sin (x 1) : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun x)))
      (sphBox ε)).symm
    simpa [tripleEquiv_apply] using h
  rw [h2, tripleEquiv_preimage_sphBox ε]
  have hint' : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hint
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint']
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioi ε)),
      IntegrableOn
        (fun q : ℝ × ℝ =>
          ((r ^ 2 * Real.sin q.1 : ℝ) : ℂ) * f (WithLp.toLp 2 (sphFun ![r, q.1, q.2])))
        (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) (volume.prod volume) := by
    have hprod := hint'.integrable
    rw [← Measure.prod_restrict] at hprod
    exact hprod.prod_right_ae.mono fun r hr => by
      simpa [IntegrableOn, Measure.volume_eq_prod] using hr
  refine integral_congr_ae (hae.mono fun r hr => ?_)
  dsimp only
  rw [Measure.volume_eq_prod, setIntegral_prod _ hr]

/-! ### 2. Elementary angular integrals on the unit sphere -/

private lemma int_phi_one :
    ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 : ℂ) = (2 * Real.pi : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp

private lemma int_phi_cos :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.cos φ : ℂ) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos φ : ℂ) φ :=
    fun φ _ => (Real.hasDerivAt_sin φ).ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => (Real.cos φ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.sin_two_pi]

private lemma int_phi_sin :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin φ : ℂ) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => (-(Real.cos t) : ℂ)) (Real.sin φ : ℂ) φ := by
    intro φ _
    simpa using ((Real.hasDerivAt_cos φ).neg).ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => (Real.sin φ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.cos_two_pi]

private lemma int_phi_cos_mul_sin :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.cos φ : ℂ) * (Real.sin φ : ℂ) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => ((Real.sin t ^ 2 / 2 : ℝ) : ℂ))
        ((Real.cos φ : ℂ) * (Real.sin φ : ℂ)) φ := by
    intro φ _
    have hd : HasDerivAt (fun t : ℝ => Real.sin t ^ 2 / 2) (Real.cos φ * Real.sin φ) φ := by
      have h := ((Real.hasDerivAt_sin φ).pow 2).div_const 2
      have hderiv : 2 * Real.sin φ ^ (2 - 1) * Real.cos φ / 2 = Real.cos φ * Real.sin φ := by
        norm_num; ring
      rw [← hderiv]
      exact h
    simpa [Complex.ofReal_mul] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => (Real.cos φ : ℂ) * (Real.sin φ : ℂ))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_cos).mul
      (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.sin_two_pi]

private lemma int_phi_cos_sq :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.cos φ : ℂ) * (Real.cos φ : ℂ) = (Real.pi : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => ((t / 2 + Real.sin (2 * t) / 4 : ℝ) : ℂ))
        ((Real.cos φ : ℂ) * (Real.cos φ : ℂ)) φ := by
    intro φ _
    have hd : HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * t) / 4) (Real.cos φ * Real.cos φ) φ := by
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4)
          (Real.cos (2 * φ) * 2 / 4) φ := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ hlin).div_const 4
      have hderiv : 1 / 2 + Real.cos (2 * φ) * 2 / 4 = Real.cos φ * Real.cos φ := by
        rw [Real.cos_two_mul]; ring
      rw [← hderiv]
      exact h1.add h2
    simpa [Complex.ofReal_mul] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => (Real.cos φ : ℂ) * (Real.cos φ : ℂ))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_cos).mul
      (Complex.continuous_ofReal.comp Real.continuous_cos)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 4 * Real.pi := by ring
    rw [this]; exact Real.sin_nat_mul_pi 4
  simp [hsin4]

private lemma int_phi_sin_sq :
    ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin φ : ℂ) * (Real.sin φ : ℂ) = (Real.pi : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => ((t / 2 - Real.sin (2 * t) / 4 : ℝ) : ℂ))
        ((Real.sin φ : ℂ) * (Real.sin φ : ℂ)) φ := by
    intro φ _
    have hd : HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4) (Real.sin φ * Real.sin φ) φ := by
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4)
          (Real.cos (2 * φ) * 2 / 4) φ := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ hlin).div_const 4
      have hsc := Real.sin_sq_add_cos_sq φ
      have hderiv : 1 / 2 - Real.cos (2 * φ) * 2 / 4 = Real.sin φ * Real.sin φ := by
        rw [Real.cos_two_mul']; linarith
      rw [← hderiv]
      exact h1.sub h2
    simpa [Complex.ofReal_mul] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun φ : ℝ => (Real.sin φ : ℂ) * (Real.sin φ : ℂ))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
      (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 4 * Real.pi := by ring
    rw [this]; exact Real.sin_nat_mul_pi 4
  simp [hsin4]

private lemma int_theta_sin :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, (Real.sin θ : ℂ) = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => (-(Real.cos t) : ℂ)) (Real.sin θ : ℂ) θ := by
    intro θ _
    simpa using ((Real.hasDerivAt_cos θ).neg).ofReal_comp
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ)) volume 0 Real.pi :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.cos_pi, Real.cos_zero]
  norm_num

private lemma int_theta_sin_cube :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, (Real.sin θ : ℂ) ^ 3 = (4 / 3 : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => ((-Real.cos t + Real.cos t ^ 3 / 3 : ℝ) : ℂ))
        ((Real.sin θ : ℂ) ^ 3) θ := by
    intro θ _
    have hd : HasDerivAt (fun t : ℝ => -Real.cos t + Real.cos t ^ 3 / 3) (Real.sin θ ^ 3) θ := by
      have h1 := (Real.hasDerivAt_cos θ).neg
      have h2 := ((Real.hasDerivAt_cos θ).pow 3).div_const 3
      have hsc := Real.sin_sq_add_cos_sq θ
      have hderiv : -(-Real.sin θ) + 3 * Real.cos θ ^ (3 - 1) * (-Real.sin θ) / 3 = Real.sin θ ^ 3 := by
        have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
        norm_num
        rw [hcos2]
        ring
      rw [← hderiv]
      exact h1.add h2
    simpa [Complex.ofReal_pow] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ) ^ 3) volume 0 Real.pi :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 3).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.cos_pi, Real.cos_zero]
  ring

private lemma int_theta_sin_cos_sq :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, (Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2 = (2 / 3 : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => ((-(Real.cos t ^ 3 / 3) : ℝ) : ℂ))
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2) θ := by
    intro θ _
    have hd : HasDerivAt (fun t : ℝ => -(Real.cos t ^ 3 / 3)) (Real.sin θ * Real.cos θ ^ 2) θ := by
      have h := (((Real.hasDerivAt_cos θ).pow 3).div_const 3).neg
      have hderiv : -(3 * Real.cos θ ^ (3 - 1) * (-Real.sin θ) / 3) = Real.sin θ * Real.cos θ ^ 2 := by
        norm_num; ring
      rw [← hderiv]
      exact h
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hd.ofReal_comp
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2)
      volume 0 Real.pi :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
      ((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.cos_pi, Real.cos_zero]
  ring

private lemma sphere_integral_one :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) = 4 * (Real.pi : ℂ) := by
  have hinner : ∀ θ : ℝ,
      ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin θ : ℂ) =
      (Real.sin θ : ℂ) * (2 * (Real.pi : ℂ)) := by
    intro θ
    have h := integral_const_mul (Real.sin θ : ℂ) (fun _φ : ℝ => (1 : ℂ))
      (μ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
    simp only [mul_one] at h
    rw [h, int_phi_one]
  simp_rw [hinner]
  rw [integral_mul_const, int_theta_sin]
  ring

private lemma sphere_integral_unit_mul (i j : Fin 3) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ) =
      if i = j then (4 * (Real.pi : ℂ) / 3) else 0 := by
  fin_cases i <;> fin_cases j
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) =
      4 * (Real.pi : ℂ) / 3
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) =
        (Real.sin θ : ℂ) ^ 3 * (Real.pi : ℂ) := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ)) =
          fun φ => (Real.sin θ : ℂ) ^ 3 * ((Real.cos φ : ℂ) * (Real.cos φ : ℂ)) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_cos_sq]
    simp_rw [h1]
    rw [integral_mul_const, int_theta_sin_cube]
    ring
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.cos φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ)) =
          fun φ => (Real.sin θ : ℂ) ^ 3 * ((Real.cos φ : ℂ) * (Real.sin φ : ℂ)) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_cos_mul_sin, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * Real.cos θ : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.cos φ) * Real.cos θ : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.cos φ) * Real.cos θ : ℝ) : ℂ)) =
          fun φ => ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) * (Real.cos φ : ℂ) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_cos, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) : ℝ) : ℂ)) =
          fun φ => (Real.sin θ : ℂ) ^ 3 * ((Real.cos φ : ℂ) * (Real.sin φ : ℂ)) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_cos_mul_sin, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) =
      4 * (Real.pi : ℂ) / 3
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) =
        (Real.sin θ : ℂ) ^ 3 * (Real.pi : ℂ) := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ) : ℝ) : ℂ)) =
          fun φ => (Real.sin θ : ℂ) ^ 3 * ((Real.sin φ : ℂ) * (Real.sin φ : ℂ)) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_sin_sq]
    simp_rw [h1]
    rw [integral_mul_const, int_theta_sin_cube]
    ring
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * Real.cos θ : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * (((Real.sin θ * Real.sin φ) * Real.cos θ : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          (((Real.sin θ * Real.sin φ) * Real.cos θ : ℝ) : ℂ)) =
          fun φ => ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) * (Real.sin φ : ℂ) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_sin, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * ((Real.cos θ * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * ((Real.cos θ * (Real.sin θ * Real.cos φ) : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          ((Real.cos θ * (Real.sin θ * Real.cos φ) : ℝ) : ℂ)) =
          fun φ => ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) * (Real.cos φ : ℂ) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_cos, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * ((Real.cos θ * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) = 0
    have h1 : ∀ θ : ℝ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * ((Real.cos θ * (Real.sin θ * Real.sin φ) : ℝ) : ℂ) = 0 := by
      intro θ
      have hrw : (fun φ : ℝ => (Real.sin θ : ℂ) *
          ((Real.cos θ * (Real.sin θ * Real.sin φ) : ℝ) : ℂ)) =
          fun φ => ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ)) * (Real.sin φ : ℂ) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_sin, mul_zero]
    simp_rw [h1]; exact integral_zero _ _
  · change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (Real.sin θ : ℂ) * ((Real.cos θ * Real.cos θ : ℝ) : ℂ) = 4 * (Real.pi : ℂ) / 3
    have h1 : ∀ θ : ℝ,
        ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * ((Real.cos θ * Real.cos θ : ℝ) : ℂ) =
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2) * (2 * (Real.pi : ℂ)) := by
      intro θ
      have hrw : (fun _φ : ℝ => (Real.sin θ : ℂ) * ((Real.cos θ * Real.cos θ : ℝ) : ℂ)) =
          fun _φ => ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2) * (1 : ℂ) := by
        ext φ; simp only [Complex.ofReal_mul]; ring
      rw [hrw, integral_const_mul, int_phi_one]
    simp_rw [h1]
    rw [integral_mul_const, int_theta_sin_cos_sq]
    ring

/-! ### 3. Reduction of `pvTrunc k h2 ε` for `ε > 0` -/

private lemma greenReg_apply (k : ℝ) (y : E3) (i j : Fin 3) :
    greenReg k y i j =
      greenPerp k ‖y‖ * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) +
        (greenPar k ‖y‖ - greenPerp k ‖y‖) *
          (((‖y‖⁻¹ • y) i * (‖y‖⁻¹ • y) j : ℝ) : ℂ) := by
  unfold greenReg
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  change greenPerp k ‖y‖ * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j -
      (((‖y‖⁻¹ • y) i * (‖y‖⁻¹ • y) j : ℝ) : ℂ)) +
    greenPar k ‖y‖ * (((‖y‖⁻¹ • y) i * (‖y‖⁻¹ • y) j : ℝ) : ℂ) = _
  ring

private lemma continuous_sphUnit (m : Fin 3) :
    Continuous (fun q : ℝ × ℝ => (sphUnit q.1 q.2 m : ℂ)) := by
  have hfst : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
  have hsnd : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  fin_cases m
  · exact Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp hfst).mul (Real.continuous_cos.comp hsnd))
  · exact Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp hfst).mul (Real.continuous_sin.comp hsnd))
  · exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp hfst)

private lemma continuous_sphUnit_phi (θ : ℝ) (m : Fin 3) :
    Continuous (fun φ : ℝ => (sphUnit θ φ m : ℂ)) := by
  fin_cases m
  · change Continuous (fun φ : ℝ => ((Real.sin θ * Real.cos φ : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)
  · change Continuous (fun φ : ℝ => ((Real.sin θ * Real.sin φ : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin)
  · change Continuous (fun _φ : ℝ => (Real.cos θ : ℂ))
    exact continuous_const

private lemma sphUnit_coord (r θ φ : ℝ) (hr : 0 < r) (m : Fin 3) :
    (‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖⁻¹ • WithLp.toLp 2 (sphFun ![r, θ, φ])) m =
      sphUnit θ φ m := by
  rw [PiLp.smul_apply, smul_eq_mul, norm_toLp_sphFun ![r, θ, φ] hr.le]
  fin_cases m
  · change r⁻¹ * (r * Real.sin θ * Real.cos φ) = Real.sin θ * Real.cos φ
    field_simp [hr.ne']
  · change r⁻¹ * (r * Real.sin θ * Real.sin φ) = Real.sin θ * Real.sin φ
    field_simp [hr.ne']
  · change r⁻¹ * (r * Real.cos θ) = Real.cos θ
    field_simp [hr.ne']

private lemma pvTrunc_radial_eval {k r : ℝ} (hr_pos : 0 < r) (h2 : ℝ → ℝ) (i j : Fin 3) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ((r ^ 2 * Real.sin θ : ℝ) : ℂ) *
        (greenReg k (WithLp.toLp 2 (sphFun ![r, θ, φ])) i j *
          (h2 ‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖ : ℂ)) =
    if i = j then
      -(2 / 3 : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (h2 r : ℂ))
    else 0 := by
  have hfun : ∀ θ φ : ℝ,
      ((r ^ 2 * Real.sin θ : ℝ) : ℂ) *
        (greenReg k (WithLp.toLp 2 (sphFun ![r, θ, φ])) i j *
          (h2 ‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖ : ℂ)) =
      ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) *
        (Real.sin θ : ℂ) +
      ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
        ((Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) := by
    intro θ φ
    have hnorm_y : ‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖ = r :=
      norm_toLp_sphFun ![r, θ, φ] hr_pos.le
    rw [greenReg_apply, sphUnit_coord r θ φ hr_pos i, sphUnit_coord r θ φ hr_pos j, hnorm_y]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [hfun]
  have h_inner : ∀ θ : ℝ,
      ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) *
            (Real.sin θ : ℂ) +
          ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
            ((Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ))) =
      ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) *
          (∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin θ : ℂ)) +
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
          (∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) := by
    intro θ
    have hint1 : IntegrableOn (fun _φ : ℝ =>
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) *
          (Real.sin θ : ℂ)) (Set.Ioo 0 (2 * Real.pi)) := by
      refine integrableOn_const (hs := ?_)
      simp only [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_ne_top
    have hint2 : IntegrableOn (fun φ : ℝ =>
        ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
          ((Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)))
        (Set.Ioo 0 (2 * Real.pi)) := by
      refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      have hce : (fun φ : ℝ => ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
          ((Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ))) =
          fun φ => ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
            ((Real.sin θ : ℂ) * ((sphUnit θ φ i : ℂ) * (sphUnit θ φ j : ℂ))) := by
        ext φ; simp only [Complex.ofReal_mul]
      rw [hce]
      exact continuous_const.mul (continuous_const.mul
        ((continuous_sphUnit_phi θ i).mul (continuous_sphUnit_phi θ j)))
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  simp_rw [h_inner]
  have hint_t1 : IntegrableOn (fun θ : ℝ =>
      ((r : ℂ) ^ 2 * (h2 r : ℂ) * greenPerp k r * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) *
        ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin θ : ℂ)) (Set.Ioo 0 Real.pi) := by
    have hrw : ∀ θ : ℝ, ∫ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (Real.sin θ : ℂ) =
        (Real.sin θ : ℂ) * (2 * (Real.pi : ℂ)) := by
      intro θ
      have h := integral_const_mul (Real.sin θ : ℂ) (fun _φ : ℝ => (1 : ℂ))
        (μ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      simp only [mul_one] at h
      rw [h, int_phi_one]
    simp_rw [hrw]
    refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    exact continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  have hint_t2 : IntegrableOn (fun θ : ℝ =>
      ((r : ℂ) ^ 2 * (h2 r : ℂ) * (greenPar k r - greenPerp k r)) *
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) (Set.Ioo 0 Real.pi) := by
    have hcont_t : Continuous (fun θ : ℝ =>
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) := by
      have h_eq_ivl : (fun θ : ℝ =>
          ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) =
          fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ) := by
        ext θ
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      rw [h_eq_ivl]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
      have hce : (Function.uncurry fun θ φ : ℝ =>
          (Real.sin θ : ℂ) * ((sphUnit θ φ i * sphUnit θ φ j : ℝ) : ℂ)) =
          fun q : ℝ × ℝ => (Real.sin q.1 : ℂ) * ((sphUnit q.1 q.2 i : ℂ) * (sphUnit q.1 q.2 j : ℂ)) := by
        ext ⟨θ, φ⟩; simp only [Function.uncurry_apply_pair, Complex.ofReal_mul]
      rw [hce]
      have hfst : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
      exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hfst)).mul
        ((continuous_sphUnit i).mul (continuous_sphUnit j))
    exact ((continuous_const.mul hcont_t).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul,
    sphere_integral_one, sphere_integral_unit_mul i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    unfold greenPerp greenPar
    field_simp [hrc, hpic]
    ring
  · simp [Matrix.one_apply_ne hij, hij]

private lemma pvTrunc_entry_eq {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (h2 : ℝ → ℝ) (hmeas : Measurable h2)
    (hint : IntegrableOn (fun r => r * h2 r) (Set.Ioi 0)) (i j : Fin 3) :
    pvTrunc k h2 ε i j =
      if i = j then
        -(2 / 3 : ℂ) *
          ∫ r in Set.Ioi ε, (r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (h2 r : ℂ)
      else 0 := by
  unfold pvTrunc
  have hgp_bound : ∀ r : ℝ, ε < r →
      ‖greenPerp k r‖ ≤ (1 / (k * ε) + 1 / (k * ε) ^ 2 + 1) / (4 * Real.pi * r) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε hr
    have hkr : 0 < k * r := mul_pos hk hr_pos
    have hke : 0 < k * ε := mul_pos hk hε
    have hke_le : k * ε ≤ k * r := mul_le_mul_of_nonneg_left hr.le hk.le
    unfold greenPerp
    rw [norm_div, norm_mul, norm_neg]
    have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
    have hden_n : ‖(4 * (Real.pi : ℂ) * (r : ℂ))‖ = 4 * Real.pi * r := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr_pos]
    rw [hexp_n, mul_one, hden_n]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : ‖Complex.I / ((k * r : ℝ) : ℂ) - 1 / ((k * r : ℝ) : ℂ) ^ 2 + 1‖ ≤
        ‖Complex.I / ((k * r : ℝ) : ℂ)‖ + ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ + ‖(1 : ℂ)‖ := by
      calc _ ≤ ‖Complex.I / ((k * r : ℝ) : ℂ) - 1 / ((k * r : ℝ) : ℂ) ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    have h2' : ‖Complex.I / ((k * r : ℝ) : ℂ)‖ = 1 / (k * r) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    have h3' : ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ = 1 / (k * r) ^ 2 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    rw [h2', h3', norm_one] at h1
    have hd1 : 1 / (k * r) ≤ 1 / (k * ε) := one_div_le_one_div_of_le hke hke_le
    have hd2 : 1 / (k * r) ^ 2 ≤ 1 / (k * ε) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hke) (sq_le_sq' (by linarith) hke_le)
    linarith
  have hgl_bound : ∀ r : ℝ, ε < r →
      ‖greenPar k r‖ ≤ 2 * (1 / (k * ε) + 1 / (k * ε) ^ 2) / (4 * Real.pi * r) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε hr
    have hkr : 0 < k * r := mul_pos hk hr_pos
    have hke : 0 < k * ε := mul_pos hk hε
    have hke_le : k * ε ≤ k * r := mul_le_mul_of_nonneg_left hr.le hk.le
    unfold greenPar
    rw [norm_div, norm_mul, norm_mul]
    have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
    have hden_n : ‖(4 * (Real.pi : ℂ) * (r : ℂ))‖ = 4 * Real.pi * r := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr_pos]
    rw [hexp_n, mul_one, hden_n, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := norm_sub_le (Complex.I / ((k * r : ℝ) : ℂ)) (1 / ((k * r : ℝ) : ℂ) ^ 2)
    have h2' : ‖Complex.I / ((k * r : ℝ) : ℂ)‖ = 1 / (k * r) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    have h3' : ‖1 / ((k * r : ℝ) : ℂ) ^ 2‖ = 1 / (k * r) ^ 2 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkr]
    rw [h2', h3'] at h1
    have hd1 : 1 / (k * r) ≤ 1 / (k * ε) := one_div_le_one_div_of_le hke hke_le
    have hd2 : 1 / (k * r) ^ 2 ≤ 1 / (k * ε) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hke) (sq_le_sq' (by linarith) hke_le)
    linarith
  have hunit_coord : ∀ (r θ φ : ℝ) (hr : 0 < r) (m : Fin 3),
      (‖WithLp.toLp 2 (sphFun ![r, θ, φ])‖⁻¹ • WithLp.toLp 2 (sphFun ![r, θ, φ])) m =
        sphUnit θ φ m := by
    intro r θ φ hr m
    rw [PiLp.smul_apply, smul_eq_mul, norm_toLp_sphFun ![r, θ, φ] hr.le]
    fin_cases m
    · change r⁻¹ * (r * Real.sin θ * Real.cos φ) = Real.sin θ * Real.cos φ
      field_simp [hr.ne']
    · change r⁻¹ * (r * Real.sin θ * Real.sin φ) = Real.sin θ * Real.sin φ
      field_simp [hr.ne']
    · change r⁻¹ * (r * Real.cos θ) = Real.cos θ
      field_simp [hr.ne']
  have hunit_le : ∀ (θ φ : ℝ) (m : Fin 3), |sphUnit θ φ m| ≤ 1 := by
    intro θ φ m
    fin_cases m
    · change |Real.sin θ * Real.cos φ| ≤ 1
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    · change |Real.sin θ * Real.sin φ| ≤ 1
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    · change |Real.cos θ| ≤ 1
      exact Real.abs_cos_le_one _
  have hprod_int : IntegrableOn
      (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          (greenReg k (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) i j *
            (h2 ‖WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])‖ : ℂ)))
      (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
    let C : ℝ := (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi)
    have hdom_r : IntegrableOn (fun r : ℝ => C * ‖r * h2 r‖) (Set.Ioi ε) :=
      ((hint.mono_set (Set.Ioi_subset_Ioi hε.le)).norm).const_mul C
    have hdom_ang : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ))
        (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) := by
      refine integrableOn_const (hs := ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hdom : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => (C * ‖p.1 * h2 p.1‖) * (1 : ℝ))
        (Set.Ioi ε ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hdom_r.integrable.mul_prod hdom_ang.integrable
    have hmeas_f : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ) *
          (greenReg k (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) i j *
            (h2 ‖WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])‖ : ℂ))) := by
      have hsph_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro m
        fin_cases m
        · exact ((continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
            (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)))
        · exact ((continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
            (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)))
        · exact continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      have hgr_m : Measurable (fun y : E3 => greenReg k y i j) := by
        have hgp_m : Measurable (fun y : E3 => greenPerp k ‖y‖) := by
          unfold greenPerp; fun_prop
        have hgl_m : Measurable (fun y : E3 => greenPar k ‖y‖) := by
          unfold greenPar; fun_prop
        have hi : Measurable (fun y : E3 => y i) := (EuclideanSpace.proj i).continuous.measurable
        have hj : Measurable (fun y : E3 => y j) := (EuclideanSpace.proj j).continuous.measurable
        have hdy_m : Measurable (fun y : E3 => dyad (‖y‖⁻¹ • y) i j) := by
          unfold dyad
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact Complex.continuous_ofReal.measurable.comp
            (((continuous_norm.measurable.inv).mul hi).mul ((continuous_norm.measurable.inv).mul hj))
        have hgr_eq : (fun y : E3 => greenReg k y i j) =
            fun y => greenPerp k ‖y‖ * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j - dyad (‖y‖⁻¹ • y) i j) +
              greenPar k ‖y‖ * dyad (‖y‖⁻¹ • y) i j := by
          ext y; unfold greenReg; simp
        rw [hgr_eq]
        exact (hgp_m.mul (measurable_const.sub hdy_m)).add (hgl_m.mul hdy_m)
      have hh2_m : Measurable (fun y : E3 => (h2 ‖y‖ : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hmeas.comp continuous_norm.measurable)
      have hjac_m : Measurable (fun p : ℝ × (ℝ × ℝ) => ((p.1 ^ 2 * Real.sin p.2.1 : ℝ) : ℂ)) := by
        fun_prop
      exact hjac_m.mul ((hgr_m.mul hh2_m).comp hsph_cont.measurable)
    refine hdom.mono' hmeas_f.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))]
    refine Filter.Eventually.of_forall fun p hp => ?_
    rcases hp with ⟨hr, hθ, hφ⟩
    have hr_pos : 0 < p.1 := lt_trans hε hr
    have hnorm_y : ‖WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])‖ = p.1 :=
      norm_toLp_sphFun ![p.1, p.2.1, p.2.2] hr_pos.le
    have hgr_val : greenReg k (WithLp.toLp 2 (sphFun ![p.1, p.2.1, p.2.2])) i j =
        greenPerp k p.1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) +
        (greenPar k p.1 - greenPerp k p.1) *
          ((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ) := by
      rw [greenReg_apply, hunit_coord p.1 p.2.1 p.2.2 hr_pos i,
        hunit_coord p.1 p.2.1 p.2.2 hr_pos j, hnorm_y]
    rw [hgr_val, hnorm_y]
    have h1_le : ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)‖ ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hdyad_le : ‖((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (hunit_le _ _ i) (hunit_le _ _ j) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hgr_le : ‖greenPerp k p.1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) +
        (greenPar k p.1 - greenPerp k p.1) *
          ((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ ≤ C / p.1 := by
      have hgp := hgp_bound p.1 hr
      have hgl := hgl_bound p.1 hr
      have htri : ‖greenPerp k p.1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) +
          (greenPar k p.1 - greenPerp k p.1) *
            ((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ ≤
          ‖greenPerp k p.1‖ * 1 + (‖greenPar k p.1‖ + ‖greenPerp k p.1‖) * 1 := by
        calc _ ≤ ‖greenPerp k p.1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)‖ +
              ‖(greenPar k p.1 - greenPerp k p.1) *
                ((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖greenPerp k p.1‖ * ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)‖ +
              ‖greenPar k p.1 - greenPerp k p.1‖ *
                ‖((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖greenPerp k p.1‖ * 1 + (‖greenPar k p.1‖ + ‖greenPerp k p.1‖) * 1 := by
              gcongr
              exact norm_sub_le _ _
      have hC_eq : C / p.1 = (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi * p.1) := by
        simp only [C]; ring
      rw [hC_eq]
      have hsum_le : 2 * ((1 / (k * ε) + 1 / (k * ε) ^ 2 + 1) / (4 * Real.pi * p.1)) +
          2 * (1 / (k * ε) + 1 / (k * ε) ^ 2) / (4 * Real.pi * p.1) =
          (4 * (1 / (k * ε) + 1 / (k * ε) ^ 2) + 2) / (4 * Real.pi * p.1) := by ring
      linarith
    simp only [mul_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg p.1), ← mul_assoc]
    have hr_abs : ‖p.1 * h2 p.1‖ = p.1 * |h2 p.1| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
    rw [hr_abs]
    have hsin_le : |Real.sin p.2.1| ≤ 1 := Real.abs_sin_le_one _
    have hC_nonneg : 0 ≤ C := by positivity
    calc p.1 ^ 2 * |Real.sin p.2.1| *
          ‖greenPerp k p.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
            (greenPar k p.1 - greenPerp k p.1) *
              ((sphUnit p.2.1 p.2.2 i * sphUnit p.2.1 p.2.2 j : ℝ) : ℂ)‖ * |h2 p.1|
        ≤ p.1 ^ 2 * 1 * (C / p.1) * |h2 p.1| := by gcongr
      _ = C * (p.1 * |h2 p.1|) := by field_simp [hr_pos.ne']
  rw [setIntegral_exterior_eq_spherical hε.le (fun y => greenReg k y i j * (h2 ‖y‖ : ℂ)) hprod_int]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => pvTrunc_radial_eval (lt_trans hε hr) h2 i j)]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    rw [integral_const_mul]
  · simp [hij]

/-! ### 4. Scaling limit of `corrIntegral` as `a → 0⁺` -/

private lemma corrIntegral_scaling_tendsto_zero (k : ℝ) (H : ℝ → ℝ) :
    Tendsto (fun a : ℝ => corrIntegral k (fun r => H (r / a))) (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ := ∫ x in Set.Ioi (0 : ℝ), ‖x * H x‖
  have hM_bound : ∀ a : ℝ, 0 < a →
      ‖corrIntegral k (fun r => H (r / a))‖ ≤ a ^ 2 * M := by
    intro a ha
    unfold corrIntegral
    calc ‖∫ r in Set.Ioi (0 : ℝ),
            (r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (H (r / a) : ℂ)‖
        ≤ ∫ r in Set.Ioi (0 : ℝ),
            ‖(r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (H (r / a) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ r in Set.Ioi (0 : ℝ), r * |H (r / a)| := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
          have hr_pos : 0 < r := hr
          have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
            rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
          rw [norm_mul, norm_mul, hexp_n, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ = a ^ 2 * M := by
          rw [← integral_indicator measurableSet_Ioi]
          let f : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun x => ‖x * H x‖)
          have hpt : ∀ r : ℝ,
              (Set.Ioi (0 : ℝ)).indicator (fun r => r * |H (r / a)|) r = a * f (a⁻¹ * r) := by
            intro r
            by_cases hr : r ∈ Set.Ioi (0 : ℝ)
            · have hr_pos : 0 < r := hr
              have har : a⁻¹ * r ∈ Set.Ioi (0 : ℝ) := mul_pos (inv_pos.mpr ha) hr_pos
              rw [Set.indicator_of_mem hr]
              simp only [f, Set.indicator_of_mem har, Real.norm_eq_abs, abs_mul,
                abs_of_pos (mul_pos (inv_pos.mpr ha) hr_pos), div_eq_inv_mul]
              field_simp [ha.ne']
            · have hnot : a⁻¹ * r ∉ Set.Ioi (0 : ℝ) := by
                simp only [Set.mem_Ioi, not_lt] at hr ⊢
                exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hr
              simp [f, Set.indicator_of_notMem hr, Set.indicator_of_notMem hnot]
          simp_rw [hpt]
          rw [integral_const_mul, Measure.integral_comp_mul_left f a⁻¹]
          simp only [inv_inv, smul_eq_mul, abs_of_pos ha, f,
            integral_indicator measurableSet_Ioi, M]
          ring
  have hsq : Tendsto (fun a : ℝ => a ^ 2 * M) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => a ^ 2 * M) (𝓝 (0 : ℝ)) (𝓝 (0 ^ 2 * M)) :=
      ((continuous_pow 2).mul continuous_const).continuousAt.tendsto
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact hM_bound a ha

end SolQCA

theorem solution (n0 k : ℝ) (hn0 : 0 < n0) (hk : 0 < k) (t0 : ℂ) (h2 : ℝ → ℝ)
    (hmeas : Measurable h2) (hint : IntegrableOn (fun r => r * h2 r) (Set.Ioi 0))
    (hg2 : ∀ r, -1 ≤ h2 r) :
    Tendsto (pvTrunc k h2) (𝓝[>] 0)
      (𝓝 ((-(2 / 3) * corrIntegral k h2) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∧
    (∀ Sig : ℂ,
      Sig • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          ((n0 : ℂ) * t0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            ((n0 : ℂ) * t0 * Sig / (3 * (k : ℂ) ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            ((n0 : ℂ) * t0 * Sig) • pvGreenIntegral k h2 ↔
        (1 + n0 * t0 / (3 * (k : ℂ) ^ 2) + 2 * n0 * t0 * corrIntegral k h2 / 3 ≠ 0 ∧
          Sig = qcaSelfEnergy n0 k t0 h2)) ∧
    (∀ H : ℝ → ℝ, Measurable H → IntegrableOn (fun x => x * H x) (Set.Ioi 0) →
      1 + n0 * t0 / (3 * (k : ℂ) ^ 2) ≠ 0 →
      Tendsto (fun a : ℝ => qcaSelfEnergy n0 k t0 (fun r => H (r / a))) (𝓝[>] 0)
        (𝓝 (llrSelfEnergy n0 k t0))) := by
  -- Part 1: Principal-value limit of `pvTrunc k h2` as `ε → 0⁺`
  have hpart1 : Tendsto (pvTrunc k h2) (𝓝[>] 0)
      (𝓝 ((-(2 / 3) * corrIntegral k h2) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
    let F : ℝ → ℂ := fun r => (r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (h2 r : ℂ)
    have hF_meas : Measurable F := by
      unfold F; fun_prop
    have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
      refine hint.norm.mono' hF_meas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun r hr => ?_
      have hexp_n : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (k * r)
      simp only [F]
      rw [norm_mul, norm_mul, hexp_n, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h_rad : Tendsto (fun ε : ℝ => ∫ r in Set.Ioi ε, F r) (𝓝[>] 0) (𝓝 (corrIntegral k h2)) := by
      change Tendsto (fun ε : ℝ => ∫ r in Set.Ioi ε, F r) (𝓝[>] 0) (𝓝 (∫ r in Set.Ioi (0 : ℝ), F r))
      have h_eq : ∀ ε : ℝ, ∫ r in Set.Ioi ε, F r = ∫ r : ℝ, (Set.Ioi ε).indicator F r := fun ε =>
        (integral_indicator measurableSet_Ioi).symm
      simp_rw [h_eq]
      have hbound_int : Integrable (fun r : ℝ => ‖(Set.Ioi (0 : ℝ)).indicator F r‖) volume :=
        ((integrable_indicator_iff measurableSet_Ioi).mpr hF_int).norm
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r : ℝ => ‖(Set.Ioi (0 : ℝ)).indicator F r‖) ?_ ?_ hbound_int ?_
      · exact Filter.Eventually.of_forall fun ε =>
          (hF_meas.indicator measurableSet_Ioi).aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun ε hε => Filter.Eventually.of_forall fun r => ?_
        by_cases hr : r ∈ Set.Ioi ε
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans hε hr)
          simp [Set.indicator_of_mem hr, Set.indicator_of_mem hr0]
        · simp [Set.indicator_of_notMem hr]
      · refine Filter.Eventually.of_forall fun r => ?_
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hr]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
          have hmem : r ∈ Set.Ioi ε := hε.2
          rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hr]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hnot : r ∉ Set.Ioi ε := by
            simp only [Set.mem_Ioi, not_lt] at hr ⊢
            have hε0 : (0 : ℝ) < ε := hε
            linarith
          rw [Set.indicator_of_notMem hnot]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hcongr : (fun ε => pvTrunc k h2 ε i i) =ᶠ[𝓝[>] 0]
          (fun ε => -(2 / 3 : ℂ) * ∫ r in Set.Ioi ε, F r) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [SolQCA.pvTrunc_entry_eq hk hε h2 hmeas hint i i]
        simp [F]
      exact (h_rad.const_mul (-(2 / 3 : ℂ))).congr' hcongr.symm
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [SolQCA.pvTrunc_entry_eq hk hε h2 hmeas hint i j]
      simp [hij]
  -- Part 2: Self-consistency equation for `qcaSelfEnergy`
  have hpv_eq : pvGreenIntegral k h2 =
      (-(2 / 3) * corrIntegral k h2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
    hpart1.limUnder_eq
  have hpart2 : ∀ Sig : ℂ,
      Sig • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          ((n0 : ℂ) * t0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            ((n0 : ℂ) * t0 * Sig / (3 * (k : ℂ) ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            ((n0 : ℂ) * t0 * Sig) • pvGreenIntegral k h2 ↔
        (1 + n0 * t0 / (3 * (k : ℂ) ^ 2) + 2 * n0 * t0 * corrIntegral k h2 / 3 ≠ 0 ∧
          Sig = qcaSelfEnergy n0 k t0 h2) := by
    intro Sig
    let D : ℂ := 1 + n0 * t0 / (3 * (k : ℂ) ^ 2) + 2 * n0 * t0 * corrIntegral k h2 / 3
    have hmat_iff :
        Sig • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
            ((n0 : ℂ) * t0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              ((n0 : ℂ) * t0 * Sig / (3 * (k : ℂ) ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              ((n0 : ℂ) * t0 * Sig) • pvGreenIntegral k h2 ↔
          Sig * D = (n0 : ℂ) * t0 := by
      rw [hpv_eq, smul_smul, ← sub_smul, ← add_smul]
      constructor
      · intro h
        have h00 := congr_fun (congr_fun h 0) 0
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        simp only [D]
        linear_combination h00
      · intro h
        congr 1
        simp only [D] at h
        linear_combination h
    rw [hmat_iff]
    constructor
    · intro h
      have hD : D ≠ 0 := by
        intro hD0
        have hnt0 : (n0 : ℂ) * t0 = 0 := by rw [← h, hD0, mul_zero]
        have hn0c : (n0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
        have ht0 : t0 = 0 := (mul_eq_zero.mp hnt0).resolve_left hn0c
        have hD1 : D = 1 := by simp [D, ht0]
        rw [hD1] at hD0
        exact one_ne_zero hD0
      refine ⟨hD, ?_⟩
      unfold qcaSelfEnergy
      exact eq_div_of_mul_eq hD h
    · rintro ⟨hD, rfl⟩
      unfold qcaSelfEnergy
      exact div_mul_cancel₀ ((n0 : ℂ) * t0) hD
  -- Part 3: Point-particle scaling limit `a → 0⁺` recovers `llrSelfEnergy`
  have hpart3 : ∀ H : ℝ → ℝ, Measurable H → IntegrableOn (fun x => x * H x) (Set.Ioi 0) →
      1 + n0 * t0 / (3 * (k : ℂ) ^ 2) ≠ 0 →
      Tendsto (fun a : ℝ => qcaSelfEnergy n0 k t0 (fun r => H (r / a))) (𝓝[>] 0)
        (𝓝 (llrSelfEnergy n0 k t0)) := by
    intro H _hHmeas _hHint hdenom
    have hc := SolQCA.corrIntegral_scaling_tendsto_zero k H
    unfold qcaSelfEnergy llrSelfEnergy
    have hden_lim : Tendsto
        (fun a : ℝ =>
          1 + (n0 : ℂ) * t0 / (3 * (k : ℂ) ^ 2) +
            2 * (n0 : ℂ) * t0 * corrIntegral k (fun r => H (r / a)) / 3)
        (𝓝[>] 0) (𝓝 (1 + (n0 : ℂ) * t0 / (3 * (k : ℂ) ^ 2))) := by
      have h1 : Tendsto (fun a : ℝ => 2 * (n0 : ℂ) * t0 * corrIntegral k (fun r => H (r / a)) / 3)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.const_mul (2 * (n0 : ℂ) * t0)).div_const 3
      simpa using tendsto_const_nhds.add h1
    exact tendsto_const_nhds.div hden_lim hdenom
  exact ⟨hpart1, hpart2, hpart3⟩
