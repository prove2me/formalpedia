-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T21:03:28.291009+00:00
-- url     : https://prove2.me/submissions/849ed1c9-4fbd-4c2c-84a7-00e43f9c11d6

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_61.hex_90.Thm_DbarRegularity_fderiv_inverse_comp_apply
import Theorems.hex_8a.hex_2e.Thm_FiniteEnergyPlane_graphDbarJet_empty_zero_eq
import Theorems.hex_81.hex_ef.Thm_FiniteEnergyPlane_graphDbarPoint_jtilde_zero_eq_add
import Theorems.hex_b0.hex_56.Thm_FiniteEnergyPlane_exists_bound_norm_fderiv_proj
import Theorems.hex_37.hex_1c.Thm_FiniteEnergyPlane_differentiableAt_graphDbarPoint
import Theorems.hex_dc.hex_a2.Thm_FiniteEnergyPlane_differentiableAt_jtilde
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface



/-!
# G bd3cc5ca, part A: chart data for the zero-section jet
-/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DECG

/-- The space of `1`-jets of fields at a point. -/
abbrev EJ := (V 1 →L[ℝ] V 1) × (V 1 →L[ℝ] (V 1 →L[ℝ] V 1))

/-- The space of unweighted graph jets. -/
abbrev OJ := ℂ × (ℂ [×1]→L[ℝ] ℂ)

instance : NormedAddCommGroup EJ := inferInstance
instance : NormedSpace ℝ EJ := inferInstance
instance : NormedAddCommGroup OJ := inferInstance
instance : NormedSpace ℝ OJ := inferInstance

/-- Linear functionals on endomorphisms. -/
abbrev BT := (V 1 →L[ℝ] V 1) →L[ℝ] ℂ

instance : NormedAddCommGroup BT := inferInstance
instance : NormedSpace ℝ BT := inferInstance
instance : NormedAddCommGroup (ℂ →L[ℝ] BT) := inferInstance
instance : NormedSpace ℝ (ℂ →L[ℝ] BT) := inferInstance

/-- Evaluation targets. -/
abbrev AT := (V 1 →L[ℝ] V 1) →L[ℝ] V 1

instance : NormedAddCommGroup AT := inferInstance
instance : NormedSpace ℝ AT := inferInstance
instance : NormedAddCommGroup (ℂ →L[ℝ] AT) := inferInstance
instance : NormedSpace ℝ (ℂ →L[ℝ] AT) := inferInstance

/-- Evaluation `v ↦ (A ↦ A v)`. -/
def applyL : V 1 →L[ℝ] ((V 1 →L[ℝ] V 1) →L[ℝ] V 1) :=
  (ContinuousLinearMap.id ℝ (V 1 →L[ℝ] V 1)).flip

@[simp] lemma applyL_apply (v : V 1) (A : V 1 →L[ℝ] V 1) : applyL v A = A v := rfl

lemma norm_applyL_le (v : V 1) : ‖applyL v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A => ?_
  show ‖A v‖ ≤ ‖v‖ * ‖A‖
  exact (A.le_opNorm v).trans_eq (mul_comm _ _)

/-- `finrank (ℂ × ℂ) = finrank (V 1)`. -/
lemma finrank_eq : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun]

/-! ### The abstract jet map -/

section abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `(a, L) ↦ (β₀ a, dβ(·) a + β₀ ∘ L ∘ dx)`, the 1-jet at `0` of `q ↦ β q (A (x q))` in terms of the
1-jet `(a, L)` of `A` at `x 0`. -/
def jetT (β0 : Y →L[ℝ] ℂ) (dβ : ℂ →L[ℝ] (Y →L[ℝ] ℂ)) (dx : ℂ →L[ℝ] X) :
    (Y × (X →L[ℝ] Y)) →L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)) :=
  (β0.comp (ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y))).prod
    ((continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (dβ.flip.comp (ContinuousLinearMap.fst ℝ Y (X →L[ℝ] Y)) +
        ((ContinuousLinearMap.compL ℝ ℂ Y ℂ β0).comp
          ((ContinuousLinearMap.compL ℝ ℂ X Y).flip dx)).comp
          (ContinuousLinearMap.snd ℝ Y (X →L[ℝ] Y))))

lemma jetT_apply (β0 : Y →L[ℝ] ℂ) (dβ : ℂ →L[ℝ] (Y →L[ℝ] ℂ)) (dx : ℂ →L[ℝ] X) (a : Y)
    (L : X →L[ℝ] Y) :
    jetT β0 dβ dx (a, L) = (β0 a, (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
      (dβ.flip a + β0.comp (L.comp dx))) := rfl

lemma norm_jetT_le (β0 : Y →L[ℝ] ℂ) (dβ : ℂ →L[ℝ] (Y →L[ℝ] ℂ)) (dx : ℂ →L[ℝ] X) :
    ‖jetT β0 dβ dx‖ ≤ ‖β0‖ + ‖dβ‖ + ‖β0‖ * ‖dx‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hu : jetT β0 dβ dx u = (β0 u.1, (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
      (dβ.flip u.1 + β0.comp (u.2.comp dx))) := rfl
  rw [hu, Prod.norm_def, LinearIsometryEquiv.norm_map]
  have ha : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have hL : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have e1 : ‖dβ.flip u.1‖ ≤ ‖dβ‖ * ‖u‖ := by
    refine (dβ.flip.le_opNorm u.1).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have e2 : ‖β0.comp (u.2.comp dx)‖ ≤ ‖β0‖ * (‖u‖ * ‖dx‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have e0 : ‖β0 u.1‖ ≤ ‖β0‖ * ‖u‖ :=
    (β0.le_opNorm u.1).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hn : 0 ≤ ‖u‖ := by positivity
  have h1 : 0 ≤ ‖dβ‖ := by positivity
  have h2 : 0 ≤ ‖β0‖ * ‖dx‖ := by positivity
  have h3 : 0 ≤ ‖β0‖ := by positivity
  refine max_le ?_ ((norm_add_le _ _).trans ?_)
  · refine e0.trans (mul_le_mul_of_nonneg_right ?_ hn)
    linarith
  · calc ‖dβ.flip u.1‖ + ‖β0.comp (u.2.comp dx)‖ ≤ ‖dβ‖ * ‖u‖ + ‖β0‖ * (‖u‖ * ‖dx‖) :=
          add_le_add e1 e2
      _ = (‖dβ‖ + ‖β0‖ * ‖dx‖) * ‖u‖ := by ring
      _ ≤ (‖β0‖ + ‖dβ‖ + ‖β0‖ * ‖dx‖) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hn
          linarith

lemma fderiv_jet (β : ℂ → Y →L[ℝ] ℂ) (dβ : ℂ →L[ℝ] (Y →L[ℝ] ℂ)) (hβ : HasFDerivAt β dβ 0)
    (x : ℂ → X) (dx : ℂ →L[ℝ] X) (hx : HasFDerivAt x dx 0) (A : X → Y)
    (hA : DifferentiableAt ℝ A (x 0)) :
    fderiv ℝ (fun q => β q (A (x q))) 0 =
      dβ.flip (A (x 0)) + (β 0).comp ((fderiv ℝ A (x 0)).comp dx) := by
  have h := hβ.clm_apply (HasFDerivAt.comp (0 : ℂ) (g := A) (f := x) hA.hasFDerivAt hx)
  exact h.fderiv.trans (add_comm _ _)

end abstract

/-! ### Chart data -/

/-- The contact-plane part of the derivative of the zero section. -/
def piV (H : V 1 → ℝ) (Ψ : ℂ × ℂ → V 1) (q : ℂ) : V 1 :=
  (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
    Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))

/-- The `b`-row of the inverse derivative of the chart along the zero section. -/
def Binv (Ψ : ℂ × ℂ → V 1) (q : ℂ) : V 1 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Ψ (q, 0)).inverse

/-- `A ↦ Binv q (A (π q))`. -/
def beta (H : V 1 → ℝ) (Ψ : ℂ × ℂ → V 1) (q : ℂ) : BT :=
  (Binv Ψ q).comp (applyL (piV H Ψ q))

/-- The projected zero section. -/
def xq (H : V 1 → ℝ) (Ψ : ℂ × ℂ → V 1) (q : ℂ) : V 1 := proj H (Ψ (q, 0))

lemma chart_equiv (C : ℝ) (hC : 0 < C) (Ψ : ℂ × ℂ → V 1)
    (hinj : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) :
    ∃ e : (ℂ × ℂ) ≃L[ℝ] V 1, fderiv ℝ Ψ (0, 0) = e ∧
      ‖(e.symm : V 1 →L[ℝ] (ℂ × ℂ))‖ ≤ C := by
  set D₀ := fderiv ℝ Ψ (0, 0) with hD₀_def
  have hD₀inj : Function.Injective D₀ := by
    intro a b hab
    have h := hinj (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hD₀bij : Function.Bijective D₀ :=
    ⟨hD₀inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_eq
      (f := (D₀ : (ℂ × ℂ) →ₗ[ℝ] V 1))).1 hD₀inj⟩
  refine ⟨ContinuousLinearEquiv.ofBijective D₀
    (LinearMap.ker_eq_bot_of_injective hD₀bij.1) (LinearMap.range_eq_top.2 hD₀bij.2), rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun u => ?_
  set E₀ : (ℂ × ℂ) ≃L[ℝ] V 1 := ContinuousLinearEquiv.ofBijective D₀
    (LinearMap.ker_eq_bot_of_injective hD₀bij.1) (LinearMap.range_eq_top.2 hD₀bij.2)
  have hE₀ : (E₀ : (ℂ × ℂ) →L[ℝ] V 1) = D₀ := rfl
  have h := hinj (E₀.symm u)
  have h2 : D₀ (E₀.symm u) = u := by
    rw [← hE₀, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [h2] at h
  exact h

lemma binv_data (C : ℝ) (hC : 0 < C) (Ψ : ℂ × ℂ → V 1) (hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0))
    (hb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C)
    (hinj : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) :
    ∃ dB : ℂ →L[ℝ] (V 1 →L[ℝ] ℂ), HasFDerivAt (Binv Ψ) dB 0 ∧ ‖Binv Ψ 0‖ ≤ C ∧
      ‖dB‖ ≤ C ^ 3 := by
  obtain ⟨e, he, heC⟩ := chart_equiv C hC Ψ hinj
  have hD2C : ‖fderiv ℝ (fderiv ℝ Ψ) (0, 0)‖ ≤ C := by
    have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Ψ) (x := ((0 : ℂ), (0 : ℂ))) (n := 1)
    rw [norm_iteratedFDeriv_one] at e1
    rw [e1]
    exact hb 2 le_rfl
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, 0) :=
    (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set dD := (fderiv ℝ (fderiv ℝ Ψ) (0, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) with hdD_def
  have hι : HasFDerivAt (fun q : ℂ => ((q, 0) : ℂ × ℂ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) 0 :=
    hasFDerivAt_prodMk_left _ _
  have hDq : HasFDerivAt (fun q : ℂ => fderiv ℝ Ψ (q, 0)) dD 0 :=
    HasFDerivAt.comp (0 : ℂ) (g := fderiv ℝ Ψ) (f := fun q : ℂ => ((q, 0) : ℂ × ℂ))
      hdΨ.hasFDerivAt hι
  have hdDC : ‖dD‖ ≤ C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ (fderiv ℝ Ψ) (0, 0)‖ * ‖ContinuousLinearMap.inl ℝ ℂ ℂ‖
        ≤ C * 1 := mul_le_mul hD2C (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _) hC.le
      _ = C := mul_one C
  obtain ⟨hd, hform⟩ := DbarRegularity.fderiv_inverse_comp_apply
    (fun q : ℂ => fderiv ℝ Ψ (q, 0)) 0 dD hDq e he
  set snd2 := ContinuousLinearMap.snd ℝ ℂ ℂ with hsnd2
  have hsnd : ‖snd2‖ ≤ 1 := ContinuousLinearMap.norm_snd_le _ _ _
  set dI := fderiv ℝ (fun q : ℂ => (fderiv ℝ Ψ (q, 0)).inverse) 0 with hdI
  refine ⟨(ContinuousLinearMap.compL ℝ (V 1) (ℂ × ℂ) ℂ snd2).comp dI,
    (ContinuousLinearMap.compL ℝ (V 1) (ℂ × ℂ) ℂ snd2).hasFDerivAt.comp (0 : ℂ) hd.hasFDerivAt,
    ?_, ?_⟩
  · have h0 : (fderiv ℝ Ψ ((0 : ℂ), (0 : ℂ))).inverse = (e.symm : V 1 →L[ℝ] (ℂ × ℂ)) := by
      rw [he, ContinuousLinearMap.inverse_equiv]
    show ‖snd2.comp (fderiv ℝ Ψ ((0 : ℂ), (0 : ℂ))).inverse‖ ≤ C
    rw [h0]
    calc ‖snd2.comp (e.symm : V 1 →L[ℝ] (ℂ × ℂ))‖ ≤ ‖snd2‖ * ‖(e.symm : V 1 →L[ℝ] (ℂ × ℂ))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C := mul_le_mul hsnd heC (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    show ‖snd2.comp (dI h)‖ ≤ C ^ 3 * ‖h‖
    rw [hdI, hform h]
    calc ‖snd2.comp (-((e.symm : V 1 →L[ℝ] (ℂ × ℂ)).comp ((dD h).comp
            (e.symm : V 1 →L[ℝ] (ℂ × ℂ)))))‖
        ≤ ‖snd2‖ * (‖(e.symm : V 1 →L[ℝ] (ℂ × ℂ))‖ * (‖dD h‖ *
            ‖(e.symm : V 1 →L[ℝ] (ℂ × ℂ))‖)) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [norm_neg]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (C * ((C * ‖h‖) * C)) := by
          have hdh : ‖dD h‖ ≤ C * ‖h‖ :=
            (dD.le_opNorm h).trans (mul_le_mul_of_nonneg_right hdDC (norm_nonneg _))
          gcongr
      _ = C ^ 3 * ‖h‖ := by ring

lemma piV_differentiableAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Ψ : ℂ × ℂ → V 1) (hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0)) (hy₀ : Ψ (0, 0) ≠ 0) :
    DifferentiableAt ℝ (piV H Ψ) 0 := by
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, 0) :=
    (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΨd : DifferentiableAt ℝ Ψ (0, 0) := hΨ2.differentiableAt (by norm_num)
  have hι : DifferentiableAt ℝ (fun q : ℂ => ((q, 0) : ℂ × ℂ)) 0 :=
    (hasFDerivAt_prodMk_left (0 : ℂ) (0 : ℂ)).differentiableAt
  have hy : DifferentiableAt ℝ (fun q : ℂ => Ψ (q, 0)) 0 :=
    DifferentiableAt.comp (0 : ℂ) (g := Ψ) (f := fun q : ℂ => ((q, 0) : ℂ × ℂ)) hΨd hι
  have hD : DifferentiableAt ℝ (fun q : ℂ => fderiv ℝ Ψ (q, 0)) 0 :=
    DifferentiableAt.comp (0 : ℂ) (g := fderiv ℝ Ψ) (f := fun q : ℂ => ((q, 0) : ℂ × ℂ)) hdΨ hι
  have h1 : DifferentiableAt ℝ (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1))) (Ψ (0, 0)) :=
    differentiableAt_jtilde H hH _ _ hy₀ (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (Jtilde H (fun _ => (0 : V 1 →L[ℝ] V 1))) (Ψ (0, 0)) :=
    differentiableAt_jtilde H hH _ _ hy₀ (differentiableAt_const _)
  have hW : DifferentiableAt ℝ (fun q : ℂ =>
      Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
        Jtilde H (fun _ => 0) (Ψ (q, 0))) 0 :=
    (h1.comp (0 : ℂ) hy).sub (h2.comp (0 : ℂ) hy)
  exact hW.clm_apply (hD.clm_apply (differentiableAt_const _))

lemma beta_data (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : ℝ) (hC : 0 < C)
    (Ψ : ℂ × ℂ → V 1) (hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0))
    (hb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) (hy₀ : Ψ (0, 0) ≠ 0)
    (hinj : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) :
    ∃ dβ : ℂ →L[ℝ] BT, HasFDerivAt (beta H Ψ) dβ 0 ∧
      ‖beta H Ψ 0‖ ≤ C * ‖piV H Ψ 0‖ ∧
      ‖dβ‖ ≤ C * ‖fderiv ℝ (piV H Ψ) 0‖ + C ^ 3 * ‖piV H Ψ 0‖ := by
  obtain ⟨dB, hB, hB0, hdB⟩ := binv_data C hC Ψ hΨ2 hb hinj
  have hπ := (piV_differentiableAt H hH Ψ hΨ2 hy₀).hasFDerivAt
  set dπ := fderiv ℝ (piV H Ψ) 0 with hdπ
  have happ : HasFDerivAt (fun q => applyL (piV H Ψ q)) (applyL.comp dπ) 0 :=
    HasFDerivAt.comp (0 : ℂ) (g := ⇑applyL) (f := piV H Ψ) applyL.hasFDerivAt hπ
  have hβ := hB.clm_comp happ
  refine ⟨_, hβ, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hB0 (norm_applyL_le _) (norm_nonneg _) hC.le)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(Binv Ψ 0).comp (applyL (dπ h))‖ ≤ C * (‖dπ‖ * ‖h‖) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul hB0 ((norm_applyL_le _).trans (dπ.le_opNorm h)) (norm_nonneg _) hC.le
    have hdBh : ‖dB h‖ ≤ C ^ 3 * ‖h‖ :=
      (dB.le_opNorm h).trans (mul_le_mul_of_nonneg_right hdB (norm_nonneg _))
    have e2 : ‖(dB h).comp (applyL (piV H Ψ 0))‖ ≤ C ^ 3 * ‖h‖ * ‖piV H Ψ 0‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul hdBh (norm_applyL_le _) (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg h, norm_nonneg (piV H Ψ 0), norm_nonneg dπ]

lemma xq_data (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : ℝ) (hC : 0 < C)
    (Ψ : ℂ × ℂ → V 1) (hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0))
    (hb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) (hy₀ : Ψ (0, 0) ≠ 0) :
    ∃ dx : ℂ →L[ℝ] V 1, HasFDerivAt (xq H Ψ) dx 0 ∧
      ‖dx‖ ≤ ‖fderiv ℝ (proj H) (Ψ (0, 0))‖ * C := by
  have hΨd : DifferentiableAt ℝ Ψ (0, 0) := hΨ2.differentiableAt (by norm_num)
  have hι : HasFDerivAt (fun q : ℂ => ((q, 0) : ℂ × ℂ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) 0 :=
    hasFDerivAt_prodMk_left _ _
  have hy : HasFDerivAt (fun q : ℂ => Ψ (q, 0))
      ((fderiv ℝ Ψ (0, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) 0 :=
    HasFDerivAt.comp (0 : ℂ) (g := Ψ) (f := fun q : ℂ => ((q, 0) : ℂ × ℂ)) hΨd.hasFDerivAt hι
  have hprojd : DifferentiableAt ℝ (proj H) (Ψ (0, 0)) :=
    (contDiffAt_aCoord_proj H hH _ hy₀).2.differentiableAt (by simp)
  have hD₀C : ‖fderiv ℝ Ψ (0, 0)‖ ≤ C := by
    have := hb 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  refine ⟨_, HasFDerivAt.comp (0 : ℂ) (g := proj H) (f := fun q : ℂ => Ψ (q, 0))
    hprojd.hasFDerivAt hy, ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ Ψ (0, 0)‖ * ‖ContinuousLinearMap.inl ℝ ℂ ℂ‖ ≤ C * 1 :=
        mul_le_mul hD₀C (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _) hC.le
    _ = C := mul_one C

lemma g_eventuallyEq (H : V 1 → ℝ) (J J' : V 1 → V 1 →L[ℝ] V 1) (Ψ : ℂ × ℂ → V 1)
    (hdef : ∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H J') (q, 0, 0) = 0) :
    (fun q : ℂ => graphDbarPoint Ψ (Jtilde H J) (q, 0, 0)) =ᶠ[𝓝 0]
      fun q => beta H Ψ q ((fun x => J x - J' x) (xq H Ψ q)) := by
  filter_upwards [hdef] with q hq
  rw [graphDbarPoint_jtilde_zero_eq_add H J J' Ψ q 0, hq, zero_add]
  rfl

end DECG

end

end FiniteEnergyPlane

/-!
# G bd3cc5ca: the zero-section jet is controlled by the contact-plane part
-/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace DECG

/-- Per chart: the zero jet is one linear map applied to the `1`-jet of `J - J'` at `proj Ψ(0, 0)`,
and that linear map is controlled by the contact-plane part. -/
lemma key (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : ℝ) (hC : 0 < C)
    (J' : V 1 → V 1 →L[ℝ] V 1) (Ψ : ℂ × ℂ → V 1) (hΨ2 : ContDiffAt ℝ 2 Ψ (0, 0))
    (hb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) (hlow : C⁻¹ ≤ ‖Ψ (0, 0)‖)
    (hinj : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖)
    (hdef : ∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H J') (q, 0, 0) = 0)
    (hJ' : DifferentiableAt ℝ J' (xq H Ψ 0)) :
    ∃ T : EJ →L[ℝ] OJ,
      ‖T‖ ≤ (C + C ^ 3 + C ^ 2 * ‖fderiv ℝ (proj H) (Ψ (0, 0))‖) *
        (‖piV H Ψ 0‖ + ‖fderiv ℝ (piV H Ψ) 0‖) ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, DifferentiableAt ℝ J (xq H Ψ 0) →
        graphDbarJet Ψ (Jtilde H J) ∅ 0 0 0 0 =
          T (J (xq H Ψ 0) - J' (xq H Ψ 0), fderiv ℝ J (xq H Ψ 0) - fderiv ℝ J' (xq H Ψ 0)) := by
  have hy₀ : Ψ (0, 0) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (inv_pos.2 hC) hlow)
  obtain ⟨dβ, hβ, hβ0, hdβ⟩ := beta_data H hH C hC Ψ hΨ2 hb hy₀ hinj
  obtain ⟨dx, hx, hdx⟩ := xq_data H hH C hC Ψ hΨ2 hb hy₀
  obtain ⟨e, he, -⟩ := chart_equiv C hC Ψ hinj
  refine ⟨jetT (beta H Ψ 0) dβ dx, ?_, ?_⟩
  · refine (norm_jetT_le _ _ _).trans ?_
    set P := ‖piV H Ψ 0‖
    set Q := ‖fderiv ℝ (piV H Ψ) 0‖
    set Np := ‖fderiv ℝ (proj H) (Ψ (0, 0))‖
    have hP : 0 ≤ P := norm_nonneg _
    have hQ : 0 ≤ Q := norm_nonneg _
    have hNp : 0 ≤ Np := norm_nonneg _
    have e3 : ‖beta H Ψ 0‖ * ‖dx‖ ≤ (C * P) * (Np * C) :=
      mul_le_mul hβ0 hdx (norm_nonneg _) (by positivity)
    have hK : 0 ≤ (C ^ 3 + C ^ 2 * Np) * Q := by positivity
    have hK2 : 0 ≤ C * Q := by positivity
    nlinarith
  · intro J hJ
    have hJt : DifferentiableAt ℝ (Jtilde H J) (Ψ (0, 0)) :=
      differentiableAt_jtilde H hH J _ hy₀ hJ
    have hG := differentiableAt_graphDbarPoint Ψ _ 0 0 0 hΨ2 ⟨e, he.symm⟩ hJt
    rw [graphDbarJet_empty_zero_eq Ψ _ 0 0 hG]
    have hg := g_eventuallyEq H J J' Ψ hdef
    have h0 : graphDbarPoint Ψ (Jtilde H J) (0, 0, 0) =
        beta H Ψ 0 ((fun x => J x - J' x) (xq H Ψ 0)) := hg.eq_of_nhds
    have hfd := fderiv_jet (beta H Ψ) dβ hβ (xq H Ψ) dx hx (fun x => J x - J' x) (hJ.sub hJ')
    rw [h0, hg.fderiv_eq, hfd]
    have hA : fderiv ℝ (fun x => J x - J' x) (xq H Ψ 0) =
        fderiv ℝ J (xq H Ψ 0) - fderiv ℝ J' (xq H Ψ 0) := fderiv_sub hJ hJ'
    erw [hA]
    rfl

theorem main_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (C : ℝ) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ Ψ : ℂ × ℂ → V 1, ContDiffAt ℝ 2 Ψ (0, 0) →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) → C⁻¹ ≤ ‖Ψ (0, 0)‖ →
      (∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) →
      (∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0) = 0) →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖ ≤
          M * (‖(fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖ +
            ‖fderiv ℝ (fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖) := by
  by_cases hC : 0 < C
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro Ψ _ _ _ hinj
    exfalso
    have h1 := hinj (1, 0)
    have hn : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    rw [hn] at h1
    have := norm_nonneg (fderiv ℝ Ψ (0, 0) (1, 0))
    nlinarith
  obtain ⟨N, hN⟩ := exists_bound_norm_fderiv_proj H hH C⁻¹ C (inv_pos.2 hC)
  set f : V 1 × Λ → EJ := fun w =>
    (J w.2 w.1 - J p₀ w.1, fderiv ℝ (J w.2) w.1 - fderiv ℝ (J p₀) w.1) with hf_def
  have hf : ContDiff ℝ 2 f := by
    have h32 : (2 : WithTop ℕ∞) + 1 ≤ ∞ := by exact WithTop.coe_le_coe.2 le_top
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by exact WithTop.coe_le_coe.2 le_top
    have c1 : ContDiff ℝ 2 (fun w : V 1 × Λ => J w.2 w.1) :=
      (hsmooth.comp (contDiff_snd.prodMk contDiff_fst)).of_le h2
    have c2 : ContDiff ℝ 2 (fun w : V 1 × Λ => J p₀ w.1) :=
      (hsmooth.comp (contDiff_const.prodMk contDiff_fst)).of_le h2
    have c3 : ContDiff ℝ 2 (fun w : V 1 × Λ => fderiv ℝ (J w.2) w.1) :=
      ContDiff.fderiv (m := ∞) (f := fun (w : V 1 × Λ) (y : V 1) => J w.2 y)
        (g := fun w => w.1) (hsmooth.comp ((contDiff_fst.snd).prodMk contDiff_snd))
        contDiff_fst h32
    have c4 : ContDiff ℝ 2 (fun w : V 1 × Λ => fderiv ℝ (J p₀) w.1) :=
      ContDiff.fderiv (m := ∞) (f := fun (_ : V 1 × Λ) (y : V 1) => J p₀ y)
        (g := fun w => w.1) (hsmooth.comp (contDiff_const.prodMk contDiff_snd))
        contDiff_fst h32
    exact (c1.sub c2).prodMk (c3.sub c4)
  obtain ⟨δ, hδ, M₁, hM₁⟩ := DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact
    (Z := V 1) (E := Λ) (G := EJ) univ isOpen_univ 2 f hf.contDiffOn (energySurface H)
    (isCompact_energySurface H hH) p₀ (fun _ _ => mem_univ _)
  set K := C + C ^ 3 + C ^ 2 * max N 0 with hK
  refine ⟨δ, hδ, K * max M₁ 0, ?_⟩
  intro Ψ hΨ2 hb hlow hinj hdef p hp k hk
  have hy₀ : Ψ (0, 0) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (inv_pos.2 hC) hlow)
  have hy₀C : ‖Ψ (0, 0)‖ ≤ C := by simpa using hb 0 (by norm_num)
  have hx₀ : xq H Ψ 0 ∈ energySurface H := proj_mem_energySurface H hH _ hy₀
  have hJd : ∀ q : Λ, DifferentiableAt ℝ (J q) (xq H Ψ 0) := fun q =>
    ((hsmooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  obtain ⟨T, hT, hjet⟩ := key H hH C hC (J p₀) Ψ hΨ2 hb hlow hinj hdef (hJd p₀)
  have hfun : (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) =
      T ∘ (fun p => f (xq H Ψ 0, p)) := funext fun p => hjet (J p) (hJd p)
  rw [hfun]
  have hfp : ContDiffAt ℝ 2 (fun p => f (xq H Ψ 0, p)) p :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  refine (T.norm_iteratedFDeriv_comp_left hfp (by exact_mod_cast hk)).trans ?_
  have h1 := hM₁ (xq H Ψ 0) hx₀ p hp k hk
  have hNp : ‖fderiv ℝ (proj H) (Ψ (0, 0))‖ ≤ max N 0 :=
    (hN _ hlow hy₀C).trans (le_max_left _ _)
  have hT' : ‖T‖ ≤ K * (‖piV H Ψ 0‖ + ‖fderiv ℝ (piV H Ψ) 0‖) := by
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hK]
    gcongr
  change ‖T‖ * _ ≤ K * max M₁ 0 * (‖piV H Ψ 0‖ + ‖fderiv ℝ (piV H Ψ) 0‖)
  calc ‖T‖ * ‖iteratedFDeriv ℝ k (fun p => f (xq H Ψ 0, p)) p‖
      ≤ (K * (‖piV H Ψ 0‖ + ‖fderiv ℝ (piV H Ψ) 0‖)) * max M₁ 0 :=
        mul_le_mul hT' (h1.trans (le_max_left _ _)) (norm_nonneg _) ((norm_nonneg _).trans hT')
    _ = K * max M₁ 0 * (‖piV H Ψ 0‖ + ‖fderiv ℝ (piV H Ψ) 0‖) := by ring

end DECG

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (C : ℝ) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ Ψ : ℂ × ℂ → V 1, ContDiffAt ℝ 2 Ψ (0, 0) →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) → C⁻¹ ≤ ‖Ψ (0, 0)‖ →
      (∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) →
      (∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0) = 0) →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖ ≤
          M * (‖(fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖ +
            ‖fderiv ℝ (fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖) :=
  FiniteEnergyPlane.DECG.main_aux H hH J hsmooth p₀ C
