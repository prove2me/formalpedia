-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_geomDeg_eq_integral_3323d75bbb67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:14:00.343486+00:00
-- url     : https://prove2.me/submissions/aea7b5d4-a226-43fd-b0e9-7ec39be6070c

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Theorems.hex_9e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_lineLift_a20bd1e129b6
import Theorems.hex_7e.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_segre_3308d76581d8
import Theorems.hex_e3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014
import Theorems.hex_88.hex_43.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_injective_of_good_8a5c31d043de
import Theorems.hex_e1.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_exists_good_ae255cb99698
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_a3.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_congr_of_eventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
theorem _root_.solution (A : HermLine (PBlk 2)) :
    ∃ L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ),
      geomDeg (⊥ : Ideal (MRing (PBlk 2))) A 1 =
        ∫ y : Fin 1 → ℂ, maDensity (fun _ y' => Real.log (A.h (lineLift (L (Fin.cons 1 y'))))) y := by
  have hex := exists_good
  set Ψ := hex.choose with hΨdef
  have hΨ : IsGoodProj (⊥ : Ideal (MRing (PBlk 2))) Ψ := hex.choose_spec
  have hinj := injective_of_good hΨ
  have hrank : Module.finrank ℂ (((k : Unit) → PBlk 2 k) → ℂ) = Module.finrank ℂ (Fin (1 + 1) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  set E := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩ with hE
  set L := E.symm with hL
  have hΨL : ∀ v, Ψ (L v) = v := E.apply_symm_apply
  have hLΨ : ∀ w, L (Ψ w) = w := E.symm_apply_apply
  refine ⟨L, ?_⟩
  have hLdiff : Differentiable ℂ fun v => L v := (LinearMap.toContinuousLinearMap L.toLinearMap).differentiable
  have hcons : Differentiable ℂ fun y' : Fin 1 → ℂ => (Fin.cons 1 y' : Fin (1 + 1) → ℂ) := by
    rw [differentiable_pi]
    intro c
    refine Fin.cases ?_ (fun i => ?_) c
    · simp only [Fin.cons_zero]
      exact differentiable_const _
    · simp only [Fin.cons_succ]
      exact differentiable_apply i
  set γ0 : (Fin 1 → ℂ) → (Σ k : Unit, PBlk 2 k) → ℂ := fun y' => lineLift (L (Fin.cons 1 y')) with hγ0
  have hγ0d : ∀ y', DifferentiableAt ℂ γ0 y' := by
    intro y'
    rw [differentiableAt_pi]
    intro p
    exact ((differentiable_apply (fun _ => p.2)).comp (hLdiff.comp hcons)) y'
  have hγ0mem : ∀ y', γ0 y' ∈ mcPts (⊥ : Ideal (MRing (PBlk 2))) := by
    intro y'
    have hv : (Fin.cons 1 y' : Fin (1 + 1) → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    exact lineLift_mem ((L.map_ne_zero_iff).mpr hv)
  unfold geomDeg ptsIntegral
  rw [dif_pos hex]
  unfold ptsIntegralAt
  congr 1
  funext y
  have hfib : fibre (⊥ : Ideal (MRing (PBlk 2))) Ψ y = {L (Fin.cons 1 y)} := by
    ext w
    simp only [fibre, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, -, -, hw⟩
      rw [← hw, hLΨ]
    · rintro rfl
      exact ⟨γ0 y, hγ0mem y, segre_lineLift _, hΨL _⟩
  have hsheet : IsSheet (⊥ : Ideal (MRing (PBlk 2))) Ψ y (L (Fin.cons 1 y)) γ0 :=
    ⟨segre_lineLift _, Eventually.of_forall fun y' => ⟨hγ0d y', hγ0mem y', by rw [segre_lineLift, hΨL]⟩⟩
  rw [hfib, finsum_mem_singleton]
  unfold sheetDensity
  split_ifs with hγ
  · have hev : (fun y' => Real.log (A.h (hγ.choose y'))) =ᶠ[𝓝 y]
        fun y' => Real.log (A.h (lineLift (L (Fin.cons 1 y')))) := by
      filter_upwards [hγ.choose_spec.2] with y' hy'
      have hs : segre (hγ.choose y') = L (Fin.cons 1 y') := by
        rw [← hLΨ (segre (hγ.choose y')), hy'.2.2]
      rw [← hs, lineLift_segre]
    rw [one_mul]
    exact maDensity_congr_of_eventuallyEq fun _ => hev
  · exact absurd ⟨γ0, hsheet⟩ hγ
end GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
