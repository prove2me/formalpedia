-- Prove2me | solution 1 for GlobalTheory.QuotientNorm.exists_lb_of_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:36.606903+00:00
-- url     : https://prove2.me/submissions/ee0fbb63-400e-4f98-a7cf-73fc09804541

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulApplyEqOfEqOnInvariants
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory GlobalTheory.QuotientNorm
open TopologicalSpace
namespace GlobalTheory.QuotientNorm
theorem _root_.solution {Y : Scheme.{0}} {K : Type} (V : K → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (a : ∀ i, K → Γ(Y, V i)) (h₁ : ∀ i, a i i = 1) (hle : ∀ i j, Y.basicOpen (a i j) ≤ V j)
    (hc : ∀ i j k, resG Y (inf_le_left : V i ⊓ V j ≤ V i) (a i k) =
      resG Y (inf_le_left : V i ⊓ V j ≤ V i) (a i j) * resG Y (inf_le_right : V i ⊓ V j ≤ V j) (a j k)) :
    ∃ (L : LB Y) (σ : K → LB.Sec L), L.IsLB ∧ ∀ j, Out.nonzeroLocus (σ j) = V j := by
  have hu (i j) : IsUnit (resG Y (inf_le_left : V i ⊓ V j ≤ V i) (a i j)) :=
    IsUnit.of_mul_eq_one _ ((hc i j i).symm.trans (by rw [h₁, map_one]))
  have hg (i j) (y : Y) (hy : y ∈ V i ⊓ V j) :
      gs (𝟙 Y) y (V i ⊓ V j) (hu i j).unit.val = gs (𝟙 Y) y (V i) (a i j) := gs_res _ y _ hy _
  have hc' (i j k) (y : Y) (hy : y ∈ V i ⊓ V j) :
      gs (𝟙 Y) y (V i) (a i k) = gs (𝟙 Y) y (V i) (a i j) * gs (𝟙 Y) y (V j) (a j k) := by
    have e := congrArg (gs (𝟙 Y) y _) (hc i j k)
    rwa [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy] at e
  refine ⟨⟨K, V, fun i j => (hu i j).unit⟩, fun k => ⟨fun i => a i k, fun i j => hc i j k⟩,
    ⟨hV, fun i => Units.ext (fn_ext fun y hy => ?_), fun i j k => Units.ext (fn_ext fun y hy => ?_)⟩, fun j => ?_⟩
  · exact (gs_res (𝟙 Y) y (le_inf le_rfl le_rfl) hy _).trans ((hg i i y ⟨hy, hy⟩).trans (by rw [h₁]; rfl))
  · refine (gs_mul (𝟙 Y) y _ hy _ _).trans ?_
    refine (congrArg₂ (· * ·) ((gs_res (𝟙 Y) y inf_le_left hy _).trans (hg i j y hy.1))
      ((gs_res (𝟙 Y) y (le_inf (inf_le_left.trans inf_le_right) inf_le_right) hy _).trans
        (hg j k y ⟨hy.1.2, hy.2⟩))).trans ((hc' i j k y hy.1).symm.trans ?_)
    exact ((gs_res (𝟙 Y) y (le_inf (inf_le_left.trans inf_le_left) inf_le_right) hy _).trans
      (hg i k y ⟨hy.1.1, hy.2⟩)).symm
  · refine le_antisymm (iSup_le fun i => hle i j) (le_trans ?_ (basicOpen_le_nonzeroLocus _ j))
    exact (Y.basicOpen_of_isUnit (f := a j j) (h₁ j ▸ isUnit_one)).ge
end GlobalTheory.QuotientNorm
