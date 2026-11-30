-- Prove2me | solution 1 for GlobalTheory.ZJ.OmTest.associated_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:13:27.987873+00:00
-- url     : https://prove2.me/submissions/abbe6df0-00a9-4786-854a-8ae9c7eba16e

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_57.hex_19.Thm_GlobalTheory_ZJ_OmTest_mulN_comm
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_ZJ_OmTest_gs_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
variable {C : Core} (T : C.Theta) {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y) (E : T.Ext τ)
namespace GlobalTheory.ZJ.OmTest
theorem _root_.solution (z : (pullback τ.H.hom (Out.jK τ.V) :)) (i : T.O₁.ι) (k : E.L.L.ι)
    (hi : τ.f (pullback.fst τ.H.hom (Out.jK τ.V) z) ∈ T.O₁.U i)
    (hk : (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left (pullback.fst τ.H.hom (Out.jK τ.V) z) ∈ E.L.L.U k) :
    Associated (gs (pullback.fst τ.H.hom (Out.jK τ.V) ≫ τ.f) z _ (T.s.f i))
      (gs (pullback.fst τ.H.hom (Out.jK τ.V) ≫ (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left) z _ (E.θ.f k)) := by
  let N : pullback τ.H.hom (Out.jK τ.V) ⟶ pullback τ.H.hom (Out.jK τ.V) :=
    (ReciprocityTheory.ChartRestriction.G.Semi.mulN ((Over.pullback (Out.jK τ.V)).obj τ.H) T.m).left
  have e₁ : N ≫ τ.φ = τ.φ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.mulN C.A T.m).left := mulN_comm τ.φ_cart T.m
  have e₂ : N ≫ pullback.fst τ.H.hom (Out.jK τ.V) =
      pullback.fst τ.H.hom (Out.jK τ.V) ≫ (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left :=
    mulN_comm (isGrpPullback_pullback τ.H (Out.jK τ.V)) T.m
  obtain ⟨l, hl⟩ := exists_chart T.L.isLB ((ReciprocityTheory.ChartRestriction.G.Semi.mulN C.A T.m).left (τ.φ z))
  have hi' : C.a (τ.φ z) ∈ T.O₁.U i := (congrArg (fun g => g z ∈ T.O₁.U i) τ.φ_f).mpr hi
  have hk' : pullback.fst τ.H.hom (Out.jK τ.V) (N z) ∈ E.L.L.U k := (congrArg (fun g => g z ∈ E.L.L.U k) e₂).mpr hk
  have hl' : τ.φ (N z) ∈ T.L.L.U l := (congrArg (fun g => g z ∈ T.L.L.U l) e₁).mpr hl
  have u₁ : IsUnit (gs (𝟙 _) (τ.φ z) _ (T.w.s (fun _ => i, fun _ => l)).val) := by
    refine (gs_unit (𝟙 _) (τ.φ z) _ ?_ _).symm ▸ Units.isUnit _
    exact And.intro (mem_pull.2 hi') (mem_pull.2 hl)
  have u₂ : IsUnit (gs (𝟙 _) (N z) _ (E.w.s (fun _ => k, fun _ => l)).val) := by
    refine (gs_unit (𝟙 _) (N z) _ ?_ _).symm ▸ Units.isUnit _
    exact And.intro (mem_pull.2 hk') (mem_pull.2 hl')
  rw [← τ.φ_f, ← e₂, gs_comp τ.φ C.a z _ hi', gs_comp N _ z _ hk', T.w_sec _ i l hi' hl, E.θ_eq _ k l hk' hl',
    map_mul, map_mul, ← gs_comp τ.φ _ z _ hl, ← gs_comp N _ z _ hl', e₁]
  exact (associated_unit_mul_left _ _ (u₁.map _)).trans (associated_unit_mul_left _ _ (u₂.map _)).symm
end GlobalTheory.ZJ.OmTest
