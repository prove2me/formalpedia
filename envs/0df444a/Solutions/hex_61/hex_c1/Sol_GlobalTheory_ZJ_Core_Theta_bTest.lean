-- Prove2me | solution 1 for GlobalTheory.ZJ.Core.Theta.bTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:41:23.760894+00:00
-- url     : https://prove2.me/submissions/d41f601f-1082-4e4a-857f-ef4199422bd1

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
import Theorems.hex_7d.hex_f5.Thm_GlobalTheory_ZJ_OmTest_mem_iff_special
import Theorems.hex_a5.hex_e5.Thm_GlobalTheory_ZJ_OmTest_surjective_mulN_test
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
open OmTest
namespace GlobalTheory.ZJ
namespace Core.Theta
theorem _root_.solution {C : Core} (L : C.Law) (T : C.Theta) : T.BTest L := by
  intro p _ y τ E x hx
  letI := L.grp
  have h := L.test p y τ
  have hN := surjective_mulN_test T τ
  have e := mulN_comm h T.m
  have w := Over.w (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m)
  have w' := Over.w (ReciprocityTheory.ChartRestriction.G.Semi.mulN C.GG T.m)
  have sq : IsPullback τ.f (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left (ReciprocityTheory.ChartRestriction.G.Semi.mulN C.GG T.m).left τ.f :=
    IsPullback.of_bot (by rw [w, w']; exact h.1) e.symm h.1
  have sp : ∀ x', (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left x' = x → τ.H.hom x' = IsLocalRing.closedPoint τ.V :=
    fun x' h' => (congrArg (fun g => g x') w).symm.trans ((congrArg τ.H.hom h').trans hx)
  constructor
  · rintro ⟨g, hg, eg⟩
    obtain ⟨x', e₁, e₂⟩ := Scheme.exists_preimage_of_isPullback sq g x eg
    rw [← e₂]
    exact (mem_iff_special T τ E h.1 hN x' (sp x' e₂)).1 (e₁ ▸ hg)
  · intro hθ
    obtain ⟨x', e₂⟩ := hN x
    refine ⟨τ.f x', (mem_iff_special T τ E h.1 hN x' (sp x' e₂)).2 (e₂ ▸ hθ), ?_⟩
    exact (congrArg (fun g => g x') e).symm.trans (congrArg τ.f e₂)
end Core.Theta
end GlobalTheory.ZJ
