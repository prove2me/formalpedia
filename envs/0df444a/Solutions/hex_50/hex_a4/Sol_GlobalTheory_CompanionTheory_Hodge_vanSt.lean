-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.vanSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:40.483093+00:00
-- url     : https://prove2.me/submissions/b2ba72ae-8475-4207-972e-443f8380b28e

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_ca.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularCurve
import Definitions.hex_0f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopologicalKrullDimLeOfSmooth
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_CompanionTheory_Hodge_subsingleton_coh_abelian
import Theorems.hex_73.hex_c7.Thm_GlobalTheory_CompanionTheory_Hodge_exact_of_subsingleton_Hs
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
set_option autoImplicit false
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge
namespace GlobalTheory.CompanionTheory.Hodge
theorem _root_.solution (hCx : CxSt) (hCmp : CmpSt) : VanSt := by
  intro R _ A _ g hA hg hR P _ _ S n hn
  letI := hR.toField
  have hsep : IsSeparated A.hom := by
    have := hA.proper
    infer_instance
  obtain ⟨e⟩ := (hCmp R A.left A.hom hsep P S).2 n
  have hs : Subsingleton (GlobalTheory.coh (GlobalTheory.structureModule A.left) (n + 1)) :=
    subsingleton_coh_abelian R A g (n + 1) hA hg (Nat.lt_succ_of_le hn)
  exact exact_of_subsingleton_Hs _ n ((hCx R _ (OSys A.hom S)).1 n) e.toEquiv.subsingleton
end GlobalTheory.CompanionTheory.Hodge
