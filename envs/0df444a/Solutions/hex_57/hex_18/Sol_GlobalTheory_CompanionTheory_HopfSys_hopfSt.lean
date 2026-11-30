-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfSys.hopfSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:16:32.302843+00:00
-- url     : https://prove2.me/submissions/78e47132-b8d2-450d-a2e2-5e49889c35bf

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Theorems.hex_73.hex_9c.Thm_GlobalTheory_CompanionTheory_HopfSys_pj_qiso
import Theorems.hex_01.hex_cc.Thm_GlobalTheory_CompanionTheory_HopfSys_primitive
import Theorems.hex_c2.hex_69.Thm_GlobalTheory_CompanionTheory_HopfSys_exists_unit_mem
import Theorems.hex_ca.hex_d8.Thm_GlobalTheory_CompanionTheory_HopfSys_counit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge Limits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfSys
namespace GlobalTheory.CompanionTheory.HopfSys
theorem _root_.solution : HtpySt → QCalcSt → FubiniSt → AffAcycSt → DescentSt → LowSt → AxOSt → HopfSt := by
  intro _ _ hF hA hD hL hX R _ A _ g hab hsm P _ _ S
  haveI := hab.proper
  haveI : IsSeparated A.hom := inferInstance
  refine ⟨(Pᵒᵖ × Pᵒᵖ) × Pᵒᵖ, inferInstance, GG A S, (pj A S).coef, mMap A S, pj_qiso A S hF hA,
    primitive A S (hX R A g hab hsm) (hL R _ _ _ _ (resSys A.hom S) (hD R A.left A.hom inferInstance P S)).1.2, fun hR ↦ ?_⟩
  obtain ⟨a₀, ha⟩ := exists_unit_mem A S hR
  exact ⟨op a₀, epsA ha, fun y w e ↦ counit ha y w e⟩
end GlobalTheory.CompanionTheory.HopfSys
