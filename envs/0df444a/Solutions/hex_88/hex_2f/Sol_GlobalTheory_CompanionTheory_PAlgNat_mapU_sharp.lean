-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PAlgNat.mapU_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:55.237478+00:00
-- url     : https://prove2.me/submissions/4b08e74a-e812-4016-8aa0-491df0318ff9

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMaps
import Theorems.hex_1d.hex_f7.Thm_CrystallineSemistableComparison_PAlg_mapU_th
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PAlgNat
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.PAlgNat
theorem _root_.solution {A B : PAlg l} (f : A ⟶ B) (a : A.A) :
    mapU f (A.sharp a) = B.sharp (Hom.f f a) := by
  change mapU f (A.th (WittVector.teichmuller l a)) = B.th (WittVector.teichmuller l (Hom.f f a))
  rw [mapU_th, mapW, WittVector.map_teichmuller]
end GlobalTheory.CompanionTheory.PAlgNat
