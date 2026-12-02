-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiltIdem.lcIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:37:09.441749+00:00
-- url     : https://prove2.me/submissions/f3c83d16-6756-49c7-a9c0-e2379cdf65ff

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_31.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIdem
import Theorems.hex_4f.hex_1c.Thm_GlobalTheory_CompanionTheory_TiltIdem_exists_idem
import Theorems.hex_00.hex_ec.Thm_P2M_GlobalTheory_CompanionTheory_TiltIdem_sharp_zero__e566d269a540

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltIdem
variable {B R : Type} [CommRing B] [CommRing R]
namespace GlobalTheory.CompanionTheory.TiltIdem
theorem _root_.solution : CrystallineSemistableComparison.E.LcIdem := by
  intro l _ H A hA ι _ f
  let i : A.A →* A.Ug := (algebraMap A.U A.Ug : A.U →* A.Ug).comp A.sharp
  have h0 : i 0 = 0 := by
    change algebraMap A.U A.Ug (A.sharp 0) = 0
    rw [sharp_zero', map_zero]
  let f' : LocallyConstant (PrimeSpectrum A.Ug) ι := ⟨f, f.isLocallyConstant⟩
  exact exists_idem i h0 (H.idem A hA) f'
end GlobalTheory.CompanionTheory.TiltIdem
