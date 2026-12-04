-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.cc_subst0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:11:21.09775+00:00
-- url     : https://prove2.me/submissions/5bcb3b89-f6de-4de0-8099-4ebc13ccde75

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {σ τ : Type}
namespace GlobalTheory.QLog.StepGen
theorem _root_.solution [Finite σ] {u : σ → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) :
    constantCoeff (subst u f) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hu) hu hf
end GlobalTheory.QLog.StepGen
