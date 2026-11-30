-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.hw_antiOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:49:23.204501+00:00
-- url     : https://prove2.me/submissions/c3569520-2020-45d7-99fb-a50b495e42bf

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Theorems.hex_8d.hex_0e.Thm_GlobalTheory_WeylTensorSubst_antiOf_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylTensorSubst
namespace GlobalTheory.WeylTensorSubst
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ} (ν : Fin n → ℕ) :
    Formalism.GradedWeylDivisibility.hw R le_rfl (antiOf ν) = Formalism.GradedWeylDivisibility.hw R le_rfl ν := by
  unfold Formalism.GradedWeylDivisibility.hw
  refine Finset.prod_congr rfl fun s _ => ?_
  have := antiOf_eq ν s
  unfold drop at this
  congr 1
  omega
end GlobalTheory.WeylTensorSubst
