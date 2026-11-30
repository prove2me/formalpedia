-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.weyl_eq_antiOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:07.388701+00:00
-- url     : https://prove2.me/submissions/8ce2d7c7-f2ce-4186-b5e0-259c7fed7a17

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Theorems.hex_5a.hex_f5.Thm_GlobalTheory_WeylTensorSubst_hw_antiOf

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
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) (ν : Fin N → ℕ) :
    WeylLatticeDuality.weyl R N N le_rfl ν = Formalism.GradedWeylDivisibility.weyl R N N le_rfl (antiOf ν) := by
  show Formalism.GradedWeylDivisibility.weyl R N N le_rfl ν = _
  unfold Formalism.GradedWeylDivisibility.weyl
  rw [hw_antiOf]
end GlobalTheory.WeylTensorSubst
