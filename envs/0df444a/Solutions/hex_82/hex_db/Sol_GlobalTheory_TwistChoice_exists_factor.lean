-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:42.073308+00:00
-- url     : https://prove2.me/submissions/d5c71025-339d-4c47-b40c-917eefcc2c00

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDeterminaStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (M : ℕ) {Q : Finset (PlE D.host)}
    (hQ : ∀ v ∈ Q, v ∉ X.S0 i) :
    ∃ f : X.RCG i Q →* Multiplicative (DelQM D.host (X.l i) Q M), f.comp (X.art i Q) = Y.delU i Q M := by
  have hl : (X.l i).Prime := (X.lPrime i).out
  haveI : NeZero (X.l i ^ M) := ⟨pow_ne_zero _ hl.ne_zero⟩
  refine X.art_univ i Q (fun v hv h => hQ v hv (X.twistExcludedPlaces_contains_residueChar i h)) _ (fun x => ⟨M, ?_⟩) _ (Y.delU_open i Q M)
    (Y.delU_anti i Q M) (Y.delU_unr i Q M)
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext v
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
end GlobalTheory.TwistChoice
