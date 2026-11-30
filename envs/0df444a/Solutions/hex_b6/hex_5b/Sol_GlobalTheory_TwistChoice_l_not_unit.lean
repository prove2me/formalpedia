-- Prove2me | solution 1 for GlobalTheory.TwistChoice.l_not_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:57:49.029077+00:00
-- url     : https://prove2.me/submissions/9d3cc8d4-5893-43fd-9d85-e05dc8ab4624

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDeterminaStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
import Theorems.hex_c3.hex_ad.Thm_GlobalTheory_TwistChoice_isLocalHom_Ok
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (i : X.Tw) (k : ℕ) : ¬ IsUnit ((X.l i : ℕ) : X.Ok i k) ∧ ¬ IsUnit ((X.l i : ℕ) : X.O i) ∧
    ¬ IsUnit ((X.l i : ℕ) : X.O0 i) := by
  have h2 : ¬ IsUnit ((X.l i : ℕ) : X.O i) := X.O_l i
  haveI := isLocalHom_Ok i k
  refine ⟨fun h => h2 (isUnit_of_map_unit (algebraMap (X.O i) (X.Ok i k)) _ (by rwa [map_natCast])), h2,
    fun h => h2 ?_⟩
  rw [← map_natCast (algebraMap (X.O0 i) (X.O i))]
  exact h.map _
end GlobalTheory.TwistChoice
