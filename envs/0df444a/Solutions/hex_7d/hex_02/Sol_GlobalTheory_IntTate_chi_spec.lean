-- Prove2me | solution 1 for GlobalTheory.IntTate.chi_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:26.73003+00:00
-- url     : https://prove2.me/submissions/4fb771e8-efc3-4431-af4f-72e102ec1a94

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (σ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l) (n : ℕ) (t : PadicAlgCl l) (ht : t ^ l ^ n = 1) :
    σ t = t ^ (PadicInt.toZModPow n (chi W σ)).val := by
  have : NeZero ((l : ℕ) : PadicAlgCl l) := ⟨Nat.cast_ne_zero.mpr hl.out.ne_zero⟩
  exact cyclotomicCharacter.spec l (MulSemiringAction.toRingAut _ (PadicAlgCl l) σ) t ht
end GlobalTheory.IntTate
