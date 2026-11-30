-- Prove2me | solution 1 for P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:05:49.536669+00:00
-- url     : https://prove2.me/submissions/3aab9695-2f57-47b8-8148-867908b927ca

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
import Theorems.hex_b7.hex_2b.Thm_GlobalTheory_NoInvPairing_eq_zero_of_noIntw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)
namespace GlobalTheory.NoInvPairing
theorem _root_.solution {T₀ : GrpData (p * r + q * s) (p * s + q * r)} {T₁ : GrpData p q}
    (F : FockData T₀ T₁ T₂) (hadm : AdmGK R.HK)
    (hno : ∀ (M : GKMod p q) (f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M.V R.HK.V),
      IsIntw F M R.HK f → f = 0)
    (b : Pairing p q R) (hb : IsInvPairing R b) : b = 0 :=
  eq_zero_of_noIntw R hadm (fun M f h1 h2 => hno M f ⟨h1, h2⟩) b hb
end GlobalTheory.NoInvPairing
