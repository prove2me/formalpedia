-- Prove2me | solution 1 for GlobalTheory.DatumLaw.comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:08:00.011748+00:00
-- url     : https://prove2.me/submissions/47f16f01-defc-4705-a7f9-9478548b3ce2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [NumberField E] [StarRing E]
namespace GlobalTheory.DatumLaw
theorem _root_.solution {a b : ℕ} (g : Sp E a ≃ₗ[E] Sp E a) (x : HomE E a b) :
    (x ∘ₗ g.toLinearMap) ∘ₗ (g⁻¹ : Sp E a ≃ₗ[E] Sp E a).toLinearMap = x :=
  LinearMap.ext fun v => congrArg x (g.apply_symm_apply v)
end GlobalTheory.DatumLaw
