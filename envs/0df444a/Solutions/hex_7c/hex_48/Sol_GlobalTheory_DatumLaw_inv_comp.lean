-- Prove2me | solution 1 for GlobalTheory.DatumLaw.inv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:44:22.413199+00:00
-- url     : https://prove2.me/submissions/cbe71373-6ec3-4ef6-8aaa-57d77e8b8291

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
theorem _root_.solution {a b : ℕ} (g : Sp E b ≃ₗ[E] Sp E b) (x : HomE E a b) :
    (g⁻¹ : Sp E b ≃ₗ[E] Sp E b).toLinearMap ∘ₗ (g.toLinearMap ∘ₗ x) = x :=
  LinearMap.ext fun v => g.symm_apply_apply (x v)
end GlobalTheory.DatumLaw
