-- Prove2me | solution 1 for GlobalTheory.AbsNormAdicBounds.norm_absNorm_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:49.922961+00:00
-- url     : https://prove2.me/submissions/d92b8419-1634-418c-a4e1-ecfb8abd1565

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.AbsNormAdicBounds
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.AbsNormAdicBounds
theorem _root_.solution :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F)‖ < 1 := by
  have h := (NumberField.FinitePlace.norm_lt_one_iff_mem F v
    ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F)).2 (Ideal.absNorm_mem v.asIdeal)
  rwa [map_natCast, map_natCast] at h
end GlobalTheory.AbsNormAdicBounds
