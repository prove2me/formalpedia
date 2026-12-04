-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.Ov.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:31:17.870821+00:00
-- url     : https://prove2.me/submissions/2830cb53-eb42-4378-ba22-0b3cd9c87e01

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
omit [NumberField E] [IsFractionRing O Kf]
namespace GlobalTheory.GO.PlWitt
namespace Ov
theorem _root_.solution {ψ : E →+* Kf} {Q Q' : HeightOneSpectrum (𝓞 E)} (h : Ov O ψ Q) (h' : Ov O ψ Q') : Q = Q' :=
  HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)
end Ov
end GlobalTheory.GO.PlWitt
