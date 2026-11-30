-- Prove2me | solution 1 for GlobalTheory.CMVal.IdealIdele.mem_nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:59:23.130132+00:00
-- url     : https://prove2.me/submissions/c1bacd8e-d23d-468a-893f-33358d450c45

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.IdealIdele
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (h : w.asIdeal ∣ I) :
    w.asIdeal ∈ normalizedFactors I :=
  (mem_normalizedFactors_iff hI).2 ⟨w.prime, h⟩
end GlobalTheory.CMVal.IdealIdele
