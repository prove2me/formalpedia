-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_exists_pow_val_9fbaa5bdb813
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:38:55.548082+00:00
-- url     : https://prove2.me/submissions/d6ae4131-e75a-47a0-8cc3-88e1908bee87

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (b : 𝓞 K) (hb : b ≠ 0) :
    ∃ m : ℕ, ∀ a ∈ v.asIdeal ^ m, v.valuation K (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) ≤ 1 := by
  refine ⟨(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b} : Ideal (𝓞 K))).factors, fun a ha => ?_⟩
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
  have h0 : 0 < v.intValuation b := by
    rw [v.intValuation_if_neg hb]; exact WithZero.exp_pos
  rw [div_le_one₀ h0, v.intValuation_if_neg hb]
  exact (v.intValuation_le_pow_iff_mem a _).mpr ha
end Formalism.BasicNotions.Examples₂.NZ
