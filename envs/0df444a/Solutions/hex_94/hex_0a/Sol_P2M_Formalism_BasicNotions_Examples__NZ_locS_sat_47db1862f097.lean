-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:26.674332+00:00
-- url     : https://prove2.me/submissions/33f19f38-80fa-4203-b0fa-fde32056a789

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (B : Submodule (𝓞 K) V) (s : 𝓞 K) (hs : s ∉ w.asIdeal) (x : V)
    (h : s • x ∈ locS w B) : x ∈ locS w B := by
  obtain ⟨t, ht, h1⟩ := h
  exact ⟨t * s, fun h => (w.isPrime.mem_or_mem h).elim ht hs, by rwa [mul_smul]⟩
end Formalism.BasicNotions.Examples₂.NZ
