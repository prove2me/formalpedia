-- Prove2me | solution 1 for Formalism.L2.Col.norm_divs_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:45.169443+00:00
-- url     : https://prove2.me/submissions/470452bf-fc78-49ee-ad57-55f6163b55dd

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_0a.hex_22.Thm_Formalism_L2_Col_divs_of_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (X : Fields)
namespace Formalism.L2.Col
theorem _root_.solution (hrank : Module.finrank ℚ X.E = 2) {π : 𝓞 X.E} {p : ℕ} (hp : p.Prime)
    (h : π * X.conjO π = (p : 𝓞 X.E)) (Q : HeightOneSpectrum (𝓞 X.E)) (hQ : Q ∈ divs π) :
    Ideal.absNorm Q.asIdeal = p := by
  obtain ⟨P, hP, hN⟩ := divs_of_norm X hrank hp h
  rw [hP, Finset.mem_singleton] at hQ
  rw [hQ, hN]
end Formalism.L2.Col
