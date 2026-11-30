-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.host_bar_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:47.874302+00:00
-- url     : https://prove2.me/submissions/9684425e-336d-4659-9211-dac2df4d5d49

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (H : Host E) : H.bar H.rt = -H.rt := by
  have h1 : H.bar H.rt ^ 2 = H.rt ^ 2 := by
    rw [← map_pow, H.rt_sq, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e
  · exfalso
    have e' : IsCMField.complexConj E (H.rt : E) = H.rt := by rw [← H.bar_eq, e]
    obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have c := IsCMField.complexEmbedding_complexConj E φ (H.rt : E)
    rw [e'] at c
    have r : φ (H.rt : E) ^ 2 = -(H.d : ℂ) := by
      have := congrArg (fun z : 𝓞 E => φ (z : E)) H.rt_sq
      simpa using this
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 c.symm
    rw [hx] at r
    have r' : x ^ 2 = -(H.d : ℝ) := by exact_mod_cast r
    have : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
    nlinarith [sq_nonneg x]
  · exact e
end GlobalTheory.NormSurjMod
