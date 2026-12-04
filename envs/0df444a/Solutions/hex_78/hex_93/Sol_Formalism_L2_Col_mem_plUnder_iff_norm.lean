-- Prove2me | solution 1 for Formalism.L2.Col.mem_plUnder_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:36.495306+00:00
-- url     : https://prove2.me/submissions/a5c2735f-eb19-46ad-8dc2-868b563a50b9

import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_DIV_exists_overPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E)
include hc
namespace Formalism.L2.Col
theorem _root_.solution {S : Finset (Pl E)} {ϖ : 𝓞 E} (hS : ∀ P : Pl E, P ∈ S ↔ ϖ ∈ P.asIdeal) (N : ℕ)
    (hN : ϖ * cO E ϖ = (N : 𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) : v ∈ plUnder F S ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  constructor
  · rintro ⟨P, hP, hv⟩
    rw [hv, Ideal.mem_comap, map_natCast, ← hN]
    exact Ideal.mul_mem_right _ _ ((hS P).1 hP)
  · intro hv
    obtain ⟨P, hP⟩ := Formalism.L2.DIV.exists_overPl (E := E) v
    have hP' : IsOver v P := hP
    have h1 : (N : 𝓞 E) ∈ P.asIdeal := by
      rw [hP, Ideal.mem_comap, map_natCast] at hv; exact hv
    rw [← hN] at h1
    rcases P.isPrime.mem_or_mem h1 with h | h
    · exact ⟨P, (hS P).2 h, hP'⟩
    · exact ⟨conjPrime₂ P, (hS _).2 ((mem_conjP P ϖ).2 h), hP'.conj hc⟩
end Formalism.L2.Col
