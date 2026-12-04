-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.bijective_underPl_pullPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:47.747081+00:00
-- url     : https://prove2.me/submissions/88087a34-e96c-4140-a3f0-d2aa2f186dfe

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_22.hex_59.Thm_Formalism_MainNotions_Gaps_LevGap_pullPl_mul
import Theorems.hex_4a.hex_5e.Thm_Formalism_MainNotions_Gaps_LevGap_exists_pullPl_eq
import Theorems.hex_ff.hex_08.Thm_Formalism_MainNotions_Gaps_LevGap_pullPl_injective
import Theorems.hex_b0.hex_68.Thm_Formalism_MainNotions_Gaps_LevGap_exists_underPl_eq
import Theorems.hex_7e.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_underPl_pullPl_conj
import Theorems.hex_a8.hex_35.Thm_Formalism_MainNotions_Gaps_LevGap_eq_or_eq_conj_of_underPl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] (F : Subfield E) [NumberField F]
variable {F} (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)
include hF hc
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution [IsGalois ℚ E] (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E)
    {ι : Type} (s : ι → (E ≃ₐ[ℚ] E)) (hinj : Function.Injective s) (h1 : ∀ i j, s j ≠ s i * c)
    (h2 : ∀ ρ, (∃ i, s i = ρ) ∨ ∃ i, s i = ρ * c)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    Function.Bijective (fun i : ι => (⟨underPl F (pullPl (s i) w),
      (natCast_mem_underPl F _ p).2 ((natCast_mem_pullPl _ w p).2 hw)⟩ :
        {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal})) := by
  have hfree := pullPl_injective p hp hs w hw
  constructor
  · intro i j hij
    have hij' : underPl F (pullPl (s i) w) = underPl F (pullPl (s j) w) := congrArg Subtype.val hij
    rcases eq_or_eq_conj_of_underPl_eq c hF hc _ _ hij' with h | h
    · exact (hinj (hfree h)).symm
    · rw [← pullPl_mul] at h
      exact absurd (hfree h) (h1 i j)
  · rintro ⟨v, hv⟩
    obtain ⟨w', rfl⟩ := exists_underPl_eq F v
    have hw' : (p : 𝓞 E) ∈ w'.asIdeal := (natCast_mem_underPl F w' p).1 hv
    obtain ⟨ρ, rfl⟩ := exists_pullPl_eq p hp w w' hw hw'
    rcases h2 ρ with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Subtype.ext (by show underPl F (pullPl (s i) w) = _; rw [hi])⟩
    · refine ⟨i, Subtype.ext ?_⟩
      show underPl F (pullPl (s i) w) = _
      rw [hi, pullPl_mul, underPl_pullPl_conj c hF]
end Formalism.MainNotions.Gaps.LevGap
