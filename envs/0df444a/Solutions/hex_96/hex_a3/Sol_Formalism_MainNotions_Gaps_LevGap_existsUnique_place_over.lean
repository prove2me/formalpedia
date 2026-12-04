-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.existsUnique_place_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:15:13.337279+00:00
-- url     : https://prove2.me/submissions/4e958f61-b8f0-4744-bde9-b7ea59761c87

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_b0.hex_68.Thm_Formalism_MainNotions_Gaps_LevGap_exists_underPl_eq
import Theorems.hex_7e.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_underPl_pullPl_conj
import Theorems.hex_a8.hex_35.Thm_Formalism_MainNotions_Gaps_LevGap_eq_or_eq_conj_of_underPl_eq
import Theorems.hex_30.hex_74.Thm_Formalism_MainNotions_Gaps_LevGap_natCast_notMem_sq_of_split
import Theorems.hex_09.hex_f6.Thm_Formalism_MainNotions_Gaps_LevGap_mem_xor_of_norm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
variable {E : Type} [Field E] [NumberField E] {F : Subfield E} [NumberField F]
  (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)
include hF hc
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E)
    (pz : 𝓞 E) (hpz : (pz : E) * c (pz : E) = (p : E))
    (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃! w : HeightOneSpectrum (𝓞 E), underPl F w = v ∧ pz ∈ w.asIdeal := by
  obtain ⟨w0, rfl⟩ := exists_underPl_eq F v
  have hw0 : (p : 𝓞 E) ∈ w0.asIdeal := (natCast_mem_underPl F w0 p).1 hv
  have key : ∀ w : HeightOneSpectrum (𝓞 E), underPl F w = underPl F w0 → pz ∈ w.asIdeal →
      ∀ w' : HeightOneSpectrum (𝓞 E), underPl F w' = underPl F w0 ∧ pz ∈ w'.asIdeal → w' = w := by
    rintro w hw hpw w' ⟨hw', hpw'⟩
    have hwp : (p : 𝓞 E) ∈ w.asIdeal := by
      rw [← natCast_mem_underPl F w p, hw]; exact hv
    rcases eq_or_eq_conj_of_underPl_eq c hF hc w w' (hw.trans hw'.symm) with h | h
    · exact h
    · rcases mem_xor_of_norm c p pz hpz w hwp (natCast_notMem_sq_of_split p hp hs w hwp) with h1 | h1
      · exact absurd (h ▸ hpw') h1.2
      · exact absurd hpw h1.1
  rcases mem_xor_of_norm c p pz hpz w0 hw0 (natCast_notMem_sq_of_split p hp hs w0 hw0) with h1 | h1
  · exact ⟨w0, ⟨rfl, h1.1⟩, key w0 rfl h1.1⟩
  · exact ⟨pullPl c w0, ⟨underPl_pullPl_conj c hF w0, h1.2⟩, key _ (underPl_pullPl_conj c hF w0) h1.2⟩
end Formalism.MainNotions.Gaps.LevGap
