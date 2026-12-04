-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.exists_pullPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:32.288384+00:00
-- url     : https://prove2.me/submissions/c9164082-96f8-4e42-9e5f-f73f5cb276f2

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_7f.hex_11.Thm_Formalism_MainNotions_Gaps_LevGap_liesOver_of_natCast_mem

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
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution [IsGalois ℚ E] (p : ℕ) (hp : p.Prime) (w w' : HeightOneSpectrum (𝓞 E))
    (hw : (p : 𝓞 E) ∈ w.asIdeal) (hw' : (p : 𝓞 E) ∈ w'.asIdeal) :
    ∃ σ : E ≃ₐ[ℚ] E, pullPl σ w = w' := by
  have : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ E
  have h1 := liesOver_of_natCast_mem p hp w hw
  have h2 := liesOver_of_natCast_mem p hp w' hw'
  have := w.isPrime
  have := w'.isPrime
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) w.asIdeal w'.asIdeal
    Gal(E/ℚ)
  refine ⟨σ⁻¹, HeightOneSpectrum.ext ?_⟩
  show (σ⁻¹)⁻¹ • w.asIdeal = w'.asIdeal
  rw [inv_inv, hσ]
end Formalism.MainNotions.Gaps.LevGap
