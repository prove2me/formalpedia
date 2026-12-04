-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.split_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:11:32.175086+00:00
-- url     : https://prove2.me/submissions/42433377-d993-470b-b25d-06b61f708df8

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_bd.hex_a3.Thm_Formalism_MainNotions_Gaps_LevGap_bijective_Psi
import Theorems.hex_86.hex_a3.Thm_Formalism_MainNotions_Gaps_LevGap_exists_place_E
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_F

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
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 H.E) | (p : 𝓞 H.E) ∈ v.asIdeal}.ncard = Module.finrank ℚ H.E) :
    {v : HeightOneSpectrum (𝓞 H.F) | (p : 𝓞 H.F) ∈ v.asIdeal}.ncard = Module.finrank ℚ H.F := by
  obtain ⟨w, hw⟩ := exists_place_E H p hp
  have hb := bijective_Psi H p hp hs w hw
  have h1 : Nat.card (PlT H p) = Nat.card ↥(R.Psi) := (Nat.card_congr (Equiv.ofBijective _ hb)).symm
  have h2 := card_realPlaces_eq_degree R
  rw [← Nat.card_eq_fintype_card] at h2
  rw [← Nat.card_coe_set_eq, finrank_F, ← h2, ← h1]
  rfl
end Formalism.MainNotions.Gaps.LevGap
