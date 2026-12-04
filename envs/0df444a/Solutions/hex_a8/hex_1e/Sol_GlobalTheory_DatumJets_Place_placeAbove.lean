-- Prove2me | solution 1 for GlobalTheory.DatumJets.Place.placeAbove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:28.247615+00:00
-- url     : https://prove2.me/submissions/bc9f3ade-a857-41ba-b9f3-ed16e19bcb42

import Mathlib
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypotheses
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Theorems.hex_e2.hex_69.Thm_GlobalTheory_DatumJets_Place_exists_embedding
import Theorems.hex_5b.hex_8a.Thm_GlobalTheory_DatumJets_Place_valuation_le_one_of_norm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_df.hex_a3.Thm_GlobalTheory_MomPlace_exists_extension
import Theorems.hex_d1.hex_12.Thm_GlobalTheory_MomPlace_norm_le_one_of_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.DatumJets GlobalTheory.DatumJets.Place
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.DatumJets.Place
theorem _root_.solution : GlobalTheory.DatumJets.PlaceAbove := by
  intro K _ _ σ p _ w hw
  obtain ⟨ι, hι⟩ := exists_embedding w hw
  have hw' : ∀ y : 𝓞 K, y ∈ w.asIdeal ↔ ‖ι (y : K)‖ < 1 := fun y => by rw [hι]; rfl
  obtain ⟨lam, hlam⟩ := GlobalTheory.MomPlace.exists_extension K p σ ι
  refine ⟨lam, fun k => ?_⟩
  unfold GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions.IntAt
  rw [(hlam k).2]
  exact ⟨fun h => valuation_le_one_of_norm ι w hw' k h.2,
    fun h => ⟨(hlam k).1, GlobalTheory.MomPlace.norm_le_one_of_valuation K p ι w hw' k h⟩⟩
end GlobalTheory.DatumJets.Place
