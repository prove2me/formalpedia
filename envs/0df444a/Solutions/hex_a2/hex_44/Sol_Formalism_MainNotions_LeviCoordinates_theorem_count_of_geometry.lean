-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.theorem_count_of_geometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:23.908357+00:00
-- url     : https://prove2.me/submissions/bafb505f-fbb0-4749-82aa-3ed53b230ad2

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_98.hex_07.Thm_Formalism_MainNotions_LeviCoordinates_residue_bound_of_admitted
import Theorems.hex_8e.hex_ec.Thm_Formalism_MainNotions_LeviCoordinates_cusp_facts_of_geometry
import Theorems.hex_a8.hex_b8.Thm_Formalism_MainNotions_BridgeLemma_StepsC_of_refined
import Theorems.hex_65.hex_29.Thm_Formalism_MainNotions_BridgeLemma_third_part_of_estimates
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_0b.Thm_P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ c' cb : ℝ, 0 < c' ∧ 0 < cb ∧ ∀ Cd Cq Cv Cres A Cb cε : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → 1 ≤ Cv → 1 ≤ A → 0 < cε → cε ≤ 1 / 90000 →
    ∃ (n₁ : ℕ) (C₂ : ℝ), ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C : ℝ), n₁ ≤ n₀ → C₂ ≤ C → adm2 D → adm7 D Cres → DiscreteSeriesDecayBound D →
      Conclusion2 D n₀ A Cb → StepsG'' n₀ A C cb cε Cv Cd Cq → PointsLemma D n₀ A C c' cb := by
  obtain ⟨c₁, cb, hc₁, hcb, h⟩ := cusp_facts_of_geometry
  obtain ⟨c', hc', n₃, hfin⟩ := third_part_of_estimates c₁ (1 + 1) hc₁ (by norm_num)
  refine ⟨c', cb, hc', hcb, fun Cd Cq Cv Cres A Cb cε hCd hCq hCC hCv hA hcε hcε2 => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h Cd Cq hCd hCq hCC
  obtain ⟨n₁, h⟩ := h Cv Cres A hCv hA
  obtain ⟨C₃, h3⟩ := StepsC'_of_last
  obtain ⟨C₀, hR⟩ := StepsC_of_refined cε C₁ c₁ A 1 hcε (by linarith) hC₁ hc₁ hA (by norm_num)
  obtain ⟨C₄, hfin⟩ := hfin Cb
  refine ⟨max (max n₁ n₃) 1, max (max C₃ C₀) C₄, fun D n₀ C hn hC h2 h7 hdec hb hS => ?_⟩
  have hn1 : n₁ ≤ n₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 1 ≤ n₀ := le_trans (le_max_right _ _) hn
  have hC3 : C₃ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hC0 : C₀ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC4 : C₄ ≤ C := le_trans (le_max_right _ _) hC
  have s2 := (h n₀ C cε hn1 hcε hcε2 (residue_bound_of_admitted D Cres h7)).2 hS
  have s1 := h3 D n₀ A Cb C cb c₁ 1 cε C₁ hn0 hC3 h2 hb s2
  exact hfin D n₀ A C cb hn3 hC4 hb (hR D n₀ C cb hn0 hC0 hdec s1)
end Formalism.MainNotions.LeviCoordinates
