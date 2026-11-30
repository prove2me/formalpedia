-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cusp_facts_of_geometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:36.58322+00:00
-- url     : https://prove2.me/submissions/99a740f3-1613-4fa2-9d72-0c3306a1a5f2

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Theorems.hex_28.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_cn_mod
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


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
theorem _root_.solution : ∃ c₁ cb : ℝ, 0 < c₁ ∧ 0 < cb ∧ ∀ Cd Cq : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ Cv Cres A : ℝ, 1 ≤ Cv → 1 ≤ A → ∃ n₁ : ℕ, ∀ (n₀ : ℕ) (C cε : ℝ), n₁ ≤ n₀ → 0 < cε → cε ≤ 1 / 90000 →
      (∀ X : CData, cn_ResBound X Cres) →
      (StepsG n₀ A C cb cε Cv Cd Cq → StepsC' n₀ A C cb c₁ 1 cε C₁) ∧
      (StepsG'' n₀ A C cb cε Cv Cd Cq → StepsC'' n₀ A C cb c₁ 1 cε C₁) := by
  obtain ⟨c₁, cb, hc₁, hcb, h⟩ := cn_mod
  refine ⟨c₁, cb, hc₁, hcb, fun Cd Cq hCd hCq hCC => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h Cd Cq hCd hCq hCC
  refine ⟨C₁, hC₁, fun Cv Cres A hCv hA => ?_⟩
  obtain ⟨n₁, h⟩ := h Cv Cres A hCv hA
  refine ⟨n₁, fun n₀ C cε hn hcε hcε2 hR => ⟨fun hS X hX => ?_, fun hS X hX => ?_⟩⟩
  · obtain ⟨s1, s2, s3, s4, s5⟩ := hS X hX
    exact ⟨s1, s2, s3, s4, h X n₀ C cε hn hcε hcε2 hX s3 ⟨hR X, s5⟩⟩
  · obtain ⟨s1, s2, s3, s5⟩ := hS X hX
    exact ⟨s1, s2, s3, h X n₀ C cε hn hcε hcε2 hX s3 ⟨hR X, s5⟩⟩
end Formalism.MainNotions.LeviCoordinates
