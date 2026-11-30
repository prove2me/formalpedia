-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma_StepsC__of_last_c58922f2e77b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:47.727176+00:00
-- url     : https://prove2.me/submissions/d5bc14b0-f4d5-4c8b-b347-db16771afde7

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_61.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_second_part_iff_bundles
import Theorems.hex_2b.hex_84.Thm_Formalism_MainNotions_BridgeLemma_gap_thresholds_of_height_bound
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_projector_exists
import Theorems.hex_35.hex_fc.Thm_P2M_Formalism_MainNotions_BridgeLemma___integrable_57c729227394
import Theorems.hex_c4.hex_68.Thm_Formalism_MainNotions_BridgeLemma_CData_opExists_of_regRep
import Theorems.hex_6e.hex_58.Thm_Formalism_HermitianLatticeCounting_Final_S7_threshHead
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution : ∃ C₃ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A Cb C cb c₁ A₂ cε C₁ : ℝ), 1 ≤ n₀ → C₃ ≤ C →
    adm2 D → Conclusion2 D n₀ A Cb → StepsC'' n₀ A C cb c₁ A₂ cε C₁ → StepsC' n₀ A C cb c₁ A₂ cε C₁ := by
  obtain ⟨Ch, -, hH⟩ := Formalism.HermitianLatticeCounting.Final.S7.threshHead 0
  refine ⟨Ch, fun D n₀ A Cb C cb c₁ A₂ cε C₁ hn hC h2 hb hS X hX => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := hS X hX
  have hthr := (gap_thresholds_of_height_bound hH X hn hC hX).1
  have hph := ((second_part_iff_bundles D n₀ A Cb).1 hb X hX.1).1 hthr
  exact ⟨X.opExists_of_regRep s1 (φ_integrable X hX.1 hph), s2, s3, lowest_K_type_projector_exists D h2 X hX.1, s4⟩
end Formalism.MainNotions.BridgeLemma
