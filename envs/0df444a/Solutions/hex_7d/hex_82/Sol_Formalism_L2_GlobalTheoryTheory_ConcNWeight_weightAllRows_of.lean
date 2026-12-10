-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcNWeight.weightAllRows_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:00.759615+00:00
-- url     : https://prove2.me/submissions/4e1035c2-8021-48b8-ad74-cd1eba09f0ab

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Theorems.hex_2a.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_locShare_le_Wg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
namespace Formalism.L2.GlobalTheoryTheory.ConcNWeight
theorem _root_.solution {D : D7} (A : AllRows D) (hL : admLq D) (hA : TieAdmG D) (hR : RangeW D)
    (hV : TieVecW A) : WeightAllRows A := by
  unfold WeightAllRows
  refine ⟨fun k v f => ?_, fun k S hS => locShare_le_Wg A hL hA hR hV k S hS⟩
  obtain ⟨ψ₀, hne, hv⟩ := hV
  unfold admLq at hL
  rcases hv k v with h | h
  · rw [h]
    exact ((hL k (ψ₀ k) (hne k)).1 f).1
  · rw [h]
    exact ((hL k (ψ₀ k) (hne k)).1 f).2
end Formalism.L2.GlobalTheoryTheory.ConcNWeight
