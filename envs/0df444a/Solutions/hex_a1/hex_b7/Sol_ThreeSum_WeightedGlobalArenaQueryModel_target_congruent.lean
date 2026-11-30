-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaQueryModel.target_congruent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:49:46.887442+00:00
-- url     : https://prove2.me/submissions/73c8ff02-8847-4497-b95c-1114f99d1fb6

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_aa.hex_25.Def_Submission_ThreeSum_TernaryAddressDecode
import Definitions.hex_2c.hex_57.Def_Submission_Weighted_Global_TernaryGoodOutputCatalog
import Definitions.hex_67.hex_c7.Def_Submission_ThreeSum_TernaryWantedBatchProvenance
import Definitions.hex_a2.hex_75.Def_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_4e.hex_01.Def_Submission_Weighted_Global_TernaryArenaQueryModel
import Theorems.hex_2f.hex_b6.Thm_ThreeSum_WeightedGlobalArenaQueryModel_block_map
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block
import Theorems.hex_c6.hex_1a.Thm_ThreeSum_TernaryWantedBatchProvenance_decode_mem
import Theorems.hex_52.hex_4b.Thm_ThreeSum_TernaryWantedBatchProvenance_mem_descriptors
import Theorems.hex_8e.hex_b3.Thm_ThreeSum_TernaryWantedRadix_mem_wantedOutputs
import Theorems.hex_0e.hex_ce.Thm_ThreeSum_WeightedGlobalNativeTupleWitness_positional_map


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaQueryModel
open TernaryJointType WeightedGlobalLocalParameters TernaryCoverLocal TernaryCoverHashes WeightedGlobalCoverGoodMaps
open TernaryWantedBatchIndex TernaryWantedBatchProvenance WeightedGlobalRepeatedWords
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {m p F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaQueryModel
theorem _root_.solution (maps : Fin F → Weight m p) (τ : ℕ) (targets : ℕ → ℤ)
    (positions : ℕ → ℕ) (n : ℕ) (j : Fin (queries (r := r) maps τ targets positions n).length) :
    (p : ℤ)^r ∣ targets (descriptor maps τ targets positions n j).1 -
      Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
        (List.ofFn (block maps τ targets positions n j)) := by
  have hd := (mem_descriptors p r (WeightedGlobalGoodOutputCatalog.raws maps τ) targets n _).mp
    (decode_mem p (4^fixedLength m) F r (WeightedGlobalGoodOutputCatalog.raws maps τ)
      (WeightedGlobalGoodOutputCatalog.wordCodes maps τ) (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) targets positions n j)
  have ho := (TernaryWantedRadix.mem_wantedOutputs (p : ℤ)
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (WeightedGlobalGoodOutputCatalog.raws maps τ)
    r (targets _) _).mp hd.2
  have hm := block_map maps τ targets positions n j (WeightedGlobalGoodOutputCatalog.key maps) 0
  have he : Radix.positionalHash (p : ℤ)
      (fun k => (WeightedGlobalGoodOutputCatalog.raws maps τ).getD k 0)
      (descriptor maps τ targets positions n j).2 =
      Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
        (List.ofFn (block maps τ targets positions n j)) := by
    calc
      _ = Radix.positionalHash (p : ℤ) id
          ((descriptor maps τ targets positions n j).2.map
            (fun k => (WeightedGlobalGoodOutputCatalog.raws maps τ).getD k 0)) :=
        WeightedGlobalNativeTupleWitness.positional_map _ _ id _
      _ = Radix.positionalHash (p : ℤ) id
          ((List.ofFn (block maps τ targets positions n j)).map (WeightedGlobalGoodOutputCatalog.key maps)) :=
        congrArg _ hm.symm
      _ = _ := (WeightedGlobalNativeTupleWitness.positional_map _ _ id _).symm
  rw [←he]
  exact ho.2.2
end ThreeSum.WeightedGlobalArenaQueryModel
