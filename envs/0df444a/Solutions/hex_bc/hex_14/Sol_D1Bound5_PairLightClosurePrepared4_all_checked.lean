-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared4.all_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:29:32.98913+00:00
-- url     : https://prove2.me/submissions/1c2e881a-fd64-44e0-a0eb-bdcf19e7d670

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_56.hex_56.Def_D1Bound5_SmallPairPureClosureData4Destinations_Definitions
import Definitions.hex_3f.hex_41.Def_D1Bound5_SmallPairPureClosureData4Vertices_Definitions
import Definitions.hex_da.hex_0a.Def_D1Bound5_SmallPairPureClosureData4_Definitions
import Theorems.hex_8d.hex_bf.Thm_D1Bound5_PairLightClosurePrepared4_chunk00_checked
import Theorems.hex_97.hex_81.Thm_D1Bound5_PairLightClosurePrepared4_chunk01_checked
import Theorems.hex_eb.hex_39.Thm_D1Bound5_PairLightClosurePrepared4_chunk02_checked
import Theorems.hex_8e.hex_8e.Thm_D1Bound5_PairLightClosurePrepared4_chunk03_checked
import Theorems.hex_e0.hex_d8.Thm_D1Bound5_PairLightClosurePrepared4_chunk04_checked
import Theorems.hex_4d.hex_2a.Thm_D1Bound5_PairLightClosurePrepared4_chunk05_checked
import Theorems.hex_50.hex_12.Thm_D1Bound5_PairLightClosurePrepared4_chunk06_checked
import Theorems.hex_cd.hex_08.Thm_D1Bound5_PairLightClosurePrepared4_chunk07_checked
import Theorems.hex_d2.hex_0c.Thm_D1Bound5_PairLightClosurePrepared4_chunk08_checked
import Theorems.hex_89.hex_9c.Thm_D1Bound5_PairLightClosurePrepared4_chunk09_checked
import Theorems.hex_67.hex_03.Thm_D1Bound5_PairLightClosurePrepared4_chunk10_checked
import Theorems.hex_93.hex_16.Thm_D1Bound5_PairLightClosurePrepared4_chunk11_checked
import Theorems.hex_b9.hex_38.Thm_D1Bound5_PairLightClosurePrepared4_chunk12_checked
import Theorems.hex_c1.hex_50.Thm_D1Bound5_PairLightClosurePrepared4_chunk13_checked
import Theorems.hex_72.hex_5b.Thm_D1Bound5_PairLightClosurePrepared4_chunk14_checked
import Theorems.hex_8a.hex_8d.Thm_D1Bound5_PairLightClosurePrepared4_chunk15_checked
import Theorems.hex_7a.hex_56.Thm_D1Bound5_PairLightClosurePrepared4_chunk16_checked
import Theorems.hex_85.hex_96.Thm_D1Bound5_PairLightClosurePrepared4_chunk17_checked
import Theorems.hex_c8.hex_08.Thm_D1Bound5_PairLightClosurePrepared4_chunk18_checked
import Theorems.hex_4f.hex_f2.Thm_D1Bound5_pairLightIndexedWitnessesCheckedBool_of_prefix_drop

section
namespace D1Bound5.PairLightClosurePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      witnesses destinations = true := by
  have h1195 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 1195) (destinations.drop 1195) = true := by
    rfl
  have h1152 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 1152) (destinations.drop 1152) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 43
      (witnesses.drop 1152) (destinations.drop 1152) chunk18_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h1195
  have h1088 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 1088) (destinations.drop 1088) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 1088) (destinations.drop 1088) chunk17_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h1152
  have h1024 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 1024) (destinations.drop 1024) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 1024) (destinations.drop 1024) chunk16_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h1088
  have h0960 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 960) (destinations.drop 960) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 960) (destinations.drop 960) chunk15_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h1024
  have h0896 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 896) (destinations.drop 896) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 896) (destinations.drop 896) chunk14_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0960
  have h0832 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 832) (destinations.drop 832) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 832) (destinations.drop 832) chunk13_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0896
  have h0768 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 768) (destinations.drop 768) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 768) (destinations.drop 768) chunk12_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0832
  have h0704 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 704) (destinations.drop 704) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 704) (destinations.drop 704) chunk11_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0768
  have h0640 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 640) (destinations.drop 640) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 640) (destinations.drop 640) chunk10_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0704
  have h0576 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 576) (destinations.drop 576) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 576) (destinations.drop 576) chunk09_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0640
  have h0512 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 512) (destinations.drop 512) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 512) (destinations.drop 512) chunk08_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0576
  have h0448 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 448) (destinations.drop 448) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 448) (destinations.drop 448) chunk07_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0512
  have h0384 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 384) (destinations.drop 384) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 384) (destinations.drop 384) chunk06_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0448
  have h0320 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 320) (destinations.drop 320) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 320) (destinations.drop 320) chunk05_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0384
  have h0256 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 256) (destinations.drop 256) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 256) (destinations.drop 256) chunk04_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0320
  have h0192 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 192) (destinations.drop 192) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 192) (destinations.drop 192) chunk03_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0256
  have h0128 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 128) (destinations.drop 128) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 128) (destinations.drop 128) chunk02_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0192
  have h0064 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 64) (destinations.drop 64) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 64) (destinations.drop 64) chunk01_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0128
  have h0000 : pairLightIndexedWitnessesCheckedBool 0 1 a b anchorRoot (10^1100) vertices
      (witnesses.drop 0) (destinations.drop 0) = true := by
    apply pairLightIndexedWitnessesCheckedBool_of_prefix_drop 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 0) (destinations.drop 0) chunk00_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h0064
  simpa only [List.drop_zero] using h0000

end D1Bound5.PairLightClosurePrepared4
end
