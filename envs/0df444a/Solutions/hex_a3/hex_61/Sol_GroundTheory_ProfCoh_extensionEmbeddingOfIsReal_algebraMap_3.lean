-- Prove2me | solution 3 for GroundTheory.ProfCoh.extensionEmbeddingOfIsReal_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:24:08.672287+00:00
-- url     : https://prove2.me/submissions/8e8c3220-f87f-4aba-9886-5e8c35425809

import Mathlib
import Definitions.hex_44.hex_39.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ExtensionEmbeddingOfIsRealAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
theorem solution {v : InfinitePlace K} (hv : v.IsReal) (x : K) :
    Completion.extensionEmbeddingOfIsReal hv (algebraMap K v.Completion x) = embedding_of_isReal hv x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Completion.extensionEmbeddingOfIsReal; try unfold algebraMap; try unfold v.Completion; first | rfl | ring | abel | norm_num | simp_all | grind)
