-- Prove2me | solution 1 for GlobalTheory.T.gram_det_scale_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:21.925048+00:00
-- url     : https://prove2.me/submissions/d3486b59-9539-4d86-87b5-86b90be30281

import Mathlib
import Definitions.hex_92.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectors
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectorsStatement
import Theorems.hex_9d.hex_74.Thm_GlobalTheory_hermFam_gram_det_re_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → V) (d : Fin n → K), (h.gram σ (fun j => d j • v j)).det.re = (∏ j, ‖σ (d j)‖ ^ 2) * (h.gram σ v).det.re := by
  first | exact @GlobalTheory.hermFam_gram_det_re_smul | exact GlobalTheory.hermFam_gram_det_re_smul | (intros; apply GlobalTheory.hermFam_gram_det_re_smul <;> assumption)
end _root_.GlobalTheory.T
