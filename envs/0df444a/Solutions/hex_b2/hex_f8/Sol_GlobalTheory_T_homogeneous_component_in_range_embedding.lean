-- Prove2me | solution 1 for GlobalTheory.T.homogeneous_component_in_range_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:48:26.749075+00:00
-- url     : https://prove2.me/submissions/1dfb5a8e-ade0-42f8-9ea9-04c3f0c897b8

import Mathlib
import Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbedding
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbeddingStatement
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_CharPair_GradR_homogeneousComponent_embR_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (G : Mdl P Q) (n : ℕ), homogeneousComponent n (embR P Q R h k G) ∈ LinearMap.range (embR P Q R h k) := by
  first | exact @GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem | exact GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem | (intros; apply GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem <;> assumption)
