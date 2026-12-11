-- Prove2me | solution 1 for GlobalTheory.T.numberFieldGL_dense_in_completionGL_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:14:33.448486+00:00
-- url     : https://prove2.me/submissions/338aa5f9-c1aa-4db9-8553-5548a773a28d

import Mathlib
import Definitions.hex_b5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSided
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_30.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSidedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f9.hex_b4.Thm_GlobalTheory_DenseGL_dense_two_sided


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n N : ℕ) (A : GL (Fin n) (P.adicCompletion E)), ∃ γ : GL (Fin n) E, ∀ r s, Valued.v (((A⁻¹).1 * γ.1.map (algebraMap E (P.adicCompletion E)) - 1) r s) ≤ WithZero.exp (-(N : ℤ)) ∧ Valued.v (((γ⁻¹).1.map (algebraMap E (P.adicCompletion E)) * A.1 - 1) r s) ≤ WithZero.exp (-(N : ℤ)) := by
  first | exact @GlobalTheory.DenseGL.dense_two_sided | exact GlobalTheory.DenseGL.dense_two_sided | (intros; apply GlobalTheory.DenseGL.dense_two_sided <;> assumption)
end _root_.GlobalTheory.T
