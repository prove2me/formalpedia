-- Prove2me | solution 1 for GlobalTheory.T.lattice_span_inf_rational_subspace_integers_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:42:36.580729+00:00
-- url     : https://prove2.me/submissions/88bb8cdb-2606-466d-b6a6-983154d59dff

import Mathlib
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanInfRationalSubspaceIntegersExt
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_60.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanInfRationalSubspaceIntegersExtStatement
import Theorems.hex_19.hex_5a.Thm_GlobalTheory_span_inf_span_eq_span_inf_of_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (n : ℕ) (M : Submodule (𝓞 K) (Fin n → K)) (W : Submodule K (Fin n → K)), Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) '' (M : Set (Fin n → K))) ⊓ (Submodule.span L ((fun x i => algebraMap K L (x i)) '' (W : Set (Fin n → K)))).restrictScalars (𝓞 L) = Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) '' ((M ⊓ W.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin n → K)) : Set (Fin n → K))) := by
  first | exact @GlobalTheory.span_inf_span_eq_span_inf_of_rational | exact GlobalTheory.span_inf_span_eq_span_inf_of_rational | (intros; apply GlobalTheory.span_inf_span_eq_span_inf_of_rational <;> assumption)
end _root_.GlobalTheory.T
