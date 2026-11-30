-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.count_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:11:58.14164+00:00
-- url     : https://prove2.me/submissions/313e69fb-403d-4327-aa5c-8b1b25e97c46

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution {J : Type} [DecidableEq J] (l : List J) (j : J) (n : ℕ) :
    ((List.replicate n l).flatten).count j = n * l.count j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]; ring
end UpperTheory.Esk.Fin0Aux
