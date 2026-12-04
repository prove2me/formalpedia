-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LC.lca_content_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:34.709423+00:00
-- url     : https://prove2.me/submissions/54d01a67-0120-4890-94a5-626df909ec56

import Definitions.hex_4d.hex_c5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PathEqOfContentSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LC
theorem _root_.solution {q : ℕ} (κ : Fin q → ℕ) (h : Antitone κ) {a b : Fin q} (hab : a < b) :
    (κ b : ℤ) - (b.val : ℤ) < (κ a : ℤ) - (a.val : ℤ) := by
  have h1 : κ b ≤ κ a := h hab.le
  have h2 : a.val < b.val := hab
  omega
end Formalism.CohomologicalDescent.LC
