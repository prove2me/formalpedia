-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_content_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:34.485857+00:00
-- url     : https://prove2.me/submissions/bb6f8686-5807-456d-9d1c-a7bdff0d9a64

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Theorems.hex_c9.hex_8a.Thm_Formalism_CohomologicalDescent_LP_lp_casVal_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (κ : Fin q → ℕ) (hκ : Antitone κ) (b ρ : Fin q)
    (h : casVal (κ + Pi.single b 1) = casVal (κ + Pi.single ρ 1)) : b = ρ := by
  rw [lp_casVal_step, lp_casVal_step] at h
  have h' : (κ b : ℤ) - (b.val : ℤ) = (κ ρ : ℤ) - (ρ.val : ℤ) := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hκ hlt.le
    have hv : b.val < ρ.val := hlt
    omega
  · have h1 := hκ hlt.le
    have hv : ρ.val < b.val := hlt
    omega
end Formalism.CohomologicalDescent.LP
