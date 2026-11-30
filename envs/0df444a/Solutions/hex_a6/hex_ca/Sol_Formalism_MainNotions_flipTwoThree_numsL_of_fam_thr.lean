-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.numsL_of_fam_thr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:57:50.788286+00:00
-- url     : https://prove2.me/submissions/8d279105-2e79-4f1c-ac43-e33c2aac9409

import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_a6.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SlopesMFOfCountFam
import Theorems.hex_bc.hex_0a.Thm_Formalism_MainNotions_flipTwoThree_nums_wts_of_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hC : Lnk.CountF Fm)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) :
    ∃ Cn₀ : ℝ, ∀ Cn ≥ Cn₀, ∀ cL ≥ (3 : ℝ), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      JSL.NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧ JSL.WtsL (Fm.D x i) (Fm.L x i) Cn := by
  obtain ⟨C, x0, -, hx⟩ := hC
  exact nums_wts_of_fam Fm ⟨C, x0, fun x hx' i u => (hx x hx' i u).2.1⟩ hDl
end Formalism.MainNotions.flipTwoThree
