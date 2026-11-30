-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.re_dotProduct_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:47.965267+00:00
-- url     : https://prove2.me/submissions/fbe1b369-2992-4a4b-98ba-6c0e584774ce

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_stdBasis_repr_zero
import Theorems.hex_60.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_stdBasis_repr_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution {g : ℕ} (z w : Fin g → ℂ) :
    (z ⬝ᵥ star w).re = ∑ a, (stdBasis g).repr z a * (stdBasis g).repr w a := by
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_two, stdBasis_repr_zero, stdBasis_repr_one, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
