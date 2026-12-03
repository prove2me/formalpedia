-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.scale_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:27.296906+00:00
-- url     : https://prove2.me/submissions/081d2312-d89a-492c-af91-4713a65405d7

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_74.hex_d2.Thm_Formalism_BranchingDeterminantCap_branch_scale_formula
import Theorems.hex_08.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_scaleMat_eq_zScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (n d T : ℕ) (hT : 0 < T) (x : MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hx : ∀ m ∈ x.support, rowDeg m (Fin.last n) = d) :
    rowAct ℂ (scaleMat n T) (rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n (1 / Real.sqrt T)) x) = x := by
  rw [(Formalism.BranchingDeterminantCap.branch_scale_formula n n d (1 / Real.sqrt T) x hx).1, map_smul, scaleMat_eq_zScale,
    (Formalism.BranchingDeterminantCap.branch_scale_formula n n d (Real.sqrt T) x hx).1, smul_smul, ← mul_pow]
  have hs : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  have : ((1 / Real.sqrt T : ℝ) : ℂ) * ((Real.sqrt T : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  rw [this, one_pow, one_smul]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
