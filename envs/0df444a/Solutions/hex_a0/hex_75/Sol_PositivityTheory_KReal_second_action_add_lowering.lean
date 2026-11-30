-- Prove2me | solution 1 for PositivityTheory.KReal.second_action_add_lowering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:39.376503+00:00
-- url     : https://prove2.me/submissions/925bef39-f9f5-472a-ad3f-e1760b04f6dd

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_54.hex_9e.Thm_PI_FockOneDegW_RedOps_lowOp_apply
import Theorems.hex_25.hex_8f.Thm_PI_FockOneDegW_Swap_rename_fockAct2
import Theorems.hex_75.hex_cd.Thm_PI_FockOneDegW_Swap_rename_omE
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective
import Theorems.hex_e2.hex_1c.Thm_PI_FockOneDegW_fockAct1_Eab_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
namespace Harm
section MP
variable {σ : Type}
end MP
variable {p q r s : ℕ}
end Harm
open Harm
variable {p q r s : ℕ}
private theorem fockAct2_Eab_eq_sum_omE (c d : Ix r s) (P : Pol p q r s) :
    fockAct2 p q r s (Eab c d) P = ∑ a : Ix p q, omE (a, c) (a, d) P := by
  apply PI.FockOneDegW.Swap.rename_sw_injective p q r s
  rw [PI.FockOneDegW.Swap.rename_fockAct2, PI.FockOneDegW.fockAct1_Eab_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [PI.FockOneDegW.Swap.rename_omE]
  rfl
private theorem omE_add_pderiv_pderiv_eq_X_mul_X_of_not_sameBlock {c d : Ix r s} (hcd : ¬ sameBlock c d) (a : Ix p q) (P : Pol p q r s) :
    omE (a, c) (a, d) P +
        (if linePos ((a, d) : Ln p q r s) = true then pderiv (a, c) (pderiv (a, d) P) else 0) =
      if linePos ((a, c) : Ln p q r s) = true then X (a, c) * (X (a, d) * P) else 0 := by
  rcases a with a | a <;> rcases c with c | c <;> rcases d with d | d <;>
    simp_all [omE, raiB, lowB, linePos, sameBlock, Module.End.mul_apply]
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open Harm
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution {c d : Ix r s} (hcd : ¬ sameBlock c d) {e : ℕ} {g : Pol p q r s}
    (hg : g ∈ homog (Ix p q × Ix r s) e) :
    fockAct2 p q r s (Eab c d) g + PI.FockOneDegW.lowOp (p := p) (q := q) c d g ∈
      homog (Ix p q × Ix r s) (e + 2) := by
  rw [fockAct2_Eab_eq_sum_omE, PI.FockOneDegW.RedOps.lowOp_apply, ← Finset.sum_add_distrib]
  simp_rw [omE_add_pderiv_pderiv_eq_X_mul_X_of_not_sameBlock hcd]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  split_ifs
  · rw [mem_homogeneousSubmodule] at hg ⊢
    have h1 := (isHomogeneous_X ℂ ((a, c) : Ln p q r s)).mul
      ((isHomogeneous_X ℂ ((a, d) : Ln p q r s)).mul hg)
    convert h1 using 1
    omega
  · exact Submodule.zero_mem _
end PositivityTheory.KReal
