-- Prove2me | solution 1 for PositivityTheory.KReal.polChi_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:10:04.154485+00:00
-- url     : https://prove2.me/submissions/7ad8e288-9fe8-4b5c-86a7-c929b5ceacb9

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_cc.hex_fb.Thm_PositivityTheory_KReal_Harm_mp_comm
import Theorems.hex_c5.hex_3c.Thm_PositivityTheory_KReal_Harm_mp_zero
import Theorems.hex_52.hex_a7.Thm_PositivityTheory_KReal_Harm_homogComponent_comm_first_action
import Theorems.hex_89.hex_6d.Thm_PositivityTheory_KReal_Harm_minusPart_second_action_Eab
import Theorems.hex_cf.hex_84.Thm_PositivityTheory_KReal_fockAct1_fockAct2_commute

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
private theorem homogeneousComponent_fockAct1_of_isKC (Z : Mat p q) (hZ : IsKC Z) (e : ℕ) (P : Pol p q r s) :
    homogeneousComponent e (fockAct1 p q r s Z P) = fockAct1 p q r s Z (homogeneousComponent e P) := by
  have hZs : Z = ∑ a, ∑ b, Z a b • Eab a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp only [Eab, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hZs]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases hab : sameBlock a b
  · rw [homogComponent_comm_first_action hab]
  · rw [hZ a b hab, zero_smul, zero_smul]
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
theorem _root_.solution (c0 : ℂ) {c d : Ix r s} (hcd : ¬ sameBlock c d) {g : Pol p q r s}
    (hg : g ∈ polChi p q r s c0) : PI.FockOneDegW.lowOp (p := p) (q := q) c d g ∈ polChi p q r s c0 := by
  unfold polChi jointEig at *
  rw [Submodule.mem_iInf] at hg ⊢
  intro Z
  have h1 := hg Z
  rw [LinearMap.mem_ker] at h1 ⊢
  have hcomm : fockAct1 p q r s Z.1 (PI.FockOneDegW.lowOp (p := p) (q := q) c d g) =
      PI.FockOneDegW.lowOp (p := p) (q := q) c d (fockAct1 p q r s Z.1 g) := by
    have h2 := mp_comm (fockAct1 p q r s Z.1) (fockAct2 p q r s (Eab c d)) 0 (homogeneousComponent_fockAct1_of_isKC Z.1 Z.2)
      (by rw [fockAct1_fockAct2_commute, sub_self]) g
    rw [mp_zero, minusPart_second_action_Eab hcd, minusPart_second_action_Eab hcd, map_neg, sub_eq_zero] at h2
    exact neg_inj.mp h2
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h1 ⊢
  rw [hcomm, ← map_smul, ← map_sub, h1, map_zero]
end PositivityTheory.KReal
