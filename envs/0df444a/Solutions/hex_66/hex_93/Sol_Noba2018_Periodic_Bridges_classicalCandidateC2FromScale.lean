-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCandidateC2FromScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:45.701078+00:00
-- url     : https://prove2.me/submissions/4b804373-2c0f-4f6f-a9ed-1e059a418552

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_64.hex_07.Thm_Noba2018_Periodic_Bridges_classicalAffineCandidateC2
import Theorems.hex_5a.hex_07.Thm_AvramDividend_Classical_cstar_deriv_stationary_of_deriv_continuous_differentiable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hW : ContDiffOn ℝ ⊤ W (Ioi 0))
    (hGrad : ∀ t > 0, 0 < deriv W t) :
    ContDiffOn ℝ 2 (vcstar W) (Ioi 0) := by
  let c := classicalBarrier W
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  rcases hc.eq_or_lt with hz|hp
  · have hc0 : c = 0 := hz.symm
    have H : ContDiffOn ℝ 2 (fun x : ℝ => x+divE (W 0) (scaleDeriv W 0)) (Ioi 0) :=
      (contDiff_id.add contDiff_const).contDiffOn
    apply H.congr
    intro x hx
    change barrierValue W c x = _
    have hp : 0 < x := mem_Ioi.mp hx
    simp [hc0,barrierValue,not_lt_of_ge hp.le,not_le_of_gt hp]
  · have hWinfty : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W (Ioi 0) := hW.of_le le_top
    have hD1 := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hWinfty
    have hD2 := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hD1.2
    have hd := hGrad c hp
    have hA1 (x : ℝ) (hx : 0 < x) : HasDerivAt W (deriv W x) x :=
      ((hD1.1 x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have hA2 (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv W) (deriv (deriv W) x) x :=
      ((hD2.1 x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have Hz := cstar_deriv_stationary_of_deriv_continuous_differentiable W
      hD1.2.continuousOn hp (hA2 c hp).differentiableAt
    have H := Noba2018.Periodic.Bridges.classicalAffineCandidateC2 c (deriv W c)⁻¹ hp W
      hW.continuousOn hD1.2.continuousOn hD2.2.continuousOn hA1 hA2
      (inv_mul_cancel₀ hd.ne') Hz.deriv
    apply H.congr
    intro x hx
    change barrierValue W c x = _
    rw [barrierValue,if_neg (not_lt_of_ge (mem_Ioi.mp hx).le),scaleDeriv,if_neg hp.ne']
    by_cases h : x ≤ c
    · simp [divE,h,div_eq_mul_inv,mul_comm]
    · simp [divE,h,div_eq_mul_inv,mul_comm]
