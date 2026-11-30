-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:24:55.217796+00:00
-- url     : https://prove2.me/submissions/80c5600a-f202-4241-a6df-98a17a21ebab

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_cd.hex_ed.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_pd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (hG : G.PosDef) (δ : ℝ) (hD : Dual G δ) : Dual (sch G) δ := by
  have ha : 0 < G 0 0 := hG.diag_pos
  have hSpd := sch_pd G hG
  have hSu : IsUnit (sch G).det := isUnit_iff_ne_zero.mpr hSpd.det_pos.ne'
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  intro c hc
  obtain ⟨x', hx'⟩ : ∃ x', x' = (sch G)⁻¹ *ᵥ cz c := ⟨_, rfl⟩
  have hS : sch G *ᵥ x' = cz c := by rw [hx', mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
  have hGx : G *ᵥ (Fin.cons (-(∑ k, G 0 k.succ * x' k) / G 0 0) x' : Fin (d + 1) → ℝ) =
      Fin.cons 0 (cz c) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      field_simp
      ring
    · have hSj := congrFun hS j
      simp only [mulVec, dotProduct, sch, of_apply, sub_mul, Finset.sum_sub_distrib] at hSj
      have e : ∑ k, G j.succ 0 * G 0 k.succ / G 0 0 * x' k =
          G j.succ 0 * ((∑ k, G 0 k.succ * x' k) / G 0 0) := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have e2 : G j.succ 0 * (-(∑ k, G 0 k.succ * x' k) / G 0 0) =
          -(G j.succ 0 * ((∑ k, G 0 k.succ * x' k) / G 0 0)) := by ring
      rw [e2]
      linarith
  have hinv : G⁻¹ *ᵥ (Fin.cons 0 (cz c) : Fin (d + 1) → ℝ) =
      Fin.cons (-(∑ k, G 0 k.succ * x' k) / G 0 0) x' := by
    rw [← hGx, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hc0 : cz (Fin.cons 0 c : Fin (d + 1) → ℤ) = Fin.cons 0 (cz c) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cz]
  have hne : (Fin.cons 0 c : Fin (d + 1) → ℤ) ≠ 0 := by
    intro h
    apply hc
    funext j
    simpa using congrFun h j.succ
  have h := hD _ hne
  rw [hc0, hinv] at h
  have e : (Fin.cons 0 (cz c) : Fin (d + 1) → ℝ) ⬝ᵥ
      (Fin.cons (-(∑ k, G 0 k.succ * x' k) / G 0 0) x' : Fin (d + 1) → ℝ) = cz c ⬝ᵥ x' := by
    simp [dotProduct, Fin.sum_univ_succ]
  rw [e, hx'] at h
  exact h
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
