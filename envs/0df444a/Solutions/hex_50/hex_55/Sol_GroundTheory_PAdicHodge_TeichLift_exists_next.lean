-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:28.689171+00:00
-- url     : https://prove2.me/submissions/43f3c5bf-b14c-417b-8924-1bdd8d62d6d7

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_d9.hex_1a.Thm_GroundTheory_PAdicHodge_TeichLift_step_estimate
import Theorems.hex_fa.hex_b3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
variable (h : 0 < r ∧ r < ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (hx : x ≠ 0) (hm : 1 ≤ T.mult x r) (P : T.GoodPt x r h) :
    ∃ (s : L) (P' : T.GoodPt x r h), (P'.η : Γ) = P.η - T.teich s ∧ ‖s‖ < r ∧
      (∃ J : ℕ, 1 ≤ J ∧ (J : ℤ) ≤ T.mult x r ∧
        (‖s‖ / r) ^ J ≤ ‖T.ptEval P.hη (P.hrad.trans_le h.2.le) x‖ /
          T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x) ∧
      ‖T.ptEval P'.hη (P'.hrad.trans_le h.2.le) x‖ ≤
        ‖T.ptEval P.hη (P.hrad.trans_le h.2.le) x‖ * max r (‖s‖ / r) := by
  obtain ⟨η, hη, hrad, hlt⟩ := P
  subst hrad
  have hNpos : 0 < T.extNorm ρ0 ⟨T.ptRad η, h.1, h.2.le⟩ x := T.extNorm_pos hx _
  by_cases hε : T.ptEval hη h.2.le x = 0
  ·
    have h0 : ‖(0 : L)‖ < T.ptRad η := by rw [norm_zero]; exact T.ptRad_pos' hη
    have hη' := T.isPrimOne_movePt hη h0
    have hrad' : T.ptRad (T.movePt hη h0) = T.ptRad η := T.ptRad_movePt hη h0
    obtain ⟨y, hy⟩ := (T.ptEval_eq_zero_iff hη h.2.le x).1 hε
    have hval : T.ptEval hη' (hrad'.trans_le h.2.le) x = 0 := by
      rw [hy, map_mul, T.ptEval_ξExt_movePt hη h0, map_zero, zero_mul]
    have hJpart : ∃ J : ℕ, 1 ≤ J ∧ (J : ℤ) ≤ T.mult x (T.ptRad η) ∧
        (‖(0 : L)‖ / T.ptRad η) ^ J ≤ ‖T.ptEval hη h.2.le x‖ /
          T.extNorm ρ0 ⟨T.ptRad η, h.1, h.2.le⟩ x := by
      refine ⟨1, le_rfl, hm, ?_⟩
      rw [norm_zero, zero_div, zero_pow one_ne_zero]
      exact div_nonneg (norm_nonneg _) hNpos.le
    have hlt' : ‖T.ptEval hη' (hrad'.trans_le h.2.le) x‖ < T.extNorm ρ0 ⟨T.ptRad η, h.1, h.2.le⟩ x := by
      rw [hval, norm_zero]; exact hNpos
    have hle' : ‖T.ptEval hη' (hrad'.trans_le h.2.le) x‖ ≤
        ‖T.ptEval hη h.2.le x‖ * max (T.ptRad η) (‖(0 : L)‖ / T.ptRad η) := by
      rw [hval, norm_zero]
      exact mul_nonneg (norm_nonneg _) (le_max_of_le_left h.1.le)
    refine ⟨0, ⟨T.movePt hη h0, hη', hrad', hlt'⟩, ?_, by rw [norm_zero]; exact h.1, hJpart, hle'⟩
    show (T.movePt hη h0 : Γ) = η - T.teich 0
    rw [coe_movePt]
  · have hεN : ‖T.ptEval hη h.2.le x‖ < T.extNorm ρ0 (T.ptRadIoc hη h.2.le) x := hlt
    obtain ⟨s, hs, J, hJ1, hJm, hratio, hnew⟩ := T.step_estimate hη h.2 hx hε hεN
    have hrad' : T.ptRad (T.movePt hη hs) = T.ptRad η := T.ptRad_movePt hη hs
    have hfac : max (T.ptRad η) (‖s‖ / T.ptRad η) < 1 :=
      max_lt (h.2.trans ρ0.2.2) ((div_lt_one h.1).2 hs)
    have hεpos : 0 < ‖T.ptEval hη h.2.le x‖ := norm_pos_iff.2 hε
    refine ⟨s, ⟨T.movePt hη hs, T.isPrimOne_movePt hη hs, hrad', ?_⟩, rfl, hs,
      ⟨J, hJ1, hJm, hratio⟩, hnew⟩
    calc ‖T.ptEval (T.isPrimOne_movePt hη hs) (hrad'.trans_le h.2.le) x‖
        ≤ ‖T.ptEval hη h.2.le x‖ * max (T.ptRad η) (‖s‖ / T.ptRad η) := hnew
      _ < ‖T.ptEval hη h.2.le x‖ * 1 := mul_lt_mul_of_pos_left hfac hεpos
      _ = _ := mul_one _
      _ < _ := hlt
end GroundTheory.PAdicHodge.TeichLift
