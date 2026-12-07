-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:23:04.338058+00:00
-- url     : https://prove2.me/submissions/8b36816a-7c96-46c6-8223-5c216a9ea532

import Definitions.hex_02.hex_2f.Def_Kyprianou_Ch10_Exercise103RepairV2
import Theorems.hex_ba.hex_bf.Thm_Kyprianou_Ch10_Draft_exercise_10_3_i
import Theorems.hex_21.hex_69.Thm_Kyprianou_Ch10_Draft_exercise_10_3_iv
import Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows
import Theorems.hex_c0.hex_23.Thm_Kyprianou_Ch10_Exercise103Repair_exercise_10_3_critical_regular
import Theorems.hex_f9.hex_72.Thm_Kyprianou_Ch10_Exercise103Repair_exercise_10_3_extended_logarithmic_moment

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution : Kyprianou.Ch10.Exercise103Repair.FullExercise := by
  refine ⟨Kyprianou.Ch10.Draft.exercise_10_3_i,?_,?_,Kyprianou.Ch10.Draft.exercise_10_3_iv⟩
  · intro Ω m
    letI : MeasurableSpace Ω := m
    intro Y T hB hM hCd hCons hT hρ hk hDeriv hGrey x hx C hC hReg
    have hNonzero : ∃ θ : Time, Mechanism.psi T θ ≠ 0 := by
      by_contra! h
      have e : (fun r : ℝ => Mechanism.psi T r.toNNReal) = fun _ => 0 :=
        funext fun r => h r.toNNReal
      rw [e] at hDeriv
      have H : ∀ᶠ θ : Time in atTop, (1 : ℝ) ≤
          deriv (fun _ : ℝ => 0) (θ : ℝ) := (tendsto_atTop.1 hDeriv) 1
      obtain ⟨θ,hθ⟩ := H.exists
      norm_num at hθ
    have hNot : ¬ SupercriticalMechanism (Mechanism.psi T) := by
      rintro ⟨s,hs,hneg⟩
      rw [tendsto_nhds_unique hs hρ] at hneg
      exact (lt_irrefl (0 : EReal)) hneg
    have hGrow : Kyprianou.Ch10.StageD.MechanismGrows T := by
      rcases Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows T hk hNot with hZero | hG
      · obtain ⟨θ,hθ⟩ := hNonzero
        exact (hθ (hZero θ)).elim
      · exact hG
    exact Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular
      Y T hB hM hCd hT hk hρ hGrow hGrey x hx C hC hReg
  · intro T ρ hk hρ hp
    exact Kyprianou.Ch10.Exercise103Repair.exercise_10_3_extended_logarithmic_moment T hk ρ hρ hp
