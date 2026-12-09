-- Prove2me | solution 1 for Noba2021.Bridges.nestedBarrierCashOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:44:48.143784+00:00
-- url     : https://prove2.me/submissions/667a423d-bdd0-4464-9252-719ff8be3982

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x : ℝ) (ha : Eligible M a) (hab : a ≤ b) :
    let π := barrier M a x
    let ρ := barrier M b x
    ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω-ρ.L t ω) ∧
      Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      ∀ t, ρ.L t ω ≤ π.L t ω ∧ ρ.R t ω ≤ π.R t ω ∧
        0 ≤ reserve M x ρ t ω-reserve M x π t ω ∧
        reserve M x ρ t ω-reserve M x π t ω ≤ b-a := by
  dsimp only
  rcases lt_or_eq_of_le hab with h|rfl
  · have hb : 0 < b := (ha.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)).trans_lt h
    have H := Noba2021.barrier_perturbation P F M a b x ha h
    have ha0 := Noba2021.Bridges.barrierTimeZeroClip M a x _ (Noba2021.reflection_exists P F M a x ha).1
    have hb0 := Noba2021.Bridges.barrierTimeZeroClip M b x _ (Noba2021.reflection_exists P F M b x (Or.inl hb)).1
    filter_upwards [H,ha0,hb0] with ω ho hA hB
    refine ⟨ho.1,ho.2.1,fun t => ⟨?_,?_,ho.2.2 t⟩⟩
    · have hL : 0 ≤ (barrier M a x).L 0 ω-(barrier M b x).L 0 ω := by
        rw [hA.1,hB.1]
        exact sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left hab _))
      exact sub_nonneg.mp (hL.trans (ho.1 (show (0:ℝ≥0) ≤ t from bot_le)))
    · have hR : 0 ≤ (barrier M a x).R 0 ω-(barrier M b x).R 0 ω := by
        rw [hA.2,hB.2,sub_self]
      exact sub_nonneg.mp (hR.trans (ho.2.1 (show (0:ℝ≥0) ≤ t from bot_le)))
  · filter_upwards with ω
    simp only [sub_self]
    exact ⟨monotone_const,monotone_const,fun _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩⟩
