-- Prove2me | solution 1 for RoundedPotentials.Main.minimum_energy_exists
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:42.499282+00:00
-- url     : https://prove2.me/submissions/879e1b90-e9a9-4fd4-abb4-247baa51dd2f

import Mathlib
import Definitions.hex_47.hex_f9.Def_RoundedPotentials_Main_EnergyResidual

open RoundedPotentials.Main
open scoped BigOperators

theorem solution {n W : ℕ} (I : Instance n W) (b : Fin n → ℝ)
    (hb : ∃ g : Assignment n, CapacityFeasible I g ∧ HasExcess g b) :
    ∃ f : Assignment n, MinimumEnergy I b f := by
  have hbox : IsCompact {f : Assignment n | CapacityFeasible I f} := by
    have heq : {f : Assignment n | CapacityFeasible I f} =
        Set.Icc (0 : Assignment n) (fun u v => (capNat I u v : ℝ)) := by
      ext f
      exact ⟨fun h => ⟨fun u v => (h u v).1, fun u v => (h u v).2⟩,
        fun h u v => ⟨h.1 u v, h.2 u v⟩⟩
    rw [heq]
    exact isCompact_Icc
  have coord (u v : Fin n) : Continuous (fun f : Assignment n => f u v) :=
    (continuous_apply v).comp (continuous_apply u)
  have hclosed : IsClosed {f : Assignment n | HasExcess f b} := by
    unfold HasExcess
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    unfold excess
    exact (continuous_finsetSum _ fun u _ => coord v u).sub
      (continuous_finsetSum _ fun u _ => coord u v)
  have henergy : Continuous (energy I) := by
    unfold energy
    refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
    by_cases h : 0 < capNat I u v
    · simp only [if_pos h]
      exact ((coord u v).pow 2).div_const _
    · simp only [if_neg h]
      exact continuous_const
  obtain ⟨f, hf, hmin⟩ :=
    (hbox.inter_right hclosed).exists_isMinOn hb henergy.continuousOn
  exact ⟨f, hf.1, hf.2, fun g hg hgb => isMinOn_iff.mp hmin g ⟨hg, hgb⟩⟩
