-- Prove2me | solution 1 for OAI.BalancedTransport.Geometry.repeatTemplate_jointSmooth
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T05:51:18.418976+00:00
-- url     : https://prove2.me/submissions/12c7ae14-ec9b-4550-8f8c-b91b508f3f1c

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms
import Definitions.hex_6b.hex_20.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ComputabilityRules
import Definitions.hex_17.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineRecursion
import Definitions.hex_23.hex_96.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FiniteSimulator
import Definitions.hex_46.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_UniversalInput
import Definitions.hex_50.hex_45.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericBounds
import Definitions.hex_62.hex_61.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericEvaluation
import Definitions.hex_97.hex_cc.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericDifferentiation
import Definitions.hex_1c.hex_4c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericScopes
import Definitions.hex_be.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericJets
import Definitions.hex_bf.hex_d5.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericAlgebra
import Definitions.hex_54.hex_c7.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Elementary
import Definitions.hex_71.hex_72.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergyCurve
import Definitions.hex_48.hex_07.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Sobolev
import Definitions.hex_da.hex_26.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergySlice
import Definitions.hex_8e.hex_5c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Loading
import Definitions.hex_9a.hex_0d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Periodic

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology NNReal
open Filter Set
theorem h45_rep_eq {v : Velocity} (hc : TimeCollars v) {t : ℝ} {n : ℤ}
    (ht : t - n ∈ Ioo (-1 / 4 : ℝ) (5 / 4)) (x : Space) :
    repeatTemplate v t x = v (t - n) x := by
  unfold repeatTemplate
  rw [tsum_eq_single n]
  intro m hm
  obtain ⟨h1, h2⟩ := ht
  rcases lt_or_gt_of_ne hm with h | h
  · have h3 : (m:ℝ) ≤ n - 1 := by
      have := Int.le_sub_one_of_lt h
      exact_mod_cast this
    rw [hc (t - m) (Or.inr (by linarith))]; rfl
  · have h3 : (n:ℝ) + 1 ≤ m := by
      have := Int.add_one_le_of_lt h
      exact_mod_cast this
    rw [hc (t - m) (Or.inl (by linarith))]; rfl

theorem solution {v : Velocity} (hv : JointSmooth v) (hc : TimeCollars v) :
    JointSmooth (repeatTemplate v) := by
  unfold JointSmooth
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t0, x0⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => Function.uncurry v (p.1 - (⌊t0⌋ : ℝ), p.2)) :=
    hv.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  apply hsm.contDiffAt.congr_of_eventuallyEq
  have hU : {p : ℝ × Space | t0 - 1/4 < p.1 ∧ p.1 < t0 + 1/4} ∈ 𝓝 (t0, x0) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    · simp only [Set.mem_setOf_eq]; constructor <;> linarith
  filter_upwards [hU] with p hp
  obtain ⟨p1, p2⟩ := p
  simp only [Function.uncurry_apply_pair]
  apply h45_rep_eq hc
  have := Int.floor_le t0
  have := Int.lt_floor_add_one t0
  simp only [Set.mem_setOf_eq] at hp
  constructor <;> linarith [hp.1, hp.2]

