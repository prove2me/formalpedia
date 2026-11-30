-- Prove2me | solution 1 for OAI.BalancedTransport.Geometry.loadingVelocity_supported
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T05:55:10.105342+00:00
-- url     : https://prove2.me/submissions/2198187c-2c69-4a58-be18-70c8d60c706d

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

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology
open Filter Set
theorem h45_curl_zero (A : Space → Space) (x : Space) (h : ∀ᶠ y in 𝓝 x, A y = 0) :
    curl A x = 0 := by
  have hk : ∀ k, (fun y => A y k) =ᶠ[𝓝 x] fun _ => (0:ℝ) := fun k => by
    filter_upwards [h] with y hy
    simp [hy]
  unfold curl pd
  rw [(hk 0).fderiv_eq, (hk 1).fderiv_eq, (hk 2).fderiv_eq]
  ext i
  fin_cases i <;> simp

theorem solution (z : Space) {η : ℝ} (hη : 0 < η) :
    SpatiallySupported (loadingSupport z η) (loadingVelocity z η) := by
  intro t x hx
  simp only [loadingSupport, mem_closedEnlargement, not_forall, not_and_or, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  have hs0 : 0 ≤ loadingSwitch t := Real.smoothTransition.nonneg _
  have hs1 : loadingSwitch t ≤ 1 := Real.smoothTransition.le_one _
  let p : Space := lowerEndpoint fixedLabel (loadingCenter z) (fun _ => 1) t
  have hpi : p i = loadingSwitch t * (z i - fixedLabel i) + fixedLabel i := by
    simp [p, lowerEndpoint, loadingCenter]
  have hlo : min (fixedLabel i) (z i) ≤ p i := by
    rw [hpi]
    rcases le_total (fixedLabel i) (z i) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hhi : p i ≤ max (fixedLabel i) (z i) := by
    rw [hpi]
    rcases le_total (fixedLabel i) (z i) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hcut : ∀ᶠ y in 𝓝 x, boxCutoff p p η y = 0 := by
    rcases hi with h | h
    · have hm : {y : Space | y i < p i - 2 * η} ∈ 𝓝 x :=
        (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by show x i < p i - 2 * η; linarith)
      filter_upwards [hm] with y hy
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      apply div_nonpos_of_nonpos_of_nonneg _ hη.le
      linarith
    · have hm : {y : Space | p i + 2 * η < y i} ∈ 𝓝 x :=
        (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (by show p i + 2 * η < x i; linarith)
      filter_upwards [hm] with y hy
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Real.smoothTransition.zero_of_nonpos (x := (p i + 2 * η - y i) / η), mul_zero]
      apply div_nonpos_of_nonpos_of_nonneg _ hη.le
      linarith
  show localizedAffine p p _ _ _ η x = 0
  unfold localizedAffine
  apply h45_curl_zero
  filter_upwards [hcut] with y hy
  simp [hy]

