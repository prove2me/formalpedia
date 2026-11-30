-- Prove2me | solution 1 for OAI.BalancedTransport.Geometry.exists_expansion
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T05:50:06.366023+00:00
-- url     : https://prove2.me/submissions/4b03acb3-4111-4b58-b370-3df51ac0db0e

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
import Definitions.hex_51.hex_4a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Motion
import Definitions.hex_ca.hex_79.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Parking
import Definitions.hex_24.hex_5d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Deformation
import Definitions.hex_0a.hex_7e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryMotion
import Definitions.hex_71.hex_1f.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryCalculus

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open Set
variable {ι : Type*} [Fintype ι]


theorem solution {a b : ι → Space} (ha : Function.Injective a)
    (hb : Function.Injective b) {D R : ℝ} (hD : 0 ≤ D) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ R + 2 ≤ Λ ∧
      CenterSeparated (fun i k => Λ * a i k) D ∧
      CenterSeparated (fun i k => Λ * b i k) D := by
  classical
  have key : ∀ p : ι × ι, ∃ e : ℝ, 0 < e ∧ (p.1 ≠ p.2 → (∃ k, e ≤ |a p.1 k - a p.2 k|) ∧ ∃ k, e ≤ |b p.1 k - b p.2 k|) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h' => absurd hij h'⟩
    · have h1 : a i ≠ a j := fun h => hij (ha h)
      have h2 : b i ≠ b j := fun h => hij (hb h)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp h1
      obtain ⟨l, hl⟩ := Function.ne_iff.mp h2
      exact ⟨min |a i k - a j k| |b i l - b j l|,
        lt_min (abs_pos.mpr (sub_ne_zero.mpr hk)) (abs_pos.mpr (sub_ne_zero.mpr hl)),
        fun _ => ⟨⟨k, min_le_left _ _⟩, ⟨l, min_le_right _ _⟩⟩⟩
  choose e he hsep using key
  let S : Finset ℝ := insert 1 (Finset.univ.image e)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hδpos : 0 < S.min' hS := by
    have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h1
      rw [← hp]; exact he p
  have hle : ∀ p, S.min' hS ≤ e p := fun p =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hDd : 0 ≤ D / S.min' hS := div_nonneg hD hδpos.le
  have hm1 := le_max_left 1 (R+2)
  have hm2 := le_max_right 1 (R+2)
  have hΛ : D / S.min' hS < max 1 (R+2) + D / S.min' hS + 1 := by linarith
  have hΛ0 : 0 ≤ max 1 (R+2) + D / S.min' hS + 1 := by linarith
  have hD1 : D < (max 1 (R+2) + D / S.min' hS + 1) * S.min' hS := (div_lt_iff₀ hδpos).mp hΛ
  refine ⟨max 1 (R+2) + D / S.min' hS + 1, by linarith, by linarith, ?_, ?_⟩
  · intro i j hij
    obtain ⟨k, hk⟩ := (hsep (i,j) hij).1
    refine ⟨k, ?_⟩
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg hΛ0]
    calc D < _ := hD1
      _ ≤ _ * e (i,j) := mul_le_mul_of_nonneg_left (hle (i,j)) hΛ0
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hΛ0
  · intro i j hij
    obtain ⟨k, hk⟩ := (hsep (i,j) hij).2
    refine ⟨k, ?_⟩
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg hΛ0]
    calc D < _ := hD1
      _ ≤ _ * e (i,j) := mul_le_mul_of_nonneg_left (hle (i,j)) hΛ0
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hΛ0

