-- Prove2me | solution 1 for ExoticMean.exists_strong_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:10.883137+00:00
-- url     : https://prove2.me/submissions/272214d3-b5ab-488c-9513-69baeb911970

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_d9.hex_84.Thm_ExoticMean_translate_zero
public import Theorems.hex_b5.hex_c8.Thm_ExoticMean_translate_add
public import Theorems.hex_f1.hex_19.Thm_ExoticMean_norm_translate
public import Theorems.hex_c8.hex_e5.Thm_ExoticMean_translate_one
public import Theorems.hex_5e.hex_1e.Thm_ExoticMean_translate_mem_vanishing
public import Theorems.hex_f8.hex_7c.Thm_ExoticMean_constant_separation
public import Theorems.hex_7b.hex_aa.Thm_ExoticMean_positive_of_norm_le_one
public import Theorems.hex_ec.hex_eb.Thm_ExoticMean_HahnBanach_exists_invariant_extension


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution :
    ∃ m : LinftyPer →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ Positive m.toLinearMap ∧ m one = 1 ∧
      (∀ a f, m (translate a f) = m f) ∧
      ∀ v ∈ vanishingOnDenseOpen, m v = 0 := by
  let R : HahnBanach.Action LinftyPer :=
    { T := translate
      zero_apply := translate_zero
      add_apply := translate_add
      bound := fun a f => (norm_translate a f).le }
  obtain ⟨m, hm, h1, hV, hT⟩ :=
    HahnBanach.exists_invariant_extension R one vanishingOnDenseOpen
      translate_one translate_mem_vanishing constant_separation
  exact ⟨m, hm, positive_of_norm_le_one m hm h1, h1, hT, hV⟩
end ExoticMean
