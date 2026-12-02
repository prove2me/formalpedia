-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_increment_integral_via_ftc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:54.551826+00:00
-- url     : https://prove2.me/submissions/51a1f32f-e4c7-497a-b839-76decb25864a

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_42.hex_ca.Thm_UnitaryProducts_PaperProof_unified_increment_norm_integral_chain

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F J)
    (hbound : ∀ s ∈ J, ‖derivWithin F J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    ‖F b - F a‖ ≤ ∫ s in a..b, g s := by
  have hsub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hc : ContinuousOn (fun s ↦ ‖derivWithin F J s‖) J :=
    (hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have hiF : IntervalIntegrable (fun s ↦ ‖derivWithin F J s‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mono hsub
  have hig : IntervalIntegrable g volume a b := hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact hsub)
  obtain ⟨heq, hnorm⟩ := unified_increment_norm_integral_chain hF ha hb hab
  rw [heq]
  exact hnorm.trans (intervalIntegral.integral_mono_on (μ := volume)
    hab hiF hig (fun s hs ↦ hbound s (hsub hs)))
end UnitaryProducts.PaperProof
