-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_bound_of_primitive_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:44.689952+00:00
-- url     : https://prove2.me/submissions/d0dc5466-5d64-4f29-819d-656398115be2

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Theorems.hex_98.hex_04.Thm_UnitaryProducts_PaperProof_rotating_frame_bound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G U V S : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hS : EqOn S (frameIntegral K G V a) (Icc a b)) :
    |‖V b - U b‖ - ‖S b‖| ≤ ∫ t in a..b, ‖deriv S t * S t‖ := by
  have hpair := rotating_frame_bound hab hKr hGr hU hV
  have hnorm := hpair.1.trans hpair.2
  rw [← hS ⟨hab, le_rfl⟩] at hnorm
  refine hnorm.trans_eq ?_
  apply intervalIntegral.integral_congr_ae
  have hex : ({a, b} : Set ℝ).Countable := (Set.toFinite _).countable
  filter_upwards [hex.ae_notMem volume] with t ht hti
  rw [uIoc_of_le hab] at hti
  have htb : t ≠ b := fun h ↦ ht (by simp [h])
  have hti' : t ∈ Ioo a b := ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩
  have he : S =ᶠ[𝓝 t] frameIntegral K G V a :=
    Filter.eventually_of_mem (Icc_mem_nhds hti'.1 hti'.2) (fun _ hy ↦ hS hy)
  rw [he.deriv_eq, hS (Ioo_subset_Icc_self hti')]
end UnitaryProducts.PaperProof
