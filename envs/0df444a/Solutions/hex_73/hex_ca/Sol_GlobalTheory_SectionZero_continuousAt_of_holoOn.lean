-- Prove2me | solution 1 for GlobalTheory.SectionZero.continuousAt_of_holoOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:19.165729+00:00
-- url     : https://prove2.me/submissions/f9ddaeb2-ac2c-4a25-8d2e-d888909e1285

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.SectionZero
theorem _root_.solution (A : FinHolAtlas D Y) {U : Set Y} {f : Y → ℂ}
    (hf : A.HoloOn U f) {y₀ : Y} (hy₀ : y₀ ∈ U) : ContinuousAt f y₀ := by
  obtain ⟨j, hj⟩ := A.cover y₀
  have hz : A.chart j y₀ ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U :=
    ⟨(A.chart j).map_source hj, by simpa [(A.chart j).left_inv hj] using hy₀⟩
  have h1 : ContinuousAt (f ∘ (A.chart j).symm) (A.chart j y₀) :=
    (hf j _ hz).continuousAt
  have h2 : ContinuousAt ((f ∘ (A.chart j).symm) ∘ A.chart j) y₀ :=
    h1.comp ((A.chart j).continuousAt hj)
  refine h2.congr ?_
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with y hy
  simp [(A.chart j).left_inv hy]
end GlobalTheory.SectionZero
