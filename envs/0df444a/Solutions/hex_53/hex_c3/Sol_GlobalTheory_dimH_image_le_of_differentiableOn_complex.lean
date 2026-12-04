-- Prove2me | solution 1 for GlobalTheory.dimH_image_le_of_differentiableOn_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:18:05.790482+00:00
-- url     : https://prove2.me/submissions/6634e6b5-31f1-4359-a505-305ea10f0894

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCover
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {d d' : ℕ} {U : Set (Fin d → ℂ)}
    {f : (Fin d → ℂ) → (Fin d' → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    dimH (f '' U) ≤ (Module.finrank ℝ (Fin d → ℂ) : ENNReal) := by
  set S : ℕ → Set (Fin d → ℂ) := fun n =>
    {x | ∀ y, dist y x < 1 / ((n : ℝ) + 1) → dist (f y) (f x) ≤ ((n : ℝ) + 1) * dist y x}
    with hS
  have hcov : f '' U ⊆ ⋃ n, f '' S n := by
    rintro _ ⟨x, hx, rfl⟩
    have hd : DifferentiableAt ℂ f x := (hf x hx).differentiableAt (hU.mem_nhds hx)
    obtain ⟨C, hC, hCw⟩ := hd.hasFDerivAt.isBigO_sub.exists_pos
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hCw.bound
    obtain ⟨n, hn⟩ := exists_nat_gt (max C (1 / ε))
    refine Set.mem_iUnion.2 ⟨n, x, ?_, rfl⟩
    intro y hy
    have hn1 : C < (n : ℝ) + 1 := by linarith [le_max_left C (1 / ε)]
    have hn2 : 1 / ε < (n : ℝ) + 1 := by linarith [le_max_right C (1 / ε)]
    have hy' : dist y x < ε := by
      refine lt_of_lt_of_le hy ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn2
      linarith
    have := hεb hy'
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖f y - f x‖ ≤ C * ‖y - x‖ := this
      _ ≤ ((n : ℝ) + 1) * ‖y - x‖ := by gcongr
  have hSn : ∀ n, dimH (f '' S n) ≤ dimH (S n) := by
    intro n
    apply dimH_image_le_of_locally_lipschitzOn
    intro x _
    refine ⟨((n : NNReal) + 1), S n ∩ Metric.ball x (1 / (2 * ((n : ℝ) + 1))),
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hab : dist a b < 1 / ((n : ℝ) + 1) := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      calc dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add h1 h2
        _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    have := hb.1 a hab
    simpa using this
  calc dimH (f '' U) ≤ dimH (⋃ n, f '' S n) := dimH_mono hcov
    _ = ⨆ n, dimH (f '' S n) := dimH_iUnion _
    _ ≤ dimH (Set.univ : Set (Fin d → ℂ)) :=
        iSup_le fun n => (hSn n).trans (dimH_mono (Set.subset_univ _))
    _ = _ := Real.dimH_univ_eq_finrank _
end GlobalTheory
