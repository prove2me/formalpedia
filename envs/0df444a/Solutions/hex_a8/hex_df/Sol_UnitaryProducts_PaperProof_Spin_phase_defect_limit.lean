-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.phase_defect_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:01.135836+00:00
-- url     : https://prove2.me/submissions/2a9323e8-4b12-4da9-815f-1b795be5ee72

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_d7.hex_03.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_rationalized
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
      (Real.sqrt (a ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - a * T / 2))
      atTop (𝓝 (θ ^ 2 / (4 * a))) := by
  have hzero : Tendsto (fun T : ℕ ↦ θ / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat θ
  have hroot : Tendsto (fun T : ℕ ↦ Real.sqrt (a ^ 2 + (θ / (T : ℝ)) ^ 2))
      atTop (𝓝 a) := by
    have harg : Tendsto (fun T : ℕ ↦ a ^ 2 + (θ / (T : ℝ)) ^ 2)
        atTop (𝓝 (a ^ 2)) := by
      simpa using (tendsto_const_nhds (x := a ^ 2)).add (hzero.pow 2)
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp harg
    rw [Real.sqrt_sq ha.le] at hs
    exact hs
  have hlim : Tendsto (fun T : ℕ ↦ θ ^ 2 /
      (2 * (Real.sqrt (a ^ 2 + (θ / (T : ℝ)) ^ 2) + a))) atTop
      (𝓝 (θ ^ 2 / (2 * (a + a)))) :=
    tendsto_const_nhds.div ((hroot.add_const a).const_mul 2)
      (by positivity : 2 * (a + a) ≠ 0)
  have heq : (fun T : ℕ ↦ (T : ℝ) *
      (Real.sqrt (a ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - a * T / 2)) =ᶠ[atTop]
      (fun T : ℕ ↦ θ ^ 2 / (2 * (Real.sqrt (a ^ 2 + (θ / (T : ℝ)) ^ 2) + a))) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact phase_defect_rationalized ha (by exact_mod_cast hT) θ
  simpa only [show 2 * (a + a) = 4 * a by ring] using hlim.congr' heq.symm
end UnitaryProducts.PaperProof.Spin
