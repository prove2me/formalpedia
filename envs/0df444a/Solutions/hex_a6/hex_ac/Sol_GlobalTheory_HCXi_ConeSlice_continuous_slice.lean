-- Prove2me | solution 1 for GlobalTheory.HCXi.ConeSlice.continuous_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:34:17.795418+00:00
-- url     : https://prove2.me/submissions/b38fd651-96dd-4c7a-a2b7-f3f27d11bf61

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralHyperboloidFibrationStatement
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralGaussianHyperboloidFiber
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_HCXi_ConeSlice_continuous_sqLen
import Theorems.hex_33.hex_58.Thm_GlobalTheory_HCXi_ConeSlice_continuous_mulVec
import Theorems.hex_d5.hex_fb.Thm_GlobalTheory_HCXi_ConeSlice_exists_lower
import Theorems.hex_78.hex_25.Thm_GlobalTheory_HCXi_ConeSlice_integrable_gauss
import Theorems.hex_37.hex_c7.Thm_GlobalTheory_HCXi_ConeSlice_continuous_pt
import Theorems.hex_b1.hex_a5.Thm_GlobalTheory_HCXi_ConeSlice_sqLen_le_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.ConeSlice
namespace GlobalTheory.HCXi.ConeSlice
theorem _root_.solution {k : ℕ} {g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hg : g.det ≠ 0) :
    Continuous (slice g) := by
  obtain ⟨c, hc, hle⟩ := exists_lower hg
  have hcont : Continuous (fun q : ℝ × ((Fin k → ℂ) × ℝ) =>
      ENNReal.ofReal (Real.exp (-sqLen (g *ᵥ pt q.1 q.2)))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_sqLen.comp ((continuous_mulVec g).comp continuous_pt)).neg)
  have hint : Integrable (fun p : (Fin k → ℂ) × ℝ => Real.exp (-(c * sqLen p.1)))
      (volume.restrict (Set.univ ×ˢ Set.Ioc 0 (2 * Real.pi))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (integrable_gauss hc).comp_fst _
  rw [continuous_iff_continuousAt]
  intro τ
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun p : (Fin k → ℂ) × ℝ => ENNReal.ofReal (Real.exp (-(c * sqLen p.1))))
    (Filter.Eventually.of_forall fun t => (hcont.comp (Continuous.prodMk_right t)).measurable)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun p => ?_)
    hint.lintegral_lt_top.ne
    (Filter.Eventually.of_forall fun p => (hcont.comp (Continuous.prodMk_left p)).continuousAt)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
  exact (mul_le_mul_of_nonneg_left (sqLen_le_pt t p) hc.le).trans (hle _)
end GlobalTheory.HCXi.ConeSlice
