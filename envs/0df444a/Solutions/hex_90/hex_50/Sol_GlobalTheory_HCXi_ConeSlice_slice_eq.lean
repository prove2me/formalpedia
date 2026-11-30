-- Prove2me | solution 1 for GlobalTheory.HCXi.ConeSlice.slice_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:58:37.089804+00:00
-- url     : https://prove2.me/submissions/dc7e2f8d-c724-405e-b542-e1779686d90e

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralHyperboloidFibrationStatement
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralGaussianHyperboloidFiber
import Theorems.hex_8c.hex_98.Thm_GlobalTheory_HCXi_ConeSlice_normSq_det
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_HCXi_ConeSlice_continuous_slice
import Theorems.hex_73.hex_90.Thm_GlobalTheory_HCXi_ConeSlice_lintegral_slice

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
theorem _root_.solution {k : ℕ} {g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hg : gᴴ * sgnMat k * g = sgnMat k) {τ : ℝ} (hτ : 0 ≤ τ) : slice g τ = slice (k := k) 1 τ := by
  have hd : g.det ≠ 0 := fun h => by simpa [h] using normSq_det hg
  have c1 := continuous_slice hd
  have c2 := continuous_slice (k := k) (g := 1) (by simp)
  have hae : slice g =ᵐ[volume.restrict (Set.Ioi 0)] slice (k := k) 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite c1.measurable c2.measurable
      fun s hs _ => ?_
    have h := lintegral_slice hg (s.indicator 1) (measurable_one.indicator hs)
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    convert h using 2 <;> ext t <;> by_cases ht : t ∈ s <;> simp [ht]
  have h := (Measure.eqOn_open_of_ae_eq hae isOpen_Ioi c1.continuousOn c2.continuousOn).closure c1 c2
  rw [closure_Ioi] at h
  exact h hτ
end GlobalTheory.HCXi.ConeSlice
