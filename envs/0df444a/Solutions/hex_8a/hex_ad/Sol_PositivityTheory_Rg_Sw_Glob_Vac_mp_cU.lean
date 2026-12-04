-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.Vac.mp_cU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:29.795136+00:00
-- url     : https://prove2.me/submissions/dc2a2df3-1a53-4c9d-8d48-16e393b137f4

import Definitions.hex_4e.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacC
import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Theorems.hex_73.hex_c9.Thm_PositivityTheory_Rg_Sw_Glob_Vac_map_star_eq
import Theorems.hex_41.hex_7e.Thm_PositivityTheory_Rg_Sw_Glob_Vac_normSq_det_unitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.Vac
theorem _root_.solution {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun w : Fin n → ℂ => (U.map star) *ᵥ w) volume volume := by
  set L : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (Matrix.toLin' (U.map star)).restrictScalars ℝ with hLdef
  have hdet : LinearMap.det L = 1 := by
    rw [hLdef, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, map_star_eq,
      det_transpose, det_conjTranspose]
    show Complex.normSq (star U.det) = 1
    rw [Complex.star_def, Complex.normSq_conj, normSq_det_unitary hU]
  have hmeas : Measurable (fun w : Fin n → ℂ => (U.map star) *ᵥ w) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  refine ⟨hmeas, ?_⟩
  have h := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin n → ℂ)))
    (f := L) (by rw [hdet]; exact one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h
end PositivityTheory.Rg.Sw.Glob.Vac
