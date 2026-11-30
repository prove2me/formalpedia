-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.map_vecMul_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:45.720878+00:00
-- url     : https://prove2.me/submissions/f1f30a6f-e0f8-4322-8db6-c4765991a1a7

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Theorems.hex_51.hex_b5.Thm_GroundTheory_Automorphic_Adele2_measurable_vecMul
import Theorems.hex_3c.hex_8f.Thm_GroundTheory_Automorphic_Adele2_isAddHaarMeasure_map_vecMul
import Theorems.hex_95.hex_87.Thm_GroundTheory_Automorphic_Adele2_measurableSet_unitBall2
import Theorems.hex_e6.hex_73.Thm_GroundTheory_Automorphic_Adele2_adeleMeasure2_unitBall2_ne_top
import Theorems.hex_ff.hex_fd.Thm_GroundTheory_Automorphic_Adele2_adeleMeasure2_unitBall2_ne_zero
import Theorems.hex_11.hex_88.Thm_GroundTheory_Automorphic_Adele2_vecMul_mem_unitBall2_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {k : GL (Fin 2) 𝔸[K]}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K 2))) :
    (adeleMeasure2 K).map (fun x => x ᵥ* (k : Matrix (Fin 2) (Fin 2) 𝔸[K])) = adeleMeasure2 K := by
  set ν := (adeleMeasure2 K).map fun x => x ᵥ* (k : Matrix (Fin 2) (Fin 2) 𝔸[K])
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_map_vecMul k
  have h := isAddLeftInvariant_eq_smul ν (adeleMeasure2 K)
  set c := ν.addHaarScalarFactor (adeleMeasure2 K)
  have hS : ν unitBall2 = adeleMeasure2 K unitBall2 := by
    rw [map_apply (measurable_vecMul k) measurableSet_unitBall2]
    congr 1
    ext x
    exact vecMul_mem_unitBall2_iff hk x
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hS
    have h1 : (c : ℝ≥0∞) * adeleMeasure2 K unitBall2 = 1 * adeleMeasure2 K unitBall2 := by
      rw [one_mul]; exact hS
    exact (ENNReal.mul_left_inj adeleMeasure2_unitBall2_ne_zero adeleMeasure2_unitBall2_ne_top).1 h1
  rw [h]
  rw [show c = 1 from by exact_mod_cast hc, one_smul]
end GroundTheory.Automorphic.Adele2
