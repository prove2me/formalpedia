-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Twist.map_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:05:09.829062+00:00
-- url     : https://prove2.me/submissions/80b15746-289a-4d30-8bff-61c1dce758d4

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Theorems.hex_b5.hex_e3.Thm_GroundTheory_Automorphic_GJGlobal_Twist_map_mul_right
import Theorems.hex_b4.hex_96.Thm_GroundTheory_Automorphic_GJGlobal_Twist_map_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist
namespace GroundTheory.Automorphic.GJGlobal.Twist
theorem _root_.solution (a b : GL (Fin n) 𝔸[K]) :
    (adelicMatrixMeasure K n).map
        (fun x => (a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K])) =
      ((invMod a * invMod b) ^ n) • adelicMatrixMeasure K n := by
  have hL : Measurable fun x : Matrix (Fin n) (Fin n) 𝔸[K] =>
      (a : Matrix (Fin n) (Fin n) 𝔸[K]) * x :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hR : Measurable fun x : Matrix (Fin n) (Fin n) 𝔸[K] =>
      x * (b : Matrix (Fin n) (Fin n) 𝔸[K]) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have h : (fun x : Matrix (Fin n) (Fin n) 𝔸[K] =>
      (a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K])) =
      (fun x => x * (b : Matrix (Fin n) (Fin n) 𝔸[K])) ∘
        (fun x => (a : Matrix (Fin n) (Fin n) 𝔸[K]) * x) := rfl
  rw [h, ← map_map hR hL, map_mul_left, Measure.map_smul, map_mul_right, smul_smul, mul_pow,
    mul_comm]
end GroundTheory.Automorphic.GJGlobal.Twist
