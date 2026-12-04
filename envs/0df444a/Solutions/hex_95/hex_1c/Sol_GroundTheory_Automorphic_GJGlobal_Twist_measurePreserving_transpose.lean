-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Twist.measurePreserving_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:09.485179+00:00
-- url     : https://prove2.me/submissions/24066204-9b4c-4f68-8e6e-83aae4412548

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Theorems.hex_42.hex_d8.Thm_GroundTheory_Automorphic_GJMatrix_measurePreserving_matrixCoord
import Theorems.hex_bb.hex_29.Thm_GroundTheory_Automorphic_GJMatrix_measurePreserving_matrixCoordT
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution :
    MeasurePreserving (fun x : Matrix (Fin n) (Fin n) 𝔸[K] => xᵀ) (adelicMatrixMeasure K n)
      (adelicMatrixMeasure K n) := by
  set e := (MeasurableEquiv.curry (Fin n) (Fin n) 𝔸[K]).symm
  have he : MeasurePreserving e (adelicMatrixMeasure K n)
      (Measure.pi fun _ : Fin n × Fin n => adeleMeasure K) :=
    measurePreserving_matrixCoord (n := Fin n) (adeleMeasure K)
  have hT := measurePreserving_matrixCoordT (n := Fin n) (adeleMeasure K)
  have h : (fun x : Matrix (Fin n) (Fin n) 𝔸[K] => xᵀ) = e.symm ∘ matrixCoordT := by
    funext x i j
    rfl
  rw [h]
  exact (he.symm e).comp hT
end GroundTheory.Automorphic.GJGlobal.Twist
