-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.schwartzBruhatTensorPi_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:12.751051+00:00
-- url     : https://prove2.me/submissions/a0a8d251-b7fb-4bfa-b2b6-47b692ad8393

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_6a.hex_b2.Thm_GroundTheory_Automorphic_GJMatrix_infPartPi_algebraMap
import Theorems.hex_25.hex_a3.Thm_GroundTheory_Automorphic_GJMatrix_finPartPi_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution (φ : 𝓢(ι → mixedSpace K, ℂ))
    (g : (ι → 𝔸ᶠ[K]) → ℂ) (ξ : ι → K) :
    schwartzBruhatTensorPi φ g (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      φ (embPi K ξ) * g (fun i ↦ algebraMap K 𝔸ᶠ[K] (ξ i)) := by
  rw [schwartzBruhatTensorPi, infPartPi_algebraMap, finPartPi_algebraMap]
end GroundTheory.Automorphic.GJMatrix
