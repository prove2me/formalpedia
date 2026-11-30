-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.adelicChar_sum_mul_eq_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:25.376213+00:00
-- url     : https://prove2.me/submissions/e7b8b0fe-7b83-425a-85e5-20f840db952a

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_ba.hex_50.Thm_GroundTheory_Automorphic_GJMatrix_addChar_sum
import Theorems.hex_9a.hex_13.Thm_GroundTheory_Global_adelicChar_mul_eq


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
theorem _root_.solution (x y : ι → 𝔸[K]) :
    (adelicChar K (∑ i, x i * y i) : ℂ) =
      (𝐞 (-mixedPairingPi K (infPartPi x) (infPartPi y)) : ℂ) *
        (finiteAdelicChar K (∑ i, finPartPi x i * finPartPi y i) : ℂ) := by
  rw [addChar_sum, mixedPairingPi, ← Finset.sum_neg_distrib, addChar_sum (𝐞),
    addChar_sum (finiteAdelicChar K), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [adelicChar_mul_eq]
  rfl
end GroundTheory.Automorphic.GJMatrix
