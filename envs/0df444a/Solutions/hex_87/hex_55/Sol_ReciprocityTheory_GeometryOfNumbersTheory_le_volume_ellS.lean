-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.le_volume_ellS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:52.76913+00:00
-- url     : https://prove2.me/submissions/16fa3b29-e56c-4e7c-bc89-d5bd197b32bc

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
import Theorems.hex_e2.hex_ee.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gramR_posDef
import Theorems.hex_9d.hex_6e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_volume_ellS
import Theorems.hex_67.hex_54.Thm_ReciprocityTheory_GeometryOfNumbersTheory_le_volume_ellipsoidC
import Theorems.hex_ad.hex_17.Thm_ReciprocityTheory_GeometryOfNumbersTheory_le_volume_ellipsoidR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} (hr : 0 < r) {v : Fin r → V}
    (hli : LinearIndependent K v) {R : ℝ} (hR : 0 < R) :
    (∏ w, (2 * R / Real.sqrt r) ^ r / Real.sqrt (gramR h v w).det) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (2 * R ^ 2 / r) ^ r / (h.gram w.1.embedding v).det.re ≤
      (volume (ellS h v R)).toReal := by
  rw [volume_ellS h hli R]
  have ha : ∀ w : {w : InfinitePlace K // w.IsReal},
      0 ≤ (2 * R / Real.sqrt r) ^ r / Real.sqrt (gramR h v w).det := fun w => by positivity
  have hb : ∀ w : {w : InfinitePlace K // w.IsComplex},
      0 ≤ (2 * R ^ 2 / r) ^ r / (h.gram w.1.embedding v).det.re := fun w => by
    have hd : 0 < (h.gram w.1.embedding v).det.re := by
      simpa using (Complex.lt_def.mp (gram_posDef h w.1.embedding hli).det_pos).1
    exact div_nonneg (by positivity) hd.le
  apply mul_le_mul
  · exact Finset.prod_le_prod (fun w _ => ha w)
      (fun w _ => le_volume_ellipsoidR (gramR_posDef h hli w) hR)
  · exact Finset.prod_le_prod (fun w _ => hb w)
      (fun w _ => le_volume_ellipsoidC (gram_posDef h w.1.embedding hli) hR)
  · exact Finset.prod_nonneg fun w _ => hb w
  · exact Finset.prod_nonneg fun w _ => ENNReal.toReal_nonneg
end ReciprocityTheory.GeometryOfNumbersTheory
