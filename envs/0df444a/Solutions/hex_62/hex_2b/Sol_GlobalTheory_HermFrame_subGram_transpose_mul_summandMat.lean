-- Prove2me | solution 1 for GlobalTheory.HermFrame.subGram_transpose_mul_summandMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:07.353648+00:00
-- url     : https://prove2.me/submissions/ce80e2a5-8399-4ad6-a309-bc0be287373f

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
import Theorems.hex_ed.hex_9e.Thm_GlobalTheory_HermFrame_mul_summandMat
import Theorems.hex_11.hex_b6.Thm_GlobalTheory_HermFrame_eq_summandMat_mul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]
variable {e : m' ⊕ t ≃ m} {K : Matrix (m ⊕ l) (m ⊕ l) ℂ} {K' : Matrix (m' ⊕ l) (m' ⊕ l) ℂ}
namespace GlobalTheory.HermFrame
theorem _root_.solution
    (hK : K.submatrix (Sum.map (fun a => e (Sum.inl a)) id)
      (Sum.map (fun a => e (Sum.inl a)) id) = K')
    (h0 : ∀ (a : m' ⊕ l) (b : t), K (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧
      K (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) :
    (subGram K)ᵀ * summandMat e = summandMat e * (subGram K')ᵀ := by
  refine eq_summandMat_mul e (fun c a => ?_) fun b a => ?_
  · rw [mul_summandMat, ← hK]; rfl
  · rw [mul_summandMat]; exact (h0 (Sum.inl a) b).1
end GlobalTheory.HermFrame
