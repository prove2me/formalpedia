-- Prove2me | solution 1 for GlobalTheory.StdLatDeg.gram_sub_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:31:31.037433+00:00
-- url     : https://prove2.me/submissions/e4995436-2e56-4c90-bc53-2c4acc391f41

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Theorems.hex_2b.hex_42.Thm_GlobalTheory_StdLatDeg_coord_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.StdLatDeg.coord_apply

set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.StdLatDeg
theorem _root_.solution {n : ℕ} (i : Fin n) (σ : K →+* ℂ) {r : ℕ} (v : Fin r → Fin n → K) :
    ((stdHerm K n).gram σ v - (stdHerm K 1).gram σ (coord K i ∘ v)).PosSemidef := by
  classical
  let M : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun k a => if k = i then 0 else σ (v a k)
  have h := Matrix.posSemidef_conjTranspose_mul_self M
  convert h using 1
  ext a b
  simp only [Matrix.sub_apply, HermFam.gram, stdHerm, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, M, Function.comp_apply, coord_apply, Finset.univ_unique,
    Finset.sum_singleton]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [if_true, mul_zero, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [if_neg (Finset.ne_of_mem_erase hk), if_neg (Finset.ne_of_mem_erase hk)]
  rfl
end GlobalTheory.StdLatDeg
