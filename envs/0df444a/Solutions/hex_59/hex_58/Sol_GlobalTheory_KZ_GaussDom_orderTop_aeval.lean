-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.orderTop_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:51:49.485812+00:00
-- url     : https://prove2.me/submissions/fc12fbf2-e39d-4f0e-ba62-deac9eb5daa5

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution {k : Type} [Field k] (J : HahnSeries ℚ k) (hJ : J.orderTop = ((-1 : ℚ) : WithTop ℚ)) :
    ∀ (n : ℕ) (Q : Polynomial k), Q ≠ 0 → Q.natDegree = n →
      (Polynomial.aeval J Q).orderTop = ((-(n : ℚ) : ℚ) : WithTop ℚ) := by
  intro n
  induction n with
  | zero =>
    intro Q hQ hn
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C, algS]
    have h0 : Q.coeff 0 ≠ 0 := by
      intro h; apply hQ
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h, map_zero]
    rw [HahnSeries.orderTop_single (by simpa using h0)]
    simp
  | succ n ih =>
    intro Q hQ hn
    have hd : Q.divX ≠ 0 := by
      intro h
      rw [Polynomial.divX_eq_zero_iff] at h
      rw [h, Polynomial.natDegree_C] at hn
      exact Nat.succ_ne_zero n hn.symm
    have hdn : Q.divX.natDegree = n := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hn]; rfl
    have hsplit := Polynomial.X_mul_divX_add Q
    have hR := ih Q.divX hd hdn
    rw [← hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hm : (J * Polynomial.aeval J Q.divX).orderTop = ((-((n + 1 : ℕ) : ℚ) : ℚ) : WithTop ℚ) := by
      rw [HahnSeries.orderTop_mul, hJ, hR, ← WithTop.coe_add]
      congr 1
      push_cast; ring
    rw [HahnSeries.orderTop_add_eq_left, hm]
    rw [hm, algS]
    refine lt_of_lt_of_le ?_ HahnSeries.orderTop_single_le
    exact WithTop.coe_lt_coe.2 (by push_cast; linarith)
end GlobalTheory.KZ.GaussDom
