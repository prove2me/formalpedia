-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.sum_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:16.422744+00:00
-- url     : https://prove2.me/submissions/be3d00f6-c633-45ae-b8e3-57d57d5e7094

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_57.hex_7d.Thm_GlobalTheory_KZ_HeckeComm_bezout
import Theorems.hex_08.hex_0d.Thm_GlobalTheory_KZ_HeckeComm_PP_cancel
import Theorems.hex_f6.hex_f6.Thm_GlobalTheory_KZ_HeckeComm_mul_right_cancel_det
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_KZ_HeckeComm_sum_match
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_3f.hex_17.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_mul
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
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (p1 p2 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hcop : IsCoprime (p1 : ℤ) (p2 : ℤ))
    (r1 : ι → M₂) (r2 : κ → M₂) (hd1 : ∀ i, (r1 i).det = p1) (hd2 : ∀ k, (r2 k).det = p2)
    (hP1 : ∀ i, PP N l (r1 i)) (hP2 : ∀ k, PP N l (r2 k))
    (dis1 : ∀ i i' (h : SL(2, ℤ)), (h : M₂) * r1 i = r1 i' → i = i')
    (dis2 : ∀ k k' (h : SL(2, ℤ)), (h : M₂) * r2 k = r2 k' → k = k')
    (com1 : ∀ m : M₂, m.det = p1 → PP N l m → ∃ i, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ m = (g : M₂) * r1 i)
    (rf2 : ∀ m : M₂, (p2 : ℤ) ∣ m.det → PP N l m → ∃ k, ∃ y : M₂, m = y * r2 k)
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    ∑ i, ∑ k, X.act l (r2 k * r1 i) b = ∑ i, ∑ k, X.act l (r1 i * r2 k) b := by
  have hp1' : (p1 : ℤ) ≠ 0 := by exact_mod_cast hp1.ne'
  have hp2' : (p2 : ℤ) ≠ 0 := by exact_mod_cast hp2.ne'
  have ex : ∀ x : ι × κ, ∃ y : ι × κ, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧
      r2 x.2 * r1 x.1 = (g : M₂) * (r1 y.1 * r2 y.2) := by
    rintro ⟨i, k⟩
    have hPm : PP N l (r2 k * r1 i) := congruenceCondition_mul (hP2 k) (hP1 i)
    obtain ⟨k', y, hy⟩ := rf2 (r2 k * r1 i) (by rw [det_mul, hd1, hd2]; exact dvd_mul_right _ _) hPm
    have hdy : y.det = p1 := by
      have := congrArg Matrix.det hy
      simp only [det_mul, hd1, hd2] at this
      exact mul_right_cancel₀ hp2' (by linarith)
    have hPy : PP N l y := PP_cancel (hy ▸ hPm) (hP2 k')
    obtain ⟨i', g, hg, hg'⟩ := com1 y hdy hPy
    exact ⟨(i', k'), g, hg, by rw [hy, hg', Matrix.mul_assoc]⟩
  have hdis : ∀ x x' : ι × κ, ∀ h : SL(2, ℤ), (h : M₂) * (r2 x.2 * r1 x.1) = r2 x'.2 * r1 x'.1 → x = x' := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h H
    dsimp only at H
    rw [← Matrix.mul_assoc] at H
    obtain ⟨g, hg⟩ := bezout (p2 : ℤ) (p1 : ℤ) hcop.symm hp1' _ _ _ _
      (by rw [det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul, hd2]) (hd2 k') (hd1 i) (hd1 i') H
    have hii : i = i' := dis1 i i' g hg
    subst hii
    have hkk : k = k' := dis2 k k' h (mul_right_cancel_det (by rw [hd1]; exact hp1') H)
    subst hkk; rfl
  have := sum_match X N l (fun x : ι × κ => r2 x.2 * r1 x.1) (fun x => r1 x.1 * r2 x.2)
    (fun x => by rw [det_mul, hd1, hd2]; positivity) hdis ex b hb
  simpa only [Fintype.sum_prod_type] using this
end GlobalTheory.KZ.HeckeComm
