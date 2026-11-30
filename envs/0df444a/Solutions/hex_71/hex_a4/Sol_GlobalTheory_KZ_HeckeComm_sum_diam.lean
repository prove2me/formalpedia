-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.sum_diam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:13.617204+00:00
-- url     : https://prove2.me/submissions/a701521c-e3c7-4e4a-a342-e9fc58579d91

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_10.hex_3c.Thm_GlobalTheory_KZ_HeckeComm_PP_conj
import Theorems.hex_b9.hex_47.Thm_GlobalTheory_KZ_HeckeComm_inv_mul_self
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_KZ_HeckeComm_sum_match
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
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] {ι : Type} [Fintype ι] (p : ℕ) (hp : 0 < p)
    (r : ι → M₂) (hd : ∀ i, (r i).det = p) (hP : ∀ i, PP N l (r i))
    (dis : ∀ i i' (h : SL(2, ℤ)), (h : M₂) * r i = r i' → i = i')
    (com : ∀ m : M₂, m.det = p → PP N l m → ∃ i, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ m = (g : M₂) * r i)
    (d : ℕ) (σ : SL(2, ℤ)) (hσ : IsDiam N l d σ)
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    ∑ i, X.act l ((σ : M₂) * r i) b = ∑ i, X.act l (r i * σ) b := by
  have ex : ∀ i, ∃ j, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ (σ : M₂) * r i = (g : M₂) * (r j * σ) := by
    intro i
    have hdm : ((σ : M₂) * r i * ((σ⁻¹ : SL(2, ℤ)) : M₂)).det = p := by
      rw [det_mul, det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.det_coe, hd]; ring
    obtain ⟨j, g, hg, he⟩ := com _ hdm (PP_conj N l d σ (r i) hσ (hP i))
    refine ⟨j, g, hg, ?_⟩
    calc (σ : M₂) * r i = (σ : M₂) * r i * (((σ⁻¹ : SL(2, ℤ)) : M₂) * σ) := by rw [inv_mul_self, Matrix.mul_one]
      _ = ((g : M₂) * r j) * σ := by rw [← he]; simp only [Matrix.mul_assoc]
      _ = (g : M₂) * (r j * σ) := Matrix.mul_assoc _ _ _
  have hdis : ∀ i i' (h : SL(2, ℤ)), (h : M₂) * ((σ : M₂) * r i) = (σ : M₂) * r i' → i = i' := by
    intro i i' h H
    apply dis i i' (σ⁻¹ * h * σ)
    calc ((σ⁻¹ * h * σ : SL(2, ℤ)) : M₂) * r i = ((σ⁻¹ : SL(2, ℤ)) : M₂) * ((h : M₂) * ((σ : M₂) * r i)) := by
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = ((σ⁻¹ : SL(2, ℤ)) : M₂) * ((σ : M₂) * r i') := by rw [H]
      _ = r i' := by rw [← Matrix.mul_assoc, inv_mul_self, Matrix.one_mul]
  exact sum_match X N l _ _ (fun i => by
    rw [det_mul, hd, Matrix.SpecialLinearGroup.det_coe, mul_one]; exact_mod_cast hp) hdis ex b hb
end GlobalTheory.KZ.HeckeComm
