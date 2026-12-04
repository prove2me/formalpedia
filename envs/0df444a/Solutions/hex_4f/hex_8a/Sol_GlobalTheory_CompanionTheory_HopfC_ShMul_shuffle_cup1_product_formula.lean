-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.ShMul.shuffle_cup1_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:01:11.276884+00:00
-- url     : https://prove2.me/submissions/1d964286-e4fe-4752-99c4-b77a402d718d

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_6f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegree
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_CompanionTheory_HopfC_bv_congr
import Theorems.hex_65.hex_1f.Thm_GlobalTheory_CompanionTheory_HopfC_bv_pr
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_CompanionTheory_HopfC_prB_bv
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ShMul
namespace GlobalTheory.CompanionTheory.HopfC.ShMul
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (n : ℕ)
    (u : Cn (box F) 1) (w : Cn (box F) (n + 1)) :
    Sh F (n + 1) (cup1 (box F) (n + 1) u w) =
      bv F OrderHom.id (cst 1 0) u * bv F (cst (n + 1) 1) OrderHom.id w -
        bv F (cst 1 0) (fr n) u * prB F (dl 0) (Sh F n w) := by
  have a1 : bv F (sI (0 : Fin (n + 1 + 1))) (Fin.predAboveOrderHom 0) (pr (box F) (fr (n + 1)) u) =
      bv F OrderHom.id (cst 1 0) u := by
    rw [bv_pr]
    exact bv_congr (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) u
  have a2 : bv F (sI (0 : Fin (n + 1 + 1))) (Fin.predAboveOrderHom 0) (pr (box F) (dl 0) w) =
      bv F (cst (n + 1) 1) OrderHom.id w := by
    rw [bv_pr]
    exact bv_congr (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) w
  have b1 : ∀ j : Fin (n + 1), bv F (sI j.succ) (Fin.predAboveOrderHom j.succ) (pr (box F) (fr (n + 1)) u) =
      bv F (cst 1 0) (fr n) u := fun j ↦ by
    rw [bv_pr]
    exact bv_congr (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) u
  have b2 : ∀ j : Fin (n + 1), bv F (sI j.succ) (Fin.predAboveOrderHom j.succ) (pr (box F) (dl 0) w) =
      prB F (dl 0) (bv F (sI j) (Fin.predAboveOrderHom j) w) := fun j ↦ by
    rw [bv_pr, prB_bv]
    exact bv_congr (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) (fun t ↦ by (apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, OrderHom.id_coe, id_eq, val_dl, val_fr, cst_apply, val_sI, val_predAbove, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind)) w
  simp only [Sh, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, cup1_apply, map_mul, map_sum,
    map_smul]
  rw [Fin.sum_univ_succ]
  simp only [a1, a2, b1, b2, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Finset.mul_sum, mul_smul_comm]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [pow_succ]
end GlobalTheory.CompanionTheory.HopfC.ShMul
