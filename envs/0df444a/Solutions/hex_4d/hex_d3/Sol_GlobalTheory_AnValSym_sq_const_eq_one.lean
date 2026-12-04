-- Prove2me | solution 1 for GlobalTheory.AnValSym.sq_const_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:54.093282+00:00
-- url     : https://prove2.me/submissions/a83e12aa-13fb-4d40-ae83-83464a9baa98

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancel
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInv
import Definitions.hex_4f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingPullbackPeriodRigid
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaConstSymmetricSquareEqOne
import Theorems.hex_9e.hex_a8.Thm_GlobalTheory_AnValSym_negT_snd
import Theorems.hex_c9.hex_7b.Thm_GlobalTheory_AnValSym_snd_inv
import Theorems.hex_7f.hex_52.Thm_GlobalTheory_AnValSym_translT_inv_translPt
import Theorems.hex_78.hex_62.Thm_GlobalTheory_AnValSym_negT_translPt
import Theorems.hex_2a.hex_98.Thm_GlobalTheory_AnValSym_ptSecT_translT
import Theorems.hex_fd.hex_d0.Thm_GlobalTheory_AnValSym_ptSecT_negT
import Theorems.hex_46.hex_4b.Thm_GlobalTheory_AnValSym_e_zero
import Theorems.hex_6d.hex_0d.Thm_GlobalTheory_AnValSym_e_neg
import Theorems.hex_b2.hex_27.Thm_GlobalTheory_AnValSym_genRd_one
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_AnValSym_neg_const
import Theorems.hex_c3.hex_b2.Thm_GlobalTheory_AnValGenCorr_genRd_corr_mul_inv
import Theorems.hex_de.hex_41.Thm_GlobalTheory_AnVal_AnFr_genRd_pullGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnValSym
namespace GlobalTheory.AnValSym
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (L : RigLB A) (x0 : Sp ℂ ⟶ S) (g : ℕ) (Φ : AnFr A L x0 g), ∀ (k : ℤ) (U : ThetaGrp A L.L k (Over.mk x0)) (x : Fin g → ℂ) (c : ℂ), Φ.ThConst k U x c → (∃ nu : LB.Gen (negLB A L.L k (Over.mk x0)), nu.IsGen ∧ LB.Gen.Corr L.L _ _ _ _ (symGen A L.L k U nu) (LB.oneGen L.L)) → c ^ 2 = 1 := by
  intro S A _ _ L x0 g Φ k U x c hT hc
  obtain ⟨nu, hnu, hcorr⟩ := hc
  unfold symGen at hcorr
  obtain ⟨hpt, hU⟩ := hT
  obtain ⟨v, hv, hnuR⟩ := neg_const Φ k nu hnu
  have e0 : Φ.e 0 = 1 := e_zero Φ
  have hx' : Φ.e (-x) = U.pt⁻¹ := by rw [e_neg, hpt]
  have hp1 : (ptSecT A (Φ.e 0)).left ≫ (translT A U.pt⁻¹).left = (ptSecT A (Φ.e (-x))).left := by
    rw [← Over.comp_left, ptSecT_translT, e0, _root_.mul_one, hx']
  have hp3 : (ptSecT A (Φ.e 0)).left ≫ (negT A (Over.mk x0)).left = (ptSecT A (Φ.e 0)).left := by
    rw [← Over.comp_left, ptSecT_negT, e0, inv_one]
  have R1 := (GlobalTheory.AnVal.AnFr.genRd_pullGen_iff Φ ![(snd (Over.mk x0) A).left, (translPt A U.pt).left] ![k, -k] U.φ
    (translT A U.pt⁻¹).left (ptSecT A (Φ.e 0)).left ![-x, x + -x] (c * fock Φ.Hm k x (fun _ => 1) (-x))).2
    (by rw [hp1]; exact hU (-x))
  have R2 := hnuR 0
  have R3 := (GlobalTheory.AnVal.AnFr.genRd_pullGen_iff Φ ![(snd (Over.mk x0) A).left, (translPt A U.pt).left] ![k, -k] U.φ
    (negT A (Over.mk x0)).left (ptSecT A (Φ.e 0)).left ![0, x + 0] (c * fock Φ.Hm k x (fun _ => 1) 0)).2
    (by rw [hp3]; exact hU 0)
  have R4a := (GlobalTheory.AnVal.AnFr.genRd_pullGen_iff Φ
    ![(snd (Over.mk x0) A).left, (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] nu
    (translT A U.pt⁻¹).left (ptSecT A (Φ.e 0)).left ![-x, -(-x)] v).2
    (by rw [hp1]; exact hnuR (-x))
  have G := GlobalTheory.AnValGenCorr.genRd_corr_mul_inv S A L x0 g Φ
  have R4 := (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ R4a R4a).2.2.2
  have M1 := (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2).2.2.1
  have M2 := (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ R3 R4).2.2.1
  have MT := (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ M1 M2).2.2.1
  have O := genRd_one Φ (ptSecT A (Φ.e 0)).left
  obtain ⟨J, hJc, hJ⟩ := (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ MT O).1 hcorr
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, _root_.mul_one] at hJ
  have m2 : (translT A U.pt⁻¹).left ≫ (translPt A U.pt).left = (snd (Over.mk x0) A).left := by
    rw [← Over.comp_left, translT_inv_translPt]
  have m5 : (negT A (Over.mk x0)).left ≫ (snd (Over.mk x0) A).left = (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left := by
    rw [← Over.comp_left, negT_snd, snd_inv]
  have m6 : (negT A (Over.mk x0)).left ≫ (translPt A U.pt).left =
      (translT A U.pt⁻¹).left ≫ (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left := by
    rw [← Over.comp_left, negT_translPt, Over.comp_left]
  simp only [m2, m5, m6, add_neg_cancel, neg_zero, add_zero, neg_neg] at hJ
  have pt1 : (ptSecT A (Φ.e 0)).left ≫ ((translT A U.pt⁻¹).left ≫ (snd (Over.mk x0) A).left) = (Φ.e (-x)).left := by
    rw [← Category.assoc, hp1, ← Over.comp_left]
    unfold ptSecT
    rw [lift_snd]
  have pt2 : (ptSecT A (Φ.e 0)).left ≫ (snd (Over.mk x0) A).left = (Φ.e 0).left := by
    rw [← Over.comp_left]
    unfold ptSecT
    rw [lift_snd]
  have pt3 : (ptSecT A (Φ.e 0)).left ≫ (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left = (Φ.e 0).left := by
    rw [← Over.comp_left, ← Category.assoc]
    unfold ptSecT
    rw [lift_snd, ← Hom.inv_def, e0, inv_one]
  have pt4 : (ptSecT A (Φ.e 0)).left ≫ ((translT A U.pt⁻¹).left ≫ (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left) =
      (Φ.e x).left := by
    rw [← Category.assoc, hp1, ← Over.comp_left, ← Category.assoc]
    unfold ptSecT
    rw [lift_snd, ← Hom.inv_def, ← e_neg Φ, neg_neg]
  have hF : ∀ ψ p, (ptSecT A (Φ.e 0)).left ≫ ψ = (Φ.e p).left → Φ.fr (J ψ) p ^ k ≠ 0 :=
    fun ψ p h => zpow_ne_zero _ (Φ.fr_ne _ _ (by rw [← h]; exact hJc ψ))
  have n1 := hF _ (-x) pt1
  have n2 := hF _ 0 pt2
  have n3 := hF _ 0 pt3
  have n4 := hF _ x pt4
  simp only [zpow_neg] at hJ
  generalize Φ.fr (J ((translT A U.pt⁻¹).left ≫ (snd (Over.mk x0) A).left)) (-x) ^ k = a1 at hJ n1
  generalize Φ.fr (J (snd (Over.mk x0) A).left) 0 ^ k = a2 at hJ n2
  generalize Φ.fr (J (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left) 0 ^ k = a3 at hJ n3
  generalize Φ.fr (J ((translT A U.pt⁻¹).left ≫ (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left)) x ^ k = a4 at hJ n4
  have hf : fock Φ.Hm k x (fun _ => 1) (-x) * fock Φ.Hm k x (fun _ => 1) 0 = 1 := by
    simp only [fock, _root_.mul_one]
    rw [← Complex.exp_add]
    have hH1 : hermForm Φ.Hm (-x) x = -hermForm Φ.Hm x x := by simp [hermForm]
    have hH0 : hermForm Φ.Hm 0 x = 0 := by simp [hermForm]
    rw [hH1, hH0, ← Complex.exp_zero]
    congr 1
    ring
  have hP : a1 * a2⁻¹ * (a2 * a3⁻¹) * (a3 * a4⁻¹ * (a1⁻¹ * a4)) = 1 := by
    rw [show a1 * a2⁻¹ * (a2 * a3⁻¹) * (a3 * a4⁻¹ * (a1⁻¹ * a4)) =
      (a1 * a1⁻¹) * (a2 * a2⁻¹) * (a3 * a3⁻¹) * (a4 * a4⁻¹) by ring]
    rw [mul_inv_cancel₀ n1, mul_inv_cancel₀ n2, mul_inv_cancel₀ n3, mul_inv_cancel₀ n4]
    norm_num
  rw [hP, _root_.mul_one] at hJ
  rw [show c * fock Φ.Hm k x (fun _ => 1) (-x) * v * (c * fock Φ.Hm k x (fun _ => 1) 0 * v⁻¹) =
    c ^ 2 * (fock Φ.Hm k x (fun _ => 1) (-x) * fock Φ.Hm k x (fun _ => 1) 0) * (v * v⁻¹) by ring,
    mul_inv_cancel₀ hv, hf, _root_.mul_one, _root_.mul_one] at hJ
  exact hJ
end GlobalTheory.AnValSym
