-- Prove2me | solution 1 for GlobalTheory.AdjointOfPairing.exists_gen_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:17:57.304163+00:00
-- url     : https://prove2.me/submissions/096ad199-b2d4-4d7a-a26a-b9007fcb4e91

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsMemNonzeroLocus
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Theorems.hex_39.hex_12.Thm_GlobalTheory_AdjointOfPairing_exists_gen_pairing
import Theorems.hex_17.hex_b6.Thm_GlobalTheory_AdjointOfPairing_prod_mulT
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_GoodPoint_comp_mulA
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_exists_isGen_of_invariant
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_torsion_invariant_descends
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.AdjointOfPairing
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
namespace GlobalTheory.AdjointOfPairing
theorem _root_.solution (hl : Laws) {k : Type} [Field k] [IsAlgClosed k] (P : PolAV (Sp k)) (a a' : P.A ⟶ P.A)
    [IsMonHom a] [IsMonHom a'] (n : ℕ) (hn : (n : k) ≠ 0) (x : 𝟙_ (Over (Sp k)) ⟶ P.A) (hx : x ^ n = 1)
    (H : ∀ (y : 𝟙_ (Over (Sp k)) ⟶ P.A) (c : Γ((𝟙_ (Over (Sp k))).left, ⊤)ˣ), y ^ n = 1 →
      WeilIs P.A P.L n (x ≫ a) y c → WeilIs P.A P.L n x (y ≫ a') c) :
    ∃ t : LB.Gen (LB.LinComb P.L
      (fun i => (lift (toUnit P.A ≫ x) (𝟙 P.A)).left ≫ rosatiφ P.A a a' i) rosatiε), t.IsGen := by
  have := P.isAb.comm
  obtain ⟨rig, hrig⟩ := P.rigid
  let L : RigLB P.A := ⟨P.L, rig, P.isLB, hrig⟩
  obtain ⟨⟨cb⟩, -⟩ := hl.cube _ P L rfl
  let p₀ : (𝟙_ (Over (Sp k))).left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  have hT : ∀ p : (𝟙_ (Over (Sp k))).left, p = p₀ := fun p => Subsingleton.elim (α := PrimeSpectrum k) p p₀
  have hxa : (x ≫ a) ^ n = 1 := by rw [← MonObj.pow_comp, hx, MonObj.one_comp]
  obtain ⟨u₁, hu₁, v₁⟩ := exists_gen_pairing hl.globalFns P.isAb cb p₀ hT n (x ≫ a) hxa
  obtain ⟨u₂, hu₂, v₂⟩ := exists_gen_pairing hl.globalFns P.isAb cb p₀ hT n x hx
  obtain ⟨σ, hσ⟩ := exists_frame P.isLB (K := Fin 2) ![(x ≫ a).left, x.left] ![-1, 1] p₀ hT
  obtain ⟨u, hu, vu⟩ := exists_gen P.isLB
    (φ' := fun i => (mulA P.A n).left ≫ (lift (toUnit P.A ≫ x) (𝟙 P.A)).left ≫ rosatiφ P.A a a' i) (ε' := rosatiε)
    (fun U _ h => by
      have e : ∀ i, (mulA P.A n).left ≫ (lift (toUnit P.A ≫ x) (𝟙 P.A)).left ≫ rosatiφ P.A a a' i =
          (lift (toUnit P.A ≫ x) (𝟙 P.A ^ n)).left ≫ rosatiφ P.A a a' i := fun i => by
        rw [← Category.assoc, ← Over.comp_left, comp_lift, comp_toUnit_assoc, Category.comp_id]
      have e' : (𝟙 P.A ^ n) ≫ a' = a' ^ n := by rw [MonObj.pow_comp, Category.id_comp]
      have f : ∏ i : Fin 2, h ((toUnit P.A).left ≫ ![(x ≫ a).left, x.left] i) ^ ![(-1 : ℤ), 1] i =
          (h (toUnit P.A ≫ x ≫ a).left)⁻¹ * h (toUnit P.A ≫ x).left := by
        rw [Fin.prod_univ_two]
        exact congrArg₂ (· * ·) (zpow_neg_one _) (zpow_one _)
      refine (DVR.prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 2) (U := U) _
        (DVR.prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := U) _ (prod_mulT n (x ≫ a) (toUnit P.A) (𝟙 P.A) h)
        (DVR.prod_neg _ _ (prod_mulT n x (toUnit P.A) a' h))) f).trans ?_
      simp only [e]
      rw [prod_ros, e', Category.assoc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
    (LB.mulGen P.L _ _ _ _ (LB.mulGen P.L _ _ _ _ (LB.pullGen P.L _ _ u₁ (lift (toUnit P.A) (𝟙 P.A)).left)
      (LB.invGen P.L _ _ (LB.pullGen P.L _ _ u₂ (lift (toUnit P.A) a').left))) (LB.pullGen P.L _ _ σ (toUnit P.A).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hu₁ _)
      (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hu₂ _))) (DVR.pullGen_isGen _ _ _ _ hσ _))
  have vw : ∀ (w : P.A ⟶ P.A) (z : P.A.left) (J), Good P.L z J → val u w.left z J =
      val u₁ (lift (toUnit P.A) w).left z J * (val u₂ (lift (toUnit P.A) (w ≫ a')).left z J)⁻¹ *
        val σ (toUnit P.A).left z J := fun w z J hJ => by
    refine (vu _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) ((val_pull hJ _ _ _).trans ?_) ((val_inv _ _).trans (congrArg (·⁻¹)
        ((val_pull hJ _ _ _).trans ?_))))) ((val_pull hJ _ _ _).trans ?_)))
    · rw [← Over.comp_left, comp_lift, comp_toUnit, Category.comp_id]
    · rw [← Over.comp_left, comp_lift, comp_toUnit]
    · rw [← Over.comp_left, comp_toUnit]
  refine exists_isGen_of_invariant P.isLB _ _ (mulA P.A n).left
    (I := {y : 𝟙_ (Over (Sp k)) ⟶ P.A // y ^ n = 1}) (fun y => ((toUnit P.A ≫ y.1) * 𝟙 P.A).left)
    (fun y => by
      rw [← Over.comp_left, GoodPoint.comp_mulA, mul_pow, ← MonObj.comp_pow, y.2, MonObj.comp_one, _root_.one_mul])
    (fun U f hf => torsion_invariant_descends (fun S _ Q m hm =>
      ⟨(hl.mulN S Q m hm).1, (hl.mulN S Q m hm).2.1, (hl.mulN S Q m hm).2.2.1, (hl.mulN S Q m hm).2.2.2.1⟩)
      k P n hn U f fun y hy => hf ⟨y, hy⟩) _ (fun _ => rfl) u hu fun y z J hJ => ?_
  obtain ⟨c, hc, -⟩ := (hl.weil _ P n _).1 (x ≫ a) y.1 hxa y.2
  have hya : (y.1 ≫ a') ^ n = 1 := by rw [← MonObj.pow_comp, y.2, MonObj.one_comp]
  refine (vw _ z J hJ).trans (Eq.trans ?_ (vw (𝟙 P.A) z J hJ).symm)
  rw [v₁ y.1 c y.2 hc _ _ _ z J hJ, MonObj.mul_comp, Category.assoc, v₂ _ c hya (H y.1 c y.2 hc) _ _ _ z J hJ,
    mul_inv, _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.mul_one]
end GlobalTheory.AdjointOfPairing
