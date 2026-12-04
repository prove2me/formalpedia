-- Prove2me | solution 1 for GlobalTheory.UT.MixedConv.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:41:56.923848+00:00
-- url     : https://prove2.me/submissions/0ba967c9-a8a2-4579-b76c-051ea540d6fc

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Theorems.hex_dc.hex_bc.Thm_GlobalTheory_UT_MixedConv_expand_common
import Theorems.hex_4e.hex_d8.Thm_GlobalTheory_UT_MixedConv_t_mul_val
import Theorems.hex_a7.hex_91.Thm_GlobalTheory_UT_MixedConv_end_fGl
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_UT_MixedConv_end_pGl
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_ed.hex_eb.Thm_GlobalTheory_sval_eq_zero_of_sum_mul_coord
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.MixedConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable {U} (E : EndU U)
namespace GlobalTheory.UT.MixedConv
theorem _root_.solution (j j' e : ℕ) {N : Type} [Fintype N] (ρ : N → R) (σ : N → H0 U.LG.L j) (σ' : N → H0 U.LG.L j')
    (f : N → ∀ α : D.toPre.X, D.toPre.SecB j α) (f' : N → ∀ α : D.toPre.X, D.toPre.SecB j' α)
    (hE : ∀ ν, U.ExpandsAt e j (σ ν) (f ν)) (hE' : ∀ ν, U.ExpandsAt e j' (σ' ν) (f' ν))
    (hrel : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good U.LG.L z J →
      ∑ ν, constVal (r ≫ G.hom) z (ρ ν) * (sval (σ ν) (r ≫ E.aG.left) z J * sval (σ' ν) r z J) = 0)
    (m : ∀ α, {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α} →
      LB.Sec (LB.LinComb D.toPre.P.L (mixφ D.toPre E.aB α) (mixε j j')))
    (hm : ∀ α p (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
      sval (m α p) r z J = ∑ ν, constVal (r ≫ D.toPre.P.A.hom) z (ρ ν) *
        (sval (f ν p.1.1) (r ≫ E.aB.left) z J * sval (f' ν p.1.2) r z J *
          (val (E.u p.1.1) r z J * val (cubB D.toPre (E.h p.1.1) p.1.2) r z J).val)) (α : D.toPre.X) :
    ∃ S : Finset {p : D.toPre.X × D.toPre.X // E.h p.1 + p.2 = α}, ∀ (Z : Scheme.{0})
      (r : Z ⟶ (thickObj R I e D.toPre.P.A).left) (z : Z) (J), Good D.toPre.P.L z J →
      (∀ i ∉ S, sval (m α i) (r ≫ (D.toPre.prBe I e).left) z J = 0) ∧
        ∑ i ∈ S, sval (m α i) (r ≫ (D.toPre.prBe I e).left) z J = 0 := by
  classical
  obtain ⟨S, hS⟩ := expand_common U e j σ f hE
  obtain ⟨S', hS'⟩ := expand_common U e j' σ' f' hE'
  let ae := ((Over.pullback (thick R I e)).map E.aG).left
  have hp : ∀ {Z : Scheme.{0}} (x : Z ⟶ (thickObj R I e G).left), (x ≫ ae) ≫ pGl U e = (x ≫ pGl U e) ≫ E.aB.left :=
    fun x => by rw [Category.assoc, Category.assoc, end_pGl E e]
  have hf : ∀ {Z : Scheme.{0}} (x : Z ⟶ (thickObj R I e G).left), (x ≫ ae) ≫ fGl I G e = (x ≫ fGl I G e) ≫ E.aG.left :=
    fun x => by rw [Category.assoc, Category.assoc, end_fGl E e]
  let d : ∀ α, SecOver D.toPre.P.A.hom (LB.LinComb D.toPre.P.L (mixφ D.toPre E.aB α) (mixε j j')) := fun α =>
    ∑ p ∈ (S ×ˢ S').subtype (fun p => E.h p.1 + p.2 = α), (m α p : SecOver D.toPre.P.A.hom _)
  have lift : ∀ n : LB.Sec (LB.LinComb D.toPre.P.L (mixφ D.toPre E.aB α) (mixε j j')),
      (∀ (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (J), Good D.toPre.P.L z J →
        sval n (x ≫ pGl U e) z J = 0) → ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e D.toPre.P.A).left) (z : Z) (J),
        Good D.toPre.P.L z J → sval n (r ≫ (D.toPre.prBe I e).left) z J = 0 := fun n hn Z r z J hJ =>
    GlobalTheory.LiftTest.main R I D.toPre e G (U.gt e) D.toPre.P.A (𝟙 _) _ D.toPre.P.L D.toPre.P.isLB _ _ _ n
      (fun Z x r hr z J hJ => by
        obtain rfl : r = x ≫ pGl U e := (Category.comp_id r).symm.trans hr
        exact hn Z x z J hJ) Z _
      ⟨r ≫ pullback.snd _ _, by
        rw [Category.assoc, Category.assoc]; exact congrArg (r ≫ ·) pullback.condition.symm⟩ z J hJ
  refine ⟨(S ×ˢ S').subtype (fun p => E.h p.1 + p.2 = α), fun Z r z J hJ => ⟨fun i hi => ?_, ?_⟩⟩
  · refine lift _ (fun Z x z J hJ => ?_) Z r z J hJ
    rw [hm α i _ _ z J hJ]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [Finset.mem_subtype, Finset.mem_product, not_and_or] at hi
    rcases hi with hi | hi
    · rw [← hp, (hS ν Z (x ≫ ae) z J hJ).1 _ hi, zero_mul, zero_mul, mul_zero]
    · rw [(hS' ν Z x z J hJ).1 _ hi, mul_zero, zero_mul, mul_zero]
  · refine (sval_sum' (π := D.toPre.P.A.hom) hJ _ _ _).symm.trans (lift (d α) (fun Z x z J hJ => ?_) Z r z J hJ)
    refine GlobalTheory.sval_eq_zero_of_sum_mul_coord R I D.toPre e G (U.gt e) D.toPre.P.A (𝟙 _) _
      (mixφ D.toPre E.aB) (mixε j j') d (insert α ((S ×ˢ S').image fun p => E.h p.1 + p.2)) ?_ α
      (Finset.mem_insert_self _ _) Z x _ (Category.comp_id _) z J hJ
    intro Z x r hr z J hJ
    obtain rfl : r = x ≫ pGl U e := (Category.comp_id r).symm.trans hr
    obtain ⟨J', hJ'⟩ := CoefBasic.exists_good' U.LG.isLB z
    let T : D.toPre.X × D.toPre.X → Z.presheaf.stalk z := fun p => ∑ ν, constVal ((x ≫ pGl U e) ≫ D.toPre.P.A.hom) z (ρ ν) *
      ((sval (f ν p.1) ((x ≫ ae) ≫ pGl U e) z J * (val (tG U e p.1) (x ≫ ae) z J).val) *
        (sval (f' ν p.2) (x ≫ pGl U e) z J * (val (tG U e p.2) x z J).val))
    have k₁ : ∀ β, sval (d β) (x ≫ pGl U e) z J * (val (tG U e β) x z J).val =
        ∑ p ∈ (S ×ˢ S').filter (fun p => E.h p.1 + p.2 = β), T p := fun β => by
      refine (congrArg (· * _) (sval_sum' (π := D.toPre.P.A.hom) hJ _ _ _)).trans ?_
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨χ, δ⟩, rfl⟩ := p
      rw [hm _ _ _ _ z J hJ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have a₁ := congrArg Units.val (t_mul_val U e (E.h χ) δ x z hJ)
      have a₂ := congrArg Units.val (E.t_lin e χ Z x z J hJ)
      simp only [Units.val_mul] at a₁ a₂ ⊢
      rw [hp]
      erw [a₂]
      linear_combination (constVal ((x ≫ pGl U e) ≫ D.toPre.P.A.hom) z (ρ ν) *
        sval (f ν χ) ((x ≫ pGl U e) ≫ E.aB.left) z J * sval (f' ν δ) (x ≫ pGl U e) z J *
        (val (E.u χ) (x ≫ pGl U e) z J).val) * a₁
    refine (Finset.sum_congr rfl fun β _ => k₁ β).trans ((Finset.sum_fiberwise_of_maps_to (fun p hp =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)) T).trans ?_)
    have hc : (x ≫ pGl U e) ≫ D.toPre.P.A.hom = (x ≫ fGl I G e) ≫ G.hom := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (x ≫ ·) ((Over.w (U.gt e).pG).trans (Over.w (fstG I e G)).symm)
    have k₂ := hrel Z (x ≫ fGl I G e) z J' hJ'
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun ν _ => ?_) ((Finset.mul_sum _ _ _).symm.trans
      ((congrArg (((wv U e (x ≫ ae) z (J ((x ≫ ae) ≫ pGl U e)) (J' (((x ≫ ae) ≫ fGl I G e) ≫ 𝟙 _)) ^ j).val *
        (wv U e x z (J (x ≫ pGl U e)) (J' ((x ≫ fGl I G e) ≫ 𝟙 _)) ^ j').val) * ·) k₂).trans (mul_zero _)))
    rw [← Finset.mul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← (hS ν Z (x ≫ ae) z J hJ).2 J' hJ',
      ← (hS' ν Z x z J hJ).2 J' hJ', hc, ← hf]
    ring
end GlobalTheory.UT.MixedConv
