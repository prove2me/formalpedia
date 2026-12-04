-- Prove2me | solution 1 for GlobalTheory.FewZeros.exists_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:29.874622+00:00
-- url     : https://prove2.me/submissions/5427318f-74f0-4a78-8e8c-e26f5fbd292b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_ConstFam_resF_injective
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {D : DegData V (maximalIdeal V)}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.FewZeros
theorem _root_.solution [IsNoetherianRing V] (hG : GlobalFnsSt) (U : Unif (maximalIdeal V) D A G)
    (σ : H0 U.LG.L 1) : ∃ f : D.toPre.SecB 1 0, ∀ y : (thickObj V (maximalIdeal V) 0 G).left,
      fGl (maximalIdeal V) G 0 y ∈ nonzeroLocus σ ↔ pGl U.toUnifPre 0 y ∈ nonzeroLocus f := by
  have hp : pullback.fst G.hom (jK V) ≫ G.hom =
      pullback.snd G.hom (jK V) ≫ Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) := pullback.condition
  have hφ : ∀ k : Fin 1, (fun _ : Fin 1 => pullback.fst G.hom (jK V)) k =
      pullback.fst G.hom (jK V) ≫ (fun _ : Fin 1 => 𝟙 G.left) k := fun _ => (Category.comp_id _).symm
  let ρ := FieldBaseChange.pullOver U.LG.L (fun _ : Fin 1 => ((1 : ℕ) : ℤ)) hp hφ
  have hS := fun s₁ s₂ c => FieldBaseChange.secScal_iff hp hφ (ε := fun _ : Fin 1 => ((1 : ℕ) : ℤ)) U.LG.isLB s₁ s₂
    (pullback.snd G.hom (jK V) ≫ jK V) (algebraMap V (FractionRing V)) rfl c
  have one₁ : scal (pullback.snd G.hom (jK V) ≫ jK V) (1 : V) = 1 := by rw [scal, map_one, map_one]
  obtain ⟨Ψ, hΨ, -⟩ := (U.expand 1 le_rfl).1 (ρ σ)
  obtain ⟨f, hE, hg⟩ := IntegralExpansionLocal.main V _ le_rfl D A G U.toUnifPre 1 σ (ρ σ)
    (one₁ ▸ (hS _ _ 1).2 (by rw [map_one, one_smul])) Ψ hΨ
  have hf : ∀ α, α ≠ 0 → ∃ a ∈ maximalIdeal V, ∃ g : D.toPre.SecB 1 α, SecIsMul D.toPre.P.A.hom a (f α) g :=
    fun α hα => by
      obtain ⟨a, ha, g, g', h₁, h₂⟩ := ThetaUnit.exists_integral_term hG D Ψ (f 0) (hg 0) α hα
      obtain rfl : g = f α := ConstFam.resF_injective D.toPre (FractionRing V) 1 α
        (((ThetaUnit.secScal_one_iff D.toPre Ψ α _).1 h₂).trans ((ThetaUnit.secScal_one_iff D.toPre Ψ α _).1 (hg α)).symm)
      exact ⟨a, ha, g', h₁⟩
  refine ⟨f 0, fun y => ?_⟩
  have hc' : pGl U.toUnifPre 0 ≫ D.toPre.P.A.hom =
      (thickObj V (maximalIdeal V) 0 G).hom ≫ spMap (Ideal.Quotient.mk (maximalIdeal V ^ (0 + 1))) :=
    Over.w (U.gt 0).pG
  obtain ⟨S, hS⟩ := expandsAt_val U.toUnifPre 0 1 σ f (hE 0)
  choose J hJ₀ using fun χ : (thickObj V (maximalIdeal V) 0 G).left ⟶ D.toPre.P.A.left =>
    exists_chart D.toPre.P.isLB (χ y)
  have hJ : Good D.toPre.P.L y J := hJ₀
  obtain ⟨jL, hL⟩ := exists_chart U.LG.isLB (fGl (maximalIdeal V) G 0 y)
  obtain ⟨H₁, H₂⟩ := hS _ (𝟙 _) y J hJ
  have H := H₂ jL hL
  simp only [Category.id_comp] at H H₁
  rw [Finset.sum_eq_single 0 (fun α _ hα => by
    obtain ⟨a, ha, g, hg⟩ := hf α hα
    rw [IndivisibleSection.sval_of_secIsMul hg _ y hJ, hc', cst_comp, Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using ha),
      GermDiv.cst_zero, zero_mul, zero_mul]) (fun h => by rw [H₁ 0 h, zero_mul])] at H
  have hm : fGl (maximalIdeal V) G 0 y ∈ LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jL) :=
    Set.mem_iInter.2 fun _ => hL
  refine (mem_nonzeroLocus_iff_pull σ _ y hm).trans (Iff.trans ?_
    (mem_nonzeroLocus_iff_pull (f 0) _ y (hJ.mem _ (pGl U.toUnifPre 0))).symm)
  have := congrArg IsUnit H
  rw [Units.isUnit_units_mul, Units.isUnit_mul_units] at this
  exact this.to_iff
end GlobalTheory.FewZeros
