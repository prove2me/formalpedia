-- Prove2me | solution 1 for GlobalTheory.NuRegular.exists_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:06.132586+00:00
-- url     : https://prove2.me/submissions/70e80769-89aa-4156-bd85-d95ae6935af9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open GlobalTheory GlobalTheory.NuRegular
open GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)}
namespace GlobalTheory.NuRegular
theorem _root_.solution (hϖ : Irreducible ϖ) (hv : ValOver ϖ F v) {n : ℕ} (a : Fin n → F) (ha : ∀ i, 0 ≤ v (a i)) :
    ∃ ℓ : F →ₗ[FractionRing V] FractionRing V, ℓ 1 = 1 ∧ ∀ i, ∃ b : V, ℓ (a i) = algebraMap V (FractionRing V) b := by
  classical
  let : Algebra V F := ((algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V))).toAlgebra
  have : IsScalarTower V (FractionRing V) F := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul V F := (faithfulSMul_iff_algebraMap_injective V F).2
    ((algebraMap (FractionRing V) F).injective.comp (IsFractionRing.injective V (FractionRing V)))
  have hV : ∀ x : V, 0 ≤ v (algebraMap V F x) := GC.v_alg_nonneg hϖ hv
  let M : Submodule V F := Submodule.span V (insert 1 (Set.range a))
  have : Module.Finite V M := Module.Finite.span_of_finite V ((Set.finite_range a).insert 1)
  have hM : ∀ x ∈ M, 0 ≤ v x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · rw [v.map_one]
      · exact ha i
    | zero => rw [v.map_zero]; exact le_top
    | add y z _ _ hy hz => exact v.map_le_add hy hz
    | smul c y _ hy => rw [Algebra.smul_def, v.map_mul]; exact add_nonneg (hV c) hy
  let b := Module.Free.chooseBasis V M
  let e : M := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (b.repr e j) := by
    by_contra hn
    push Not at hn
    have hd : ∀ j, ϖ ∣ b.repr e j := fun j => by
      rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
      exact hn j
    choose d hd using hd
    have h1 : e = ϖ • ∑ j, d j • b j := by
      rw [Finset.smul_sum, ← b.sum_repr e]
      exact Finset.sum_congr rfl fun j _ => by rw [hd j, mul_smul]
    have h2 : (1 : F) = algebraMap V F ϖ * ((∑ j, d j • b j : M) : F) := by
      rw [← Algebra.smul_def]; exact congrArg Subtype.val h1
    have h3 : v (algebraMap V F ϖ) = (((1 : ℤ) : ℚ) : WithTop ℚ) := hv _ 1 ⟨1, by simp⟩
    have h4 := congrArg v h2
    rw [v.map_one, v.map_mul, h3] at h4
    have h5 : (((1 : ℤ) : ℚ) : WithTop ℚ) ≤ 0 := h4 ▸ le_add_of_nonneg_right (hM _ (∑ j, d j • b j : M).2)
    exact absurd (by exact_mod_cast h5 : (1 : ℚ) ≤ 0) (by norm_num)
  have li : LinearIndependent V (fun i => (b i : F)) := b.linearIndependent.map' M.subtype M.ker_subtype
  have lk : LinearIndependent (FractionRing V) (fun i => (b i : F)) :=
    (LinearIndependent.iff_fractionRing V (FractionRing V)).1 li
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (Finsupp.lapply j ∘ₗ lk.repr)
  have hb : ∀ i, ℓ (b i) = algebraMap V (FractionRing V) (b.repr (b i) j) := fun i => by
    have := LinearMap.congr_fun hℓ ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine this.trans ?_
    show lk.repr _ j = _
    rw [lk.repr_eq_single i _ rfl, b.repr_self]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp
  have hm : ∀ m : M, ℓ m = algebraMap V (FractionRing V) (b.repr m j) := fun m =>
    LinearMap.congr_fun (b.ext (f₁ := ℓ.restrictScalars V ∘ₗ M.subtype)
      (f₂ := Algebra.linearMap V (FractionRing V) ∘ₗ b.coord j) hb) m
  obtain ⟨u, hu⟩ := hj
  refine ⟨algebraMap V (FractionRing V) (u⁻¹ : Vˣ) • ℓ, ?_, fun i => ⟨(u⁻¹ : Vˣ) *
    b.repr ⟨a i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ j, ?_⟩⟩
  · rw [LinearMap.smul_apply, show ℓ 1 = _ from hm e, ← hu, smul_eq_mul, ← map_mul, Units.inv_mul, map_one]
  · rw [LinearMap.smul_apply, map_mul, smul_eq_mul, ← hm]
end GlobalTheory.NuRegular
