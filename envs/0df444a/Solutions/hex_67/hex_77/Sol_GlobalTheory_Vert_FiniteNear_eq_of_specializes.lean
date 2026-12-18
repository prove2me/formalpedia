-- Prove2me | solution 1 for GlobalTheory.Vert.FiniteNear.eq_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:40.180726+00:00
-- url     : https://prove2.me/submissions/376cbc4d-d162-4774-93e0-3a19d91f2456

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfFiniteTypeOfComapEqBot
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
import Definitions.hex_16.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZero
import Theorems.hex_c5.hex_b0.Thm_GlobalTheory_Vert_FiniteNear_fromSpec_bot
import Theorems.hex_28.hex_f1.Thm_GlobalTheory_Vert_FiniteNear_eq_genericPoint
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_08.Thm_GlobalTheory_AbelianProjective_eq_genericPoint
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_OntoFinite_eq_genericPoint
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_Specialise_specializes_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c2.hex_38.Thm_GlobalTheory_T_height_le_height_comap_finite_type
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_c7.hex_40.Thm_GlobalTheory_apply_genericPoint_of_isDominant
import Theorems.hex_b6.hex_9d.Thm_GlobalTheory_isAlgebraic_of_finiteType_of_comap_eq_bot
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FiniteNear
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Model O}
namespace GlobalTheory.Vert.FiniteNear
theorem _root_.solution (f : Model.Hom B' B) (hf : f.relDim = 0) {y : B.X}
    (hy : ringKrullDim (B.X.presheaf.stalk y) ≤ 1) {x x' : B'.X} (hx : f.f x = y) (hx' : f.f x' = y)
    (hs : x ⤳ x') : x = x' := by
  obtain ⟨V, hV, hyV, -⟩ := Opens.isBasis_iff_nbhd.1 B.X.isBasis_affineOpens (Opens.mem_top y)
  obtain ⟨U, hU, hxU', hUV⟩ := Opens.isBasis_iff_nbhd.1 B'.X.isBasis_affineOpens
    (show x' ∈ f.f ⁻¹ᵁ V from show f.f x' ∈ V from hx' ▸ hyV)
  replace hV : IsAffineOpen V := hV
  replace hU : IsAffineOpen U := hU
  have hxU : x ∈ U := hs.mem_open U.isOpen hxU'
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have : IsNoetherianRing Γ(B.X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  letI := (f.f.appLE V U hUV).hom.toAlgebra
  have : Algebra.FiniteType Γ(B.X, V) Γ(B'.X, U) := f.f.finiteType_appLE hV hU hUV

  have key (P : PrimeSpectrum Γ(B'.X, U)) :
      hV.fromSpec (PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) P) = f.f (hU.fromSpec P) := by
    have := congrArg (fun g => g.base P) (IsAffineOpen.SpecMap_appLE_fromSpec f.f hV hU hUV)
    exact this
  have hfη : f.f (genericPoint B'.X) = genericPoint B.X := apply_genericPoint_of_isDominant f.f
  have hη' := fromSpec_bot hU hxU
  have hη := fromSpec_bot hV hyV
  have hcb : PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) ⟨⊥, Ideal.isPrime_bot⟩ =
      ⟨⊥, Ideal.isPrime_bot⟩ :=
    hV.fromSpec.isOpenEmbedding.injective (by rw [key, hη', hfη, hη])
  have hinj : Function.Injective (algebraMap Γ(B.X, V) Γ(B'.X, U)) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h : a ∈ (PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) ⟨⊥, Ideal.isPrime_bot⟩).asIdeal := by
      change algebraMap Γ(B.X, V) Γ(B'.X, U) a ∈ (⊥ : Ideal Γ(B'.X, U))
      rw [ha]; exact Ideal.zero_mem _
    rw [hcb] at h
    exact h
  have : FaithfulSMul Γ(B.X, V) Γ(B'.X, U) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hgen : ∀ Q : Ideal Γ(B'.X, U), Q.IsPrime → Q.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) = ⊥ → Q = ⊥ := by
    intro Q hQ hc
    have hP : PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) ⟨Q, hQ⟩ = ⟨⊥, Ideal.isPrime_bot⟩ :=
      PrimeSpectrum.ext hc
    have h1 : f.f (hU.fromSpec ⟨Q, hQ⟩) = genericPoint B.X := by rw [← key, hP, hη]
    have h2 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(B'.X, U)) = ⟨⊥, Ideal.isPrime_bot⟩ :=
      hU.fromSpec.isOpenEmbedding.injective ((eq_genericPoint f hf _ h1).trans hη'.symm)
    exact congrArg PrimeSpectrum.asIdeal h2
  have : Algebra.IsAlgebraic Γ(B.X, V) Γ(B'.X, U) := GlobalTheory.isAlgebraic_of_finiteType_of_comap_eq_bot _ _ hgen
  set Px := hU.primeIdealOf ⟨x, hxU⟩ with hPx
  set Px' := hU.primeIdealOf ⟨x', hxU'⟩ with hPx'
  set Py := hV.primeIdealOf ⟨y, hyV⟩ with hPy
  have ex : hU.fromSpec Px = x := hU.fromSpec_primeIdealOf _
  have ex' : hU.fromSpec Px' = x' := hU.fromSpec_primeIdealOf _
  have ey : hV.fromSpec Py = y := hV.fromSpec_primeIdealOf _
  have hc : PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) Px = Py :=
    hV.fromSpec.isOpenEmbedding.injective (by rw [key, ex, ey, hx])
  have hc' : PrimeSpectrum.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) Px' = Py :=
    hV.fromSpec.isOpenEmbedding.injective (by rw [key, ex', ey, hx'])
  have hle : Px ≤ Px' := (PrimeSpectrum.le_iff_specializes _ _).2
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 (by rw [ex, ex']; exact hs))
  letI := B.X.presheaf.algebra_section_stalk (⟨y, hyV⟩ : V)
  haveI : IsLocalization.AtPrime (B.X.presheaf.stalk y) Py.asIdeal := hV.isLocalization_stalk ⟨y, hyV⟩
  have hPy1 : (Py.asIdeal.height : WithBot ℕ∞) ≤ 1 := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Py.asIdeal (B.X.presheaf.stalk y)]
    exact hy
  by_contra hne
  have hne' : Px ≠ Px' := fun h => hne (by rw [← ex, ← ex', h])
  by_cases h0 : Px.asIdeal = ⊥
  · apply hne'
    have h1 : Px'.asIdeal.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) = ⊥ := by
      have := congrArg PrimeSpectrum.asIdeal (hc'.trans hc.symm)
      refine this.trans ?_
      change Px.asIdeal.comap _ = ⊥
      rw [h0]; exact Ideal.comap_bot_of_injective _ hinj
    exact PrimeSpectrum.ext (h0.trans (hgen _ inferInstance h1).symm)
  · have hb : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(B'.X, U)) < Px :=
      lt_of_le_of_ne (fun _ h => by rw [Ideal.mem_bot.1 h]; exact Px.asIdeal.zero_mem)
        (fun h => h0 (congrArg PrimeSpectrum.asIdeal h).symm)
    have h2 : (2 : ℕ∞) ≤ Order.height Px' := by
      have a1 := Order.height_add_one_le hb
      have a2 := Order.height_add_one_le (lt_of_le_of_ne hle hne')
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ Order.height (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(B'.X, U)) + 1 + 1 := by gcongr; exact bot_le
        _ ≤ Order.height Px + 1 := by gcongr
        _ ≤ Order.height Px' := a2
    have h3 := GlobalTheory.T.height_le_height_comap_finite_type Γ(B.X, V) Γ(B'.X, U) Px'.asIdeal
    rw [show Px'.asIdeal.comap (algebraMap Γ(B.X, V) Γ(B'.X, U)) = Py.asIdeal from congrArg PrimeSpectrum.asIdeal hc',
      PrimeSpectrum.height_eq_orderHeight Px'] at h3
    have h4 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 := (WithBot.coe_le_coe.2 (h2.trans h3)).trans hPy1
    exact absurd h4 (by decide)
end GlobalTheory.Vert.FiniteNear
