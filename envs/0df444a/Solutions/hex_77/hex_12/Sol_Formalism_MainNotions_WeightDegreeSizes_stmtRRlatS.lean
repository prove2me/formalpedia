-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.stmtRRlatS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:30.159106+00:00
-- url     : https://prove2.me/submissions/162906d7-1ffe-4428-8983-ebf77f5b9df7

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_8b.hex_3c.Thm_Formalism_MainNotions_WeightDegreeSizes_form_inj
import Theorems.hex_de.hex_35.Thm_Formalism_MainNotions_WeightDegreeSizes_form_span_top
import Theorems.hex_4c.hex_be.Thm_Formalism_MainNotions_WeightDegreeSizes_gen_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution : FullLatticesFromInputsSide S := by
  intro ha hc hA μ hμ
  classical
  have hG : (D.what₂.restRowsFiniteGroupCard : ℂ) ≠ 0 := by exact_mod_cast D.what₂.restRowsFiniteGroupCard_pos.ne'
  let Tl : S.Amb μ →ₗ[ℂ] EE := S.iota μ ∘ₗ ((S.Qsp μ).starProjection : S.Amb μ →L[ℂ] S.Amb μ).toLinearMap
  have hRR : ∀ x, x ∈ (S.Mtilde μ).carrier → x ∈ S.V0 μ → Tl x ∈ S.RRset μ :=
    fun x h1 h2 => ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩
  have h1 : ∀ g ∈ (S.Mtilde μ).gen, Tl ((D.what₂.restRowsFiniteGroupCard : ℂ) • S.eOp μ g) ∈ S.RRset μ := fun g hg =>
    hRR _ (hA μ g (gen_mem _ g hg)) ((S.V0 μ).smul_mem _ (LinearMap.mem_range_self _ g))
  have h2 : ∀ g ∈ (S.Mtilde μ).gen, ∃ y : S.RR.V, S.jEE y = Tl ((D.what₂.restRowsFiniteGroupCard : ℂ) • S.eOp μ g) :=
    fun g hg => ha μ hμ (h1 g hg)
  choose! y hy using h2
  have hyL : ∀ g ∈ (S.Mtilde μ).gen, y g ∈ LmuS S μ := fun g hg =>
    Submodule.subset_span (by show S.jEE (y g) ∈ S.RRset μ; rw [hy g hg]; exact h1 g hg)
  have hinj := form_inj S.RR.b S.jEE S.jEE_basis.1
  have hTe : ∀ g ∈ (S.Mtilde μ).gen, Tl (S.eOp μ g) = S.jEE (((D.what₂.restRowsFiniteGroupCard : D.what₂.LL))⁻¹ • y g) := by
    intro g hg
    rw [LinearMap.map_smulₛₗ, hy g hg, map_smul, map_inv₀, map_natCast, smul_smul, inv_mul_cancel₀ hG, one_smul]
  refine ⟨?_, ?_⟩
  · let W : Submodule (𝓞 D.what₂.LL) S.RR.V :=
      Submodule.span (𝓞 D.what₂.LL) ((fun g => ((D.what₂.restRowsFiniteGroupCard : D.what₂.LL))⁻¹ • y g) '' ((S.Mtilde μ).gen : Set (S.Amb μ)))
    have hW : W.FG := Submodule.fg_span (Set.Finite.image _ (S.Mtilde μ).gen.finite_toSet)
    have hle : LmuS S μ ≤ W := by
      refine Submodule.span_le.2 ?_
      rintro z ⟨_, ⟨x, ⟨⟨c, hx⟩, ⟨x', hx'⟩⟩, rfl⟩, hz⟩
      have hex : S.eOp μ x = x := by
        rw [← hx']; exact LinearMap.congr_fun (S.eOp_idem μ) x'
      have hz' : S.jEE z = Tl (S.eOp μ x) := by rw [hex]; exact hz.symm
      have hsum : Tl (S.eOp μ x) = S.jEE (∑ g ∈ (S.Mtilde μ).gen,
          D.what₂.OtoLL (c g) • (((D.what₂.restRowsFiniteGroupCard : D.what₂.LL))⁻¹ • y g)) := by
        rw [hx, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [map_smul, map_smul, hTe g hg]
        simp only [LinearMap.map_smulₛₗ]
        rfl
      have hzz := hinj (hz'.trans hsum)
      show z ∈ W
      rw [hzz]
      refine W.sum_mem fun g hg => ?_
      have := IsIntegralClosure.algebraMap_mk' (𝓞 D.what₂.LL) (D.what₂.OtoLL (c g)) (D.O_int (c g))
      rw [← this, IsScalarTower.algebraMap_smul]
      exact W.smul_mem _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    have : IsNoetherian (𝓞 D.what₂.LL) W := isNoetherian_of_fg_of_noetherian W hW
    exact isNoetherian_submodule.mp this _ hle
  · refine form_span_top S.RR.b S.jEE S.jEE_basis.1 S.jEE_basis.2 _ ?_
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨q, hq⟩, hqv⟩ := hc μ hμ v
    have hqv' : S.iota μ q = v := hqv
    have hq0 : q ∈ S.V0 μ := hq.1
    obtain ⟨q', hq'⟩ := hq0
    have heq : S.eOp μ q = q := by rw [← hq']; exact LinearMap.congr_fun (S.eOp_idem μ) q'
    have hpq : (S.Qsp μ).starProjection q = q := (Submodule.starProjection_eq_self_iff).2 hq
    have hv : v = (Tl ∘ₗ S.eOp μ) q := by
      show v = S.iota μ ((S.Qsp μ).starProjection (S.eOp μ q))
      rw [heq, hpq, hqv']
    have hqs : q ∈ Submodule.span ℂ ((S.Mtilde μ).gen : Set (S.Amb μ)) := by rw [(S.Mtilde μ).span_top]; trivial
    have : (Tl ∘ₗ S.eOp μ) q ∈ Submodule.map (Tl ∘ₗ S.eOp μ) (Submodule.span ℂ ((S.Mtilde μ).gen : Set (S.Amb μ))) :=
      Submodule.mem_map_of_mem hqs
    rw [Submodule.map_span] at this
    rw [hv]
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨g, hg, rfl⟩
    show Tl (S.eOp μ g) ∈ _
    rw [hTe g hg]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hyL g hg))
end Formalism.MainNotions.WeightDegreeSizes
