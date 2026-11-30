-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.R_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:11.399373+00:00
-- url     : https://prove2.me/submissions/10e7446e-10e4-42b5-a711-7934ebec6c28

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_ac.hex_be.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mem_R_split
import Theorems.hex_92.hex_19.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mem_O_of_quad
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_38.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_O_top
import Theorems.hex_82.hex_ba.Thm_Formalism_MainNotions_LocalModelPeriodLattices_e_algebraMap
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
open Polynomial Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable [MeasurableSpace E]
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (M : Model F E) (hOK : M.OK) :
    IsOpen (M.R : Set E) ∧ IsCompact (M.R : Set E) ∧
      ∃ ϖ : Eˣ, (ϖ : E) ∈ M.R ∧ ∀ x : E, ∃ m : ℕ, (ϖ : E) ^ m * x ∈ M.R := by
  have := hOK.loc
  have := hOK.char0
  have := top_of_OK M hOK
  obtain ⟨L, _ | g, mu⟩ := M
  · obtain ⟨h1, h2, h3⟩ := O_top L
    refine ⟨h1, h2, ?_⟩
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
    refine ⟨(hπ0.isUnit.map (algebraMap F E)).unit, algebraMap_mem_O L π, fun x => ?_⟩
    obtain ⟨m, hm⟩ := h3 π hπ x
    exact ⟨m, hm m le_rfl⟩
  · obtain ⟨h1, h2, h3⟩ := O_top L
    have hq0 : (g.q : F) ≠ 0 := fun h0 => g.q_irr.ne_zero (Subtype.ext h0)
    have hRO : ((⟨L, some g, mu⟩ : Model F E).R : Set E) ⊆ (L.O : Set E) := by
      intro x hx
      obtain ⟨ha, hb, -⟩ := (mem_R_split L g mu x).1 hx
      refine mem_O_of_quad L x ⟨(g.e x).1 + (g.e x).2, (𝒪[F]).add_mem ha hb⟩
        ⟨(g.e x).1 * (g.e x).2, (𝒪[F]).mul_mem ha hb⟩ ?_
      apply g.e.injective
      rw [map_add, map_sub, map_mul, map_mul, e_algebraMap, e_algebraMap, map_zero]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    have hqO : ∀ y ∈ L.O, algebraMap F E g.q * y ∈ (⟨L, some g, mu⟩ : Model F E).R := by
      intro y hy
      rw [L.O_def] at hy
      have i1 : (g.e y).1 ∈ 𝒪[F] := (Valuation.integer.integers (valuation F)).mem_of_integral
        (hy.map (((AlgHom.fst F F F).comp g.e.toAlgHom).restrictScalars 𝒪[F]))
      have i2 : (g.e y).2 ∈ 𝒪[F] := (Valuation.integer.integers (valuation F)).mem_of_integral
        (hy.map (((AlgHom.snd F F F).comp g.e.toAlgHom).restrictScalars 𝒪[F]))
      rw [mem_R_split, map_mul, e_algebraMap]
      exact ⟨(𝒪[F]).mul_mem g.q.2 i1, (𝒪[F]).mul_mem g.q.2 i2, (g.e y).1 - (g.e y).2,
        (𝒪[F]).sub_mem i1 i2, by simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩
    have hopen : IsOpen ((⟨L, some g, mu⟩ : Model F E).R : Set E) := by
      have hU : IsOpen ((fun x : E => algebraMap F E (g.q : F)⁻¹ * x) ⁻¹' (L.O : Set E)) :=
        h1.preimage (continuous_const.mul continuous_id)
      have h0 : ((⟨L, some g, mu⟩ : Model F E).R.toAddSubgroup : Set E) ∈ 𝓝 (0 : E) := by
        refine Filter.mem_of_superset (hU.mem_nhds (by simp [L.O.zero_mem])) ?_
        intro x hx
        have := hqO _ hx
        rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_mul] at this
      exact (⟨L, some g, mu⟩ : Model F E).R.toAddSubgroup.isOpen_of_mem_nhds h0
    refine ⟨hopen, IsCompact.of_isClosed_subset h2
      ((⟨L, some g, mu⟩ : Model F E).R.toAddSubgroup.isClosed_of_isOpen hopen) hRO, ?_⟩
    refine ⟨(hq0.isUnit.map (algebraMap F E)).unit, ?_, fun x => ?_⟩
    · have := hqO 1 L.O.one_mem
      rwa [mul_one] at this
    · obtain ⟨m, hm⟩ := h3 g.q g.q_irr x
      refine ⟨m + 1, ?_⟩
      have := hqO _ (hm m le_rfl)
      rw [← mul_assoc, ← pow_succ'] at this
      exact this
end Formalism.MainNotions.LocalModelPeriodLattices
