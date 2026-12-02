-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.isLatIn_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:58.782324+00:00
-- url     : https://prove2.me/submissions/2b527704-d5d8-4d14-bc25-259f73f58392

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_6f.hex_27.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_ne_top
import Theorems.hex_3a.hex_13.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_add
import Theorems.hex_4e.hex_fb.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_isLatIn_of_le
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_09.hex_39.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_ne_top
import Theorems.hex_ae.hex_d5.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_of_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution {B Y V : Submodule R W} (hB : IsLatIn B V) (hfg : Y.FG) (hYV : Y ≤ V) (C : ℤ)
    (hC : ∀ T : Submodule R W, IsLatIn T V → Y ≤ T → Formalism.IrreducibleCountingLemmas.TW.sIdx B T ≤ C) : IsLatIn Y V := by
  set m := IsLocalRing.maximalIdeal R with hm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ m := by rw [hm, hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ
  have : IsNoetherian R B := isNoetherian_of_fg_of_noetherian B hB.1
  have fgle : ∀ N : Submodule R W, N ≤ B → N.FG := by
    intro N hN
    have h2 : (N.comap B.subtype).FG := IsNoetherian.noetherian _
    have h3 := h2.map B.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hN] at h3
  let Nn : ℕ → Submodule R W := fun n => (m ^ n) • B
  have hNB : ∀ n, Nn n ≤ B := fun n => Submodule.smul_le_right
  have hNlat : ∀ n, IsLatIn (Nn n) V := by
    intro n
    refine ⟨fgle _ (hNB n), (hNB n).trans hB.2.1, ?_⟩
    intro x hx
    obtain ⟨c, hc, h⟩ := hB.2.2 x hx
    refine ⟨ϖ ^ n * c, mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) hc, ?_⟩
    rw [mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hϖm n) h
  let T : ℕ → Submodule R W := fun n => Y ⊔ Nn n
  have hT : ∀ n, IsLatIn (T n) V := fun n =>
    isLatIn_of_le (hNlat n) (hfg.sup (hNlat n).1) le_sup_right (sup_le hYV (hNlat n).2.1)
  by_cases hex : ∃ n, Nn n ≤ Y
  · obtain ⟨n, hn⟩ := hex
    exact isLatIn_of_le (hNlat n) hfg hn hYV
  · exfalso
    rw [not_exists] at hex
    have hsucc : ∀ n, Nn (n + 1) = m • Nn n := by
      intro n
      show (m ^ (n + 1)) • B = m • ((m ^ n) • B)
      rw [pow_succ', Submodule.mul_smul]
    have hle : ∀ n, T (n + 1) ≤ T n := by
      intro n
      refine sup_le_sup_left ?_ Y
      rw [hsucc]
      exact Submodule.smul_le_right
    have hne : ∀ n, ¬ T n ≤ T (n + 1) := by
      intro n h
      apply hex n
      have h1 : Nn n ≤ Y ⊔ m • Nn n := by
        rw [← hsucc]
        exact le_sup_right.trans h
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (hNlat n).1
        (by rw [hm, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) h1
    have hstep : ∀ n, Formalism.IrreducibleCountingLemmas.TW.sIdx B (T n) + 1 ≤ Formalism.IrreducibleCountingLemmas.TW.sIdx B (T (n + 1)) := by
      intro n
      have a := sIdx_add hB (hT n) (hT (n + 1))
      have h0 : relLen (T (n + 1)) (T n) = 0 := Formalism.IrreducibleCountingLemmas.TW.Idx.relLen_of_le (hle n)
      have h1 : relLen (T n) (T (n + 1)) ≠ 0 := by
        unfold relLen
        rw [Ne, Module.length_eq_zero_iff]
        intro h
        refine hne n fun x hx => ?_
        have h9 := h.elim (Submodule.Quotient.mk (p := (T (n + 1)).comap (T n).subtype) ⟨x, hx⟩) 0
        rw [Submodule.Quotient.mk_eq_zero] at h9
        exact h9
      have h2 := relLen_ne_top (hT n) (hT (n + 1))
      have h3 : 1 ≤ (relLen (T n) (T (n + 1))).toNat := by
        obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h2
        rw [← ha] at h1 ⊢
        simp only [ENat.toNat_natCast]
        have : a ≠ 0 := by rintro rfl; exact h1 rfl
        omega
      have h4 : Formalism.IrreducibleCountingLemmas.TW.sIdx (T n) (T (n + 1)) = ((relLen (T n) (T (n + 1))).toNat : ℤ) := by
        unfold Formalism.IrreducibleCountingLemmas.TW.sIdx
        rw [h0]; simp
      omega
    have hall : ∀ n : ℕ, Formalism.IrreducibleCountingLemmas.TW.sIdx B (T 0) + n ≤ Formalism.IrreducibleCountingLemmas.TW.sIdx B (T n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hstep n; push_cast; omega
    have h5 := hall (C - Formalism.IrreducibleCountingLemmas.TW.sIdx B (T 0) + 1).toNat
    have h6 := hC _ (hT (C - Formalism.IrreducibleCountingLemmas.TW.sIdx B (T 0) + 1).toNat) le_sup_left
    have h7 := Int.self_le_toNat (C - Formalism.IrreducibleCountingLemmas.TW.sIdx B (T 0) + 1)
    omega
end Formalism.MainNotions.IntegralHeckeForms.Idx
