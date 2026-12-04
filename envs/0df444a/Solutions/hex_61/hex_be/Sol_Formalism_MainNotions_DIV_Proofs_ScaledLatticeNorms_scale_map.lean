-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scale_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:54.253331+00:00
-- url     : https://prove2.me/submissions/b2f7f4af-8630-4421-8515-cfcab21f120f

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_08.hex_0c.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_normAt_nonneg
import Theorems.hex_c6.hex_50.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_normAt_frame_smul
import Theorems.hex_d7.hex_e7.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_nPl_pos
import Theorems.hex_e8.hex_6c.Thm_Formalism_BasicNotions_normAt_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5d.hex_b7.Thm_Formalism_HN_rerealize
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_f7.Thm_PI_WGB_mStarA_cc
import Theorems.hex_90.hex_0c.Thm_PI_WGB_mStarA_cl
import Theorems.hex_14.hex_30.Thm_PI_WGB_mStarA_lc
import Theorems.hex_25.hex_95.Thm_PI_WGB_mStarA_ll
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
attribute [local simp] PI.WGB.mStarA_cc
attribute [local simp] PI.WGB.mStarA_cl
attribute [local simp] PI.WGB.mStarA_lc
attribute [local simp] PI.WGB.mStarA_ll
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [Fintype κ] [DecidableEq κ]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    (b' : Basis κ K W) (X' : InfinitePlace K → Matrix κ κ ℂ) (hX' : ∀ v, IsUnit (X' v).det)
    (ψ : V →ₗ[K] W) (hψ : Function.Injective ψ) (c : ℝ) (hc : 0 < c)
    (hn : ∀ v x, Formalism.HermitianLatticesTheory.normAt b' X' v (ψ x) ^ 2 = c * Formalism.HermitianLatticesTheory.normAt b X v x ^ 2)
    (M : Submodule (𝓞 K) V) (hM : M.FG) (hM0 : M ≠ ⊥) :
    Formalism.HN.muDef b' X' (M.map (ψ.restrictScalars (𝓞 K))) = Formalism.HN.muDef b X M - Real.log c ∧
    Formalism.HN.muMaxDef b' X' (M.map (ψ.restrictScalars (𝓞 K))) = Formalism.HN.muMaxDef b X M - Real.log c := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  set a : ℝ := (Real.sqrt c)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 hs
  set X'' : InfinitePlace K → Matrix ι ι ℂ := fun v => ((a : ℝ) : ℂ) • X v with hX''
  have hX''u : ∀ v, IsUnit (X'' v).det := by
    intro v
    simp only [hX'', Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (by exact_mod_cast ha0.ne'))).mul (hX v)
  have hnorm : ∀ v x, Formalism.HermitianLatticesTheory.normAt b' X' v (ψ x) = Formalism.HermitianLatticesTheory.normAt b X'' v x := by
    intro v x
    rw [hX'', normAt_frame_smul b X v (hX v) a ha0.ne' x, abs_of_pos ha0, ha, inv_inv]
    rw [← Real.sqrt_sq (normAt_nonneg b' X' v (ψ x)), hn v x, Real.sqrt_mul hc.le,
      Real.sqrt_sq (normAt_nonneg b X v x)]
  obtain ⟨-, -, hsl, hmx, -⟩ := Formalism.HN.rerealize K V ι W κ b X'' b' X' ψ hX''u hX' hψ hnorm M hM
  obtain ⟨-, -, h3, -⟩ := Formalism.HN.twist K V ι b X (fun _ => a) hX (fun _ => ha0) M hM
  obtain ⟨hmu, hmax, -⟩ := h3 hM0
  have ht : (1 / (Formalism.HN.nPl K : ℝ)) * ∑ _v : InfinitePlace K, Real.log a = -(1 / 2) * Real.log c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hf := (nPl_pos (K := K)).ne'
    unfold Formalism.HN.nPl at hf ⊢
    rw [ha, Real.log_inv, Real.log_sqrt hc.le]
    field_simp
  have e1 : Formalism.HN.muDef b X'' M = Formalism.HN.muDef b X M - Real.log c := by
    rw [show Formalism.HN.muDef b X'' M = _ from hmu, ht]; ring
  have e2 : Formalism.HN.muMaxDef b X'' M = Formalism.HN.muMaxDef b X M - Real.log c := by
    rw [show Formalism.HN.muMaxDef b X'' M = _ from hmax, ht]; ring
  constructor
  · rw [← e1]; unfold Formalism.HN.muDef; rw [hsl]
  · rw [← e2]; unfold Formalism.HN.muMaxDef; rw [hmx]
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
