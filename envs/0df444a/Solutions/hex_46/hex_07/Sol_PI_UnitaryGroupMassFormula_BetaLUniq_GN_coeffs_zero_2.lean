-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.BetaLUniq.GN.coeffs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:25.301866+00:00
-- url     : https://prove2.me/submissions/2811e5fd-175e-4961-8f98-620b47160cad

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_63.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_self_sum
import Theorems.hex_dd.hex_5c.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_Dl_succ
import Theorems.hex_40.hex_f0.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_Dl_r
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.GN
theorem _root_.solution {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (c c' : Fin (r + 1) → E)
    (w : S.V) (hw : w = ∑ a, c a • F.fvec a + ∑ b, c' b • F'.fvec b)
    (h1 : ∀ a, S.hT (F.fvec a) w = 0) (h2 : ∀ b, S.hT (F'.fvec b) w = 0)
    (hG : Gflag F F' ≠ 0) : c = 0 ∧ c' = 0 := by
  have hl1 : ∀ a, S.hT (F.fvec a) w = (Pi.single (Fin.last r) (-T * c (Fin.last r)) : Fin (r + 1) → E) a +
      (Zhat F F' *ᵥ c') a := by
    intro a
    rw [hw, map_add, map_sum, map_sum, ← self_sum F c a]
    simp only [map_smul, smul_eq_mul]
    congr 1
    simp only [mulVec, dotProduct, Zhat, brS]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  have hl2 : ∀ b, S.hT (F'.fvec b) w = ((Zhat F F')ᴴ *ᵥ c) b +
      (Pi.single (Fin.last r) (-T' * c' (Fin.last r)) : Fin (r + 1) → E) b := by
    intro b
    rw [hw, map_add, map_sum, map_sum, ← self_sum F' c' b]
    simp only [map_smul, smul_eq_mul]
    congr 1
    simp only [mulVec, dotProduct, conjTranspose_apply, Zhat, brS]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← S.herm.eq (F.fvec a) (F'.fvec b), starRingEnd_apply, mul_comm]
  have k1 : Zhat F F' *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)) := by
    funext a
    have h7 := hl1 a
    rw [h1 a] at h7
    have e : (Pi.single (Fin.last r) (T * c (Fin.last r)) : Fin (r + 1) → E) a =
        -((Pi.single (Fin.last r) (-T * c (Fin.last r)) : Fin (r + 1) → E) a) := by
      rw [neg_mul, Pi.single_neg, Pi.neg_apply, neg_neg]
    rw [e]
    linear_combination -h7
  have k2 : (Zhat F F')ᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)) := by
    funext b
    have h7 := hl2 b
    rw [h2 b] at h7
    have e : (Pi.single (Fin.last r) (T' * c' (Fin.last r)) : Fin (r + 1) → E) b =
        -((Pi.single (Fin.last r) (-T' * c' (Fin.last r)) : Fin (r + 1) → E) b) := by
      rw [neg_mul, Pi.single_neg, Pi.neg_apply, neg_neg]
    rw [e]
    linear_combination -h7
  have hG' : det (Zhat F F') * star (det (Zhat F F')) - T * T' *
      (det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc) *
        star (det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc))) ≠ 0 := by
    rw [← Dl_succ, ← Dl_r]
    exact hG
  exact key (Zhat F F') T T' c c' k1 k2 hG'
end PI.UnitaryGroupMassFormula.BetaLUniq.GN
