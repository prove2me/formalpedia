-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_Dseg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:04:19.615279+00:00
-- url     : https://prove2.me/submissions/4078f612-88aa-4f4b-89ab-903591d5cded

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_3b.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_det_pow_sub
import Theorems.hex_99.hex_7e.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_hr
import Theorems.hex_77.hex_46.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_T_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_add_mul_alt
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
import Theorems.hex_90.hex_24.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Arow_shift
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j x : ℤ) (hx : x ∈ nonW X.Fr j) :
    ∃ h ∈ X.SS, phSeg O K p X.Fr j (Dseg X.Fr O K x) =
      X.DsO ((posOf n' x).val : ℤ) ^ (p ^ (zF X.Fr j - x).toNat) + (p : AA) * h := by
  obtain ⟨h, hh, he⟩ := ph_det_pow_sub X.SS p (zF X.Fr j - x).toNat
    (topPairingMatrix p O X.Fr X.hH.2.2.1 ((posOf n' x).val : ℤ)) (ph_T_mem X _)
  refine ⟨h, hh, ?_⟩
  rw [Ctx.DsO, ← he]
  unfold Dseg
  rw [AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun l i => ?_)
  have hA := window_holds_even_tops n' r X.Fr X.L₁ X.N₁ X.hV X.hH.2.2.2.2 (ph_hr X) x l.val l.2
  have hxz : x ≤ zF X.Fr j := by
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
    exact (Finset.mem_Icc.1 this).2
  have hs : x = ((posOf n' x).val : ℤ) + n' * (x / n') := by
    rw [posOf_val]; exact (Int.emod_add_mul_ediv x n').symm
  have hAr : Arow X.Fr x l.val = Arow X.Fr ((posOf n' x).val : ℤ) l.val + n' * (x / n') := by
    conv_lhs => rw [hs]
    exact ph_Arow_shift X.Fr X.hV X.hH.2.2.2.2 (ph_hr X) _ _ _ l.2
  show phSeg O K p X.Fr j (MvPolynomial.X (Arow X.Fr x l.val, Fin.castAdd K i)) =
    (MvPolynomial.X (posOf n' (Arow X.Fr ((posOf n' x).val : ℤ) l.val), Fin.castLE X.hH.2.2.1 i) ^
      rowPowerExponent p X.Fr ((posOf n' x).val : ℤ) l.val) ^ p ^ (zF X.Fr j - x).toNat
  unfold phSeg rowPowerExponent
  rw [aeval_X, ← pow_mul, ← pow_add]
  have e1 : posOf n' (Arow X.Fr x l.val) = posOf n' (Arow X.Fr ((posOf n' x).val : ℤ) l.val) := by
    rw [hAr, posOf_add_mul_alt]
  have e2 : X.Fr.dist j (Arow X.Fr x l.val) =
      (((posOf n' x).val : ℤ) - Arow X.Fr ((posOf n' x).val : ℤ) l.val).toNat + (zF X.Fr j - x).toNat := by
    unfold Frames.dist
    unfold zF at hxz ⊢
    have := hA.2.2
    omega
  simp only [e1, e2]
  rfl
end Formalism.MainNotions.G.symbolGeneratorData
