-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.zhatReduce_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:25.312881+00:00
-- url     : https://prove2.me/submissions/c82d3d4d-bc91-435a-b31b-9cfb3b5b5149

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_8e.hex_42.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermCarrierStable
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_0c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatRed
import Theorems.hex_3c.hex_3a.Thm_PI_TermsAtPtFiniteW_star_int
import Theorems.hex_cb.hex_a7.Thm_PI_TermsAtPtFiniteW_zhatOM_eq
import Theorems.hex_44.hex_bd.Thm_PI_TermsAtPtFiniteW_sgn_conj_entry
import Theorems.hex_4b.hex_1a.Thm_PI_TermsAtPtFiniteW_upB_sgn
import Theorems.hex_27.hex_2b.Thm_PI_TermsAtPtFiniteW_starO_upB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_31.hex_a3.Thm_Formalism_L2_SG_Saturated_frame_mapL
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_25.hex_f9.Thm_PI_TCS_termStable_holds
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
import Theorems.hex_0c.hex_4f.Thm_term_function_const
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
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW
theorem _root_.solution (hC : CellReduce) (hF : FrameOp) (hR : CarrierRow) (hI : ZhatIntegral) :
    ZhatReduce := by
  intro D u u' _hsig F0 Λ hΛ w
  obtain ⟨b1, hb1, hF1⟩ := hF D u
  obtain ⟨b2, hb2, hF2⟩ := hF D u'
  have hb : (((b1 * b2 : ℕ)) : 𝓞 D.host.E) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap (𝓞 D.host.E) D.host.E) h
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) h'
  obtain ⟨Zs0, hfin, hred⟩ := hC D.host.E (D.R.rS + 1) w _ hb
  let Sg : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E := (sgnM D.R.rS).map (Int.cast)
  refine ⟨(fun M => M * Sg) '' Zs0, hfin.image _, ?_⟩
  rintro x ⟨hG, hcell⟩
  have hint := hI D u u' F0 Λ hΛ x.1 x.2
  have hintO : ∀ i j, ∃ o : 𝓞 D.host.E, (o : D.host.E) = ZhatOM (ZhatL (lf D F0) x.1) i j := by
    intro i j
    obtain ⟨o, ho⟩ := hint i j
    refine ⟨(-1) ^ (D.R.rS - j.val) * o, ?_⟩
    simp [ZhatOM, ho]
  obtain ⟨A, B, hA, hB, hmem⟩ := hred _ hintO hcell
  let Bo := (sgnM D.R.rS).map (Int.cast : ℤ → 𝓞 D.host.E) * B * (sgnM D.R.rS).map (Int.cast : ℤ → 𝓞 D.host.E)
  have hBo : UpB ((b2 : ℕ) : 𝓞 D.host.E) Bo := upB_sgn D D.R.rS b1 b2 B hB
  obtain ⟨hrow, hlf⟩ := hR D u u' F0 Λ hΛ x.1 x.2
  obtain ⟨m, hm, hmact⟩ := hF2 x.1.fl Λ hrow Bo hBo
  rw [hlf] at hm hmact
  choose st hst using fun i j => star_int D (A j i)
  have hAo := starO_upB D b1 b2 A hA st hst
  obtain ⟨n0, hn0, hn0act⟩ := hF1 F0 Λ hΛ st hAo
  have hn := PI.DCRelEquiv.UnitaryGroupMassFormula.nlam_inv hn0
  have hiso : n0⁻¹ * m ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem hn.1.1 hm.1.1
  let y : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) := Formalism.L2.SG.Saturated.mapL (n0⁻¹ * m) hiso x.1
  have hdc : DCRel Λ (lf D F0) x.1 y :=
    ⟨n0⁻¹, hn, m, hm, fun a => by simp [y, Formalism.L2.SG.Saturated.frame_mapL],
      by simp [y, Formalism.L2.SG.Saturated.mapL]⟩
  have hy : PD D Λ (lf D F0) u' y := PI.TCS.termStable_holds D u u' F0 Λ hΛ x y hdc
  have hGy : Gval (lf D F0) x.1 = Gval (lf D F0) y :=
    (term_function_const D u u' F0 Λ hΛ).1 x ⟨y, hy⟩ hdc
  refine ⟨⟨y, hy⟩, Quot.sound hdc, hGy ▸ hG, ?_⟩
  have key : ∀ {T1 T2 : D.host.E} (F1 : LFlag (VS D) D.R.rS T1) (F2 : LFlag (VS D) D.R.rS T2) a b,
      ZhatL F1 F2 a b = (VS D).hT (frame F1 a) (frame F2 b) := fun _ _ _ _ => rfl
  have hfy : ∀ b, frame y b = n0⁻¹ (m (frame x.1 b)) := fun b => by
    simp [y, Formalism.L2.SG.Saturated.frame_mapL]
  have hiso0 : ∀ v w, (VS D).hT (n0 v) (n0 w) = (VS D).hT v w := hn0.1.1
  have hZ : ZhatL (lf D F0) y =
      (A.map fun x => (x : D.host.E)) * ZhatL (lf D F0) x.1 * (Bo.map fun x => (x : D.host.E)) := by
    ext a b
    rw [key, hfy]
    have h1 : (VS D).hT (frame (lf D F0) a) (n0⁻¹ (m (frame x.1 b))) =
        (VS D).hT (n0 (frame (lf D F0) a)) (m (frame x.1 b)) := by
      rw [← hiso0 (frame (lf D F0) a) (n0⁻¹ (m (frame x.1 b)))]
      congr 1
      exact n0.apply_symm_apply _
    rw [h1, hn0act a, hmact b]
    simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, ← key]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hst, starRingEnd_apply, star_star]
    ring
  have hBo' : (Bo.map fun x => (x : D.host.E)) = Sg * (B.map fun x => (x : D.host.E)) * Sg := by
    ext i j
    simp only [Bo, Sg, Matrix.map_apply, sgn_conj_entry]
    push_cast
    ring
  refine ⟨(A.map fun x => (x : D.host.E)) * ZhatOM (ZhatL (lf D F0) x.1) * B.map fun x => (x : D.host.E),
    hmem, ?_⟩
  show _ * Sg = _
  rw [hZ, hBo', zhatOM_eq]
  simp only [Sg, Matrix.mul_assoc]
end PI.TermsAtPtFiniteW
