-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.cmpD_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:04.498376+00:00
-- url     : https://prove2.me/submissions/734c5871-a509-40fc-ac02-14693fb7858b

import Definitions.hex_c7.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_InNOfPiLam
import Definitions.hex_08.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamZero
import Theorems.hex_25.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_LevC_q_unit
import Theorems.hex_51.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_zero
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_89.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_ge
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_bf.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_smul_letter
import Theorems.hex_ca.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_succ
import Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_pow_apply_succ
import Theorems.hex_1f.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_phi
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (T : LocLat G Qp LL O) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) (A : ArcP n) (hA : A.OK) (c' : ZMod n)
    (hc' : c' ∈ A.cuts) (hT : Win W A T) :
    ∀ e : ℕ, ∃ t : ℕ, ∀ y, Formalism.MainNotions.LiftingTheory.InNΔi W T c' y →
      cmpD W T (abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y) =
        ((PD.p : LL) ^ t) • ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ e) (cmpD W T y) := by
  intro e
  induction e with
  | zero => exact ⟨0, fun y _ => by simp [lam_zero]⟩
  | succ e ih =>
    obtain ⟨t, ht⟩ := ih
    set H : ℕ := A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 with hHdef
    refine ⟨H + t, fun y hy => ?_⟩
    set z : W.DD T := abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y with hzdef
    obtain ⟨z', hz'N, hz'l, hzz'⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W hs hR h5 A hA c' hc' e T hT _
      (Formalism.MainNotions.UnusedSlot80.Relay2.Pp_phi W T c' e hy)
    rw [one_smul] at hzz'
    have hzN : z ∈ W.N T := by rw [hzdef, hzz']; exact hz'N.1
    have hzl : (letE (c' + (e : ZMod n)) : LetA O n) • z = z := by rw [hzdef, hzz']; exact hz'l
    have h5T := h5 T _ _ hT.1 (jumpsLet_of_win W A hA T hT)
    have hQ : W.Q = W.q := by simp [LocWach.Q, hs]
    set i : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with hidef
    have hzNl : z ∈ W.Nl T (i - 1) := by
      rw [show i - 1 = c' + (e : ZMod n) by rw [hidef]; push_cast; ring]
      exact ⟨z, hzN, by rw [LinearMap.smul_apply, LinearMap.id_apply]; exact hzl⟩
    have hM := h5T.1 i z hzNl
    rw [hQ] at hM
    have hMH : Mw A.G₀ A.S A.η (A.ty i) ≤ H := by
      have := Formalism.MainNotions.UnusedSlot80.ArcC.hs_ge A hA c' hc' (e + 1) (e + 1) (by omega) le_rfl
      rwa [Nat.sub_self] at this
    have hqN : W.q ^ H • W.φD T z ∈ W.N T := by
      obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hMH
      rw [hdd, pow_add, mul_comm, mul_smul]
      exact (W.N T).smul_mem _ hM
    have hφl : (letE i : LetA O n) • W.φD T z = W.φD T z := by
      have := φD_pow_letter W T (c' + (e : ZMod n)) z hzl 1
      rw [pow_one] at this
      rwa [show c' + (e : ZMod n) + ((1 : ℕ) : ZMod n) = i by rw [hidef]; push_cast; ring] at this
    have hql : (letE i : LetA O n) • (W.q ^ H • W.φD T z) = W.q ^ H • W.φD T z := by
      rw [smul_comm, hφl]
    obtain ⟨w, hw, w', hww, hw'⟩ := q_unit W hR hp0
    have hp0w : ps W 0 = w' * W.q := by
      rw [hw, ← mul_assoc, mul_comm w', hww, one_mul]
    have e1 : abelian₂ W A i (e + 1) • ((W.φD T) ^ (e + 1)) y = w' ^ H • (W.q ^ H • W.φD T z) := by
      rw [hidef, lam_succ, pow_apply_succ, smul_smul, hzdef, φD_smulA, smul_smul, hp0w]
      unfold LamUp
      congr 1; ring
    have hk : W.Q ^ H • W.φD T ((⟨z, hzN⟩ : ↥(W.N T)) : W.DD T) ∈ W.N T := by rw [hQ]; exact hqN
    have e2 := h3.2.2 ⟨z, hzN⟩ H hk
    have e3 : (⟨W.Q ^ H • W.φD T z, hk⟩ : ↥(W.N T)) = ⟨W.q ^ H • W.φD T z, hqN⟩ := Subtype.ext (by show W.Q ^ H • W.φD T z = W.q ^ H • W.φD T z; rw [hQ])
    rw [e3] at e2
    rw [e1, Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T ((W.N T).smul_mem _ hqN),
      Formalism.MainNotions.UnusedSlot80.ArcF.cmp_smul_letter W T i _ _ hqN hql, e2, Pi.pow_apply, map_pow, hw', one_pow, map_one,
      one_smul, ← Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hzN, hzdef, ht y hy, map_smul, smul_smul, ← pow_add, pow_succ' _ e,
      Module.End.mul_apply]
end Formalism.MainNotions.UnusedSlot80.LevC
