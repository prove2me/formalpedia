-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ToolsR.modp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:23.16866+00:00
-- url     : https://prove2.me/submissions/ce4a1705-e453-4d3c-a074-391107232bc2

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Theorems.hex_25.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_eat_qP
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_8c.hex_1c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_A__581aa4b9031b
import Theorems.hex_4f.hex_b2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
open Formalism.MainNotions.WachCoordinates
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.ToolsR
theorem _root_.solution (hR : RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) : ∀ s : ℕ, ∃ v ∈ W.AΔ, IsUnit v ∧
    ∃ r : LetA O n, (W.φA ^ s) W.π₀ = v * W.π₀ ^ (PD.p ^ s) + ((PD.p : ℕ) : LetA O n) * r
  | 0 => ⟨1, W.AΔ.one_mem, isUnit_one, 0, by simp⟩
  | s + 1 => by
    obtain ⟨v, hvΔ, hvu, r, hr⟩ := solution hR hp0 s
    obtain ⟨w, hw⟩ := hR.2.2.2.2.2.1
    rw [eat_qP] at hw
    have hwΔ := w_AΔ hR hp0 hw
    set a := (W.φA ^ s) W.π₀ with ha
    have hq : (W.φA ^ s) (qP W) = a + ((PD.p : ℕ) : LetA O n) := by
      unfold qP; rw [map_add, map_natCast]
    have e : (W.φA ^ (s + 1)) W.π₀ = (W.φA ^ s) w * a * (a + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1) := by
      rw [pow_succ, AlgHom.mul_apply, hw, map_mul, map_mul, map_pow, hq]
    have d1 : ((PD.p : ℕ) : LetA O n) ∣ a * (a + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1) - a ^ PD.p := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (a + ((PD.p : ℕ) : LetA O n)) a (PD.p - 1)
      have e1 : a ^ PD.p = a * a ^ (PD.p - 1) := by
        rw [← pow_succ']; congr 1; have := two_le (PD := PD); omega
      refine ⟨a * c, ?_⟩
      rw [e1, ← mul_sub, hc]
      ring
    have d2 : ((PD.p : ℕ) : LetA O n) ∣ a ^ PD.p - (v * W.π₀ ^ (PD.p ^ s)) ^ PD.p := by
      have := sub_dvd_pow_sub_pow a (v * W.π₀ ^ (PD.p ^ s)) PD.p
      have hra : a - v * W.π₀ ^ (PD.p ^ s) = ((PD.p : ℕ) : LetA O n) * r := by rw [hr]; ring
      rw [hra] at this
      exact dvd_trans (dvd_mul_right _ _) this
    obtain ⟨c, hc⟩ : ((PD.p : ℕ) : LetA O n) ∣ (W.φA ^ (s + 1)) W.π₀ -
        ((W.φA ^ s) w * v ^ PD.p) * W.π₀ ^ (PD.p ^ (s + 1)) := by
      rw [e]
      have : (W.φA ^ s) w * a * (a + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1) -
          ((W.φA ^ s) w * v ^ PD.p) * W.π₀ ^ (PD.p ^ (s + 1)) =
          (W.φA ^ s) w * ((a * (a + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1) - a ^ PD.p) +
            (a ^ PD.p - (v * W.π₀ ^ (PD.p ^ s)) ^ PD.p)) := by
        rw [pow_succ PD.p s, pow_mul]; ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_add d1 d2) _
    refine ⟨(W.φA ^ s) w * v ^ PD.p, W.AΔ.mul_mem (φpow_AΔ s hwΔ) (W.AΔ.pow_mem hvΔ _),
      (w.isUnit.map (W.φA ^ s)).mul (hvu.pow _), c, ?_⟩
    linear_combination hc
end Formalism.MainNotions.UnusedSlot80.ToolsR
