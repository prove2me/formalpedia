-- Prove2me | solution 1 for PI.OrbJet.OrbW.restricted_jet_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:07.796283+00:00
-- url     : https://prove2.me/submissions/eb0ff7d8-86ee-4bd6-9435-2e71c15a1082

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
import Theorems.hex_4b.hex_59.Thm_PI_OrbJet_OrbW_hasSubst_Clog
import Theorems.hex_62.hex_4e.Thm_PI_OrbJet_OrbW_hasSubst_log
import Theorems.hex_a1.hex_6d.Thm_PI_OrbJet_OrbW_hasSubst_Cjet
import Theorems.hex_e5.hex_b5.Thm_PI_OrbJet_OrbW_hasSubst_jet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_56.Thm_PI_OrbJet_OrbW_hasSubst_orbX
import Theorems.hex_05.hex_b6.Thm_PI_OrbJet_OrbW_killCompl_beAll
import Theorems.hex_9b.hex_c5.Thm_PI_OrbJet_OrbW_killCompl_logPl_emb
import Theorems.hex_4b.hex_96.Thm_PI_OrbJet_OrbW_killCompl_logPl_off
import Theorems.hex_f6.hex_e2.Thm_PI_OrbJet_OrbW_killCompl_subst_of
import Theorems.hex_74.hex_17.Thm_PI_OrbJet_OrbW_restr_eq_killCompl
import Theorems.hex_03.hex_03.Thm_PI_OrbShared_killCompl_subst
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
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (R : Finset (Pl D)) (hR : IsReps D p R)
    (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p])
    (hcc : ∀ r ∈ R, constantCoeff (be r) = 0)
    (Th U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
    (hEq : subst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) Th =
      U * subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)))
    {r : Pl D} (hr : r ∈ R) :
    subst (fun v : ZMod (nP D p) × Fin N0 × Fin N1 => C ep * jetLogG p (nP D p) v) (restr D p r Th) =
      killCompl (orbEmb D p r (Fin N0 × Fin N1)) U *
        subst (jetLogG p (nP D p) (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (sg r • ∑ a : Fin N0, ∑ b : Fin N1,
          subst (fun s : ZMod (nP D p) =>
            (X (s, a, b) : MvPowerSeries (ZMod (nP D p) × Fin N0 × Fin N1) ℂ_[p])) (be r))) := by
  set e := orbEmb D p r (Fin N0 × Fin N1) with he
  have hk := congrArg (killCompl e) hEq
  have hA : killCompl e (subst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) Th) =
      subst (fun v : ZMod (nP D p) × Fin N0 × Fin N1 => C ep * jetLogG p (nP D p) v) (killCompl e Th) := by
    refine killCompl_subst_of e _ _ (hasSubst_Clog D p ep) (hasSubst_Cjet p (nP D p) ep) ?_ ?_ Th
    · intro w
      rw [map_mul, killCompl_C, he, killCompl_logPl_emb]
    · intro t ht
      rw [map_mul, killCompl_logPl_off D p r t ht, mul_zero]
  have hL : ∀ F : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p],
      killCompl e (subst (logPl D p (β := Fin N0 × Fin N1)) F) =
        subst (jetLogG p (nP D p) (β := Fin N0 × Fin N1)) (killCompl e F) := by
    intro F
    refine killCompl_subst_of e _ _ (hasSubst_log D p) (hasSubst_jet p (nP D p)) ?_ ?_ F
    · intro w; rw [he, killCompl_logPl_emb]
    · intro t ht; exact killCompl_logPl_off D p r t ht
  have hccAll : constantCoeff (beAll D p (N0 := N0) (N1 := N1) R sg be) = 0 := by
    unfold beAll
    rw [map_sum]
    have hsm : ∀ (c : ℂ_[p]) (f : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]),
        constantCoeff f = 0 → constantCoeff (c • f) = 0 := by
      intro c f h
      rw [← coeff_zero_eq_constantCoeff_apply] at h ⊢
      simp [h]
    refine Finset.sum_eq_zero fun r' hr' => hsm _ _ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    exact constantCoeff_subst_eq_zero (hasSubst_orbX D p r' a b) (fun s => by simp) (hcc r' hr')
  have hE : killCompl e (OJ.expS ℂ_[p] (beAll D p (N0 := N0) (N1 := N1) R sg be)) =
      OJ.expS ℂ_[p] (killCompl e (beAll D p (N0 := N0) (N1 := N1) R sg be)) := by
    unfold OJ.expS PowerSeries.subst
    exact killCompl_subst e (hasSubst_of_constantCoeff_zero fun _ => hccAll) _
  rw [map_mul, hA, hL, hE, killCompl_beAll D p R hR sg be hcc hr] at hk
  rw [restr_eq_killCompl, ← he]
  exact hk
end PI.OrbJet.OrbW
