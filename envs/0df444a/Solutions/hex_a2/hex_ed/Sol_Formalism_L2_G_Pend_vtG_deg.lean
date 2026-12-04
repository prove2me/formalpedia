-- Prove2me | solution 1 for Formalism.L2.G.Pend.vtG_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:22.012781+00:00
-- url     : https://prove2.me/submissions/0afc174e-7f64-4879-93e4-6ab28383d436

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_G_Pend_wh_rename
import Theorems.hex_31.hex_5d.Thm_Formalism_L2_G_Pend_wh_dualWeyl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (m₀ : ℕ) (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v))
    (G : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf) (hG : G ∈ VtG X m₀ lam) :
    IsWeightedHomogeneous (wG X m₀ v s) G (∑ t, nuOf (lamAt (lam v) s) t) := by
  have hd : (∑ t, nuOf (lamAt (lam v) s) t) = ∑ v' : X.Pl, ∑ s' : Fin (X.G.P.n' v'),
      (if (⟨v', s'⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0) * ∑ t, nuOf (lamAt (lam v') s') t := by
    rw [Finset.sum_sigma' (Finset.univ : Finset X.Pl) (fun v' => (Finset.univ : Finset (Fin (X.G.P.n' v'))))
      (fun v' s' => (if (⟨v', s'⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0) *
        ∑ t, nuOf (lamAt (lam v') s') t)]
    rw [Finset.sum_eq_single (⟨v, s⟩ : Σ v : X.Pl, Fin (X.G.P.n' v))]
    · simp
    · intro b _ hb
      have : ¬ ((⟨b.1, b.2⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩) := hb
      rw [if_neg this, zero_mul]
    · intro h
      exact absurd (by simp) h
  rw [hd, ← mem_weightedHomogeneousSubmodule]
  unfold VtG at hG
  refine Submodule.span_le.2 ?_ hG
  rintro _ ⟨F, hF, rfl⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
  refine IsWeightedHomogeneous.prod _ _ _ fun v' _ => ?_
  have hv := hF v'
  unfold Vsp tensorLat at hv
  rw [← mem_weightedHomogeneousSubmodule]
  refine (Submodule.span_le (p := Submodule.comap (rename (fun x => (⟨v', x⟩ :
      Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) :
        MvPolynomial _ X.G.Kf →ₐ[X.G.Kf] MvPolynomial _ X.G.Kf).toLinearMap
      (weightedHomogeneousSubmodule X.G.Kf (wG X m₀ v s) _))).2 ?_ hv
  rintro _ ⟨Fs, hFs, rfl⟩
  show rename _ (∏ s', blockEmb X.G.Kf s' (Fs s')) ∈ weightedHomogeneousSubmodule X.G.Kf (wG X m₀ v s) _
  rw [mem_weightedHomogeneousSubmodule, map_prod]
  refine IsWeightedHomogeneous.prod _ _ _ fun s' _ => ?_
  unfold blockEmb
  rw [rename_rename]
  apply wh_rename
  have hw : (wG X m₀ v s ∘ ((fun x => (⟨v', x⟩ : Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) ∘
      fun y : Fin (m₀ + 1) × Fin (m₀ + 1) => (s', y))) =
      fun _ => (if (⟨v', s'⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0) := rfl
  rw [hw]
  have h1 : Fs s' ∈ (if Antitone (lamAt (lam v') s') then dualWeyl X.G.Kf (m₀ + 1) (m₀ + 1) (nuOf (lamAt (lam v') s'))
      else ⊥) := hFs s'
  split_ifs at h1 with ha
  · exact wh_dualWeyl (m₀ + 1) (m₀ + 1) (nuOf (lamAt (lam v') s'))
      (if (⟨v', s'⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨v, s⟩ then 1 else 0) h1
  · rw [(Submodule.mem_bot _).1 h1]
    exact isWeightedHomogeneous_zero _ _ _
end Formalism.L2.G.Pend
