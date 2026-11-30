-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.famS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:06.30724+00:00
-- url     : https://prove2.me/submissions/3441d97b-8c35-45e5-aea2-6b2ab31ce02b

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Theorems.hex_93.hex_08.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_unit_of_res_ne
import Theorems.hex_5d.hex_c0.Thm_Formalism_MainNotions_flipOneThree_Pf_det_updateCol_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_dd.Thm_Formalism_MainNotions_flipOneThree_Pf_edgeS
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (v : Fin k → R.W ⧸ Ideal.span {(p : R.W)}) (hv : v ≠ 0) :
    ∃ e : Edge R.W R.Qq k, IsEdge p n' 1 e ∧ e.src = colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq) ∧
      ∃ vt : Fin k → R.W, (∀ i, R.res (vt i) = v i) ∧
        ((fun i => (p : R.Qq)⁻¹ * algebraMap R.W R.Qq (vt i)) ∈ e.tgt) ∧
        ∀ x ∈ e.tgt, ∃ (y : R.W) (s : Fin k → R.W),
          x = fun i => algebraMap R.W R.Qq (vt i) * (p : R.Qq)⁻¹ * algebraMap R.W R.Qq y +
            algebraMap R.W R.Qq (s i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  choose vt hvt using fun i => Ideal.Quotient.mk_surjective (v i)
  have hres : ∀ i, R.res (vt i) = v i := hvt
  have hu : IsUnit (vt j) := R.unit_of_res_ne (by rw [hres]; exact hj)
  let V : Matrix (Fin k) (Fin k) R.W := (1 : Matrix (Fin k) (Fin k) R.W).updateCol j vt
  have hV : IsUnit V.det := by
    show IsUnit ((1 : Matrix (Fin k) (Fin k) R.W).updateCol j vt).det
    rw [det_updateCol_one]
    exact hu
  refine ⟨_, edgeS R V hV j, rfl, vt, hres, ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨j, ?_⟩
    funext i
    simp [V, mapM, dj, Matrix.mul_diagonal, Matrix.updateCol_apply]
    try ring
  · intro x hx
    unfold colSpan at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c0, rfl⟩ := hx
      by_cases hc : c0 = j
      · subst hc
        refine ⟨1, 0, ?_⟩
        funext i
        simp [V, mapM, dj, Matrix.mul_diagonal, Matrix.updateCol_apply]
        try ring
      · refine ⟨0, fun i => (1 : Matrix (Fin k) (Fin k) R.W) i c0, ?_⟩
        funext i
        simp [V, mapM, dj, Matrix.mul_diagonal, Matrix.updateCol_apply, hc]
        try ring
    | zero =>
      exact ⟨0, 0, by funext i; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨y1, s1, rfl⟩ := hx
      obtain ⟨y2, s2, rfl⟩ := hy
      exact ⟨y1 + y2, s1 + s2, by funext i; simp only [Pi.add_apply, map_add]; ring⟩
    | smul r x _ hx =>
      obtain ⟨y1, s1, rfl⟩ := hx
      exact ⟨r * y1, r • s1, by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
        ring⟩
end Formalism.MainNotions.flipOneThree.Pf
