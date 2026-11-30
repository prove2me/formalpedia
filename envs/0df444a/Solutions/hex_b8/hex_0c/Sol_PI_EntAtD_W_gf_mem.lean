-- Prove2me | solution 1 for PI.EntAtD.W.gf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:50:42.597502+00:00
-- url     : https://prove2.me/submissions/e38463be-341c-4192-912a-5c0fb2238e4b

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
import Theorems.hex_cd.hex_5c.Thm_PI_EntAtD_W_nzc_cons
import Theorems.hex_3f.hex_88.Thm_PI_EntAtD_W_zeroCount_cons
import Theorems.hex_00.hex_37.Thm_PI_EntAtD_W_Gf_cons
import Theorems.hex_24.hex_c4.Thm_PI_EntAtD_W_zf_dRow
import Theorems.hex_d6.hex_b5.Thm_PI_EntAtD_W_dRow_comm
import Theorems.hex_a3.hex_12.Thm_PI_EntAtD_W_sdeg_comm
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
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}
namespace PI.EntAtD.W
theorem _root_.solution (t : H) (L : List (ℕ × Fin N1)) :
    ∀ (h : PolyXZ H N0 N1) (k : ℕ), (∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) →
      SDegD (fun b : Fin N1 => dRow (N0 := N0) t 0 b) k h →
      Gf t (L.map (lfo (N0 := N0) t)).prod h ∈ Submodule.span ℤ (GS t L k) := by
  induction L with
  | nil =>
    intro h k _ _
    simp [Gf]
  | cons c L ih =>
    intro h k hh hk
    rw [List.map_cons, List.prod_cons, Gf_cons]
    apply add_mem
    · by_cases hc : c.1 = 0
      · cases k with
        | zero =>
          have e : dRow (N0 := N0) t c.1 c.2 h = 0 := by
            rw [hc]
            simp only [SDegD] at hk
            exact hk c.2
          rw [e, mul_zero]
          exact zero_mem _
        | succ k =>
          apply Submodule.subset_span
          refine ⟨L, dRow (N0 := N0) t c.1 c.2 h, k, rfl, zf_dRow t _ _ h hh, ?_, ?_⟩
          · rw [hc]
            simp only [SDegD] at hk
            exact hk c.2
          · unfold RelL
            rw [nzc_cons, zeroCount_cons, if_pos hc, if_pos hc]
            omega
      · apply Submodule.subset_span
        refine ⟨L, dRow (N0 := N0) t c.1 c.2 h, k, rfl, zf_dRow t _ _ h hh,
          sdeg_comm _ (dRow (N0 := N0) t c.1 c.2) (fun j x => dRow_comm t 0 j c.1 c.2 x) (map_zero _) k h hk, ?_⟩
        unfold RelL
        rw [nzc_cons, zeroCount_cons, if_neg hc, if_neg hc]
        omega
    · have key : ∀ x ∈ Submodule.span ℤ (GS (N0 := N0) t L k),
          lfo t c * x ∈ Submodule.span ℤ (GS (N0 := N0) t (c :: L) k) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨L', h', k', rfl, h1, h2, h3⟩ := hx
          apply Submodule.subset_span
          refine ⟨c :: L', h', k', ?_, h1, h2, ?_⟩
          · simp only [tmL, List.map_cons, List.prod_cons, mul_assoc]
          · unfold RelL at h3 ⊢
            rw [nzc_cons, nzc_cons, zeroCount_cons, zeroCount_cons]
            split_ifs <;> omega
        | zero => rw [mul_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
        | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
      exact key _ (ih h k hh hk)
end PI.EntAtD.W
