-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.NE_q_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T17:09:44.613335+00:00
-- url     : https://prove2.me/submissions/accf13b5-e495-45c1-ae6b-e9b6e7de2467

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
import Theorems.hex_93.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_nonneg
import Theorems.hex_63.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_mono
import Theorems.hex_ce.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_tensV_le
import Theorems.hex_87.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_formB_self_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {D' : Submodule ℂ H'}
    (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ D) (E' : Fin n → Fin n → Module.End ℂ D')
    (S : Submodule ℂ (Fin n → D)) (hS : ∀ a b, ∀ f ∈ S, tensV E a b f ∈ S)
    (q : (Fin n → D) → D') (P : Module.End ℂ (Fin n → D)) (d : ℕ)
    (hP : ∀ j, ∃ C : ℝ, ∀ f ∈ S, NT E j (P f) ≤ C * NT E (j + d) f)
    (ka : ℝ) (hka : ka ≠ 0)
    (hT2 : ∀ a b, ∀ f ∈ S, q (tensV E a b f) = E' a b (q f))
    (hT3 : ∀ f ∈ S, ((ka * ‖((q f : D') : H')‖ ^ 2 : ℝ) : ℂ) = formB ε (P f) (P f)) (j : ℕ) :
    ∃ C : ℝ, ∀ f ∈ S, NE E' j (q f) ≤ C * NT E (j + d) f := by
  obtain ⟨C0, hC0⟩ := hP 0
  set C1 := max C0 0 with hC1
  have hk : 0 < |ka| := abs_pos.mpr hka
  set C' := C1 / Real.sqrt |ka| with hC'
  have hC'0 : 0 ≤ C' := div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hq0 : ∀ g ∈ S, ‖((q g : D') : H')‖ ≤ C' * NT E d g := by
    intro g hg
    have h1 := congrArg norm (hT3 g hg)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖((q g : D') : H')‖)] at h1
    have h2 : |ka| * ‖((q g : D') : H')‖ ^ 2 ≤ (C1 * NT E d g) ^ 2 := by
      rw [h1]
      refine (formB_self_le ε E _).trans (pow_le_pow_left₀ (NT_nonneg E 0 _) ?_ 2)
      have h4 : C0 * NT E (0 + d) g ≤ C1 * NT E d g := by
        rw [zero_add]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (NT_nonneg E d g)
      exact (hC0 g hg).trans h4
    have hx : ‖((q g : D') : H')‖ ^ 2 ≤ (C1 * NT E d g) ^ 2 / |ka| := by
      rw [le_div_iff₀ hk, mul_comm]; exact h2
    have hy : 0 ≤ C1 * NT E d g := mul_nonneg (le_max_right _ _) (NT_nonneg E d g)
    calc ‖((q g : D') : H')‖ = Real.sqrt (‖((q g : D') : H')‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C1 * NT E d g) ^ 2 / |ka|) := Real.sqrt_le_sqrt hx
      _ = C' * NT E d g := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hy, hC']; ring
  let T : List (Fin n × Fin n) → Module.End ℂ (Fin n → D) := fun w => (w.map fun p => tensV E p.1 p.2).prod
  have hTS : ∀ w f, f ∈ S → T w f ∈ S := by
    intro w
    induction w with
    | nil => intro f hf; exact hf
    | cons p w ih => intro f hf; exact hS _ _ _ (ih f hf)
  have hTq : ∀ w f, f ∈ S → wAct E' w (q f) = q (T w f) := by
    intro w
    induction w with
    | nil => intro f hf; rfl
    | cons p w ih =>
      intro f hf
      show E' p.1 p.2 (wAct E' w (q f)) = q (tensV E p.1 p.2 (T w f))
      rw [ih f hf, hT2 _ _ _ (hTS w f hf)]
  have hTN : ∀ w j f, NT E j (T w f) ≤ 2 ^ w.length * NT E (j + w.length) f := by
    intro w
    induction w with
    | nil => intro j f; simp [T]
    | cons p w ih =>
      intro j f
      show NT E j (tensV E p.1 p.2 (T w f)) ≤ _
      refine (NT_tensV_le E j _ _ _).trans ?_
      have e1 := ih (j + 1) f
      have e2 := ih j f
      have e3 : NT E (j + w.length) f ≤ NT E (j + 1 + w.length) f := NT_mono E (by omega) f
      rw [List.length_cons, pow_succ, show j + (w.length + 1) = j + 1 + w.length by omega]
      nlinarith [NT_nonneg E (j + 1 + w.length) f, pow_pos (two_pos (α := ℝ)) w.length]
  refine ⟨∑ l ∈ range (j + 1), ((n : ℝ) ^ 2) ^ l * (C' * 2 ^ l), fun f hf => ?_⟩
  unfold NE
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  have hl' : l ≤ j := by have := mem_range.mp hl; omega
  calc ∑ w : Fin l → Fin n × Fin n, ‖((wAct E' (List.ofFn w) (q f) : D') : H')‖
      ≤ ∑ _w : Fin l → Fin n × Fin n, C' * (2 ^ l * NT E (d + j) f) := by
        refine sum_le_sum fun w _ => ?_
        rw [hTq _ f hf]
        refine (hq0 _ (hTS _ f hf)).trans (mul_le_mul_of_nonneg_left ?_ hC'0)
        refine (hTN _ d f).trans ?_
        rw [List.length_ofFn]
        exact mul_le_mul_of_nonneg_left (NT_mono E (by omega) f) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        simp only [Fintype.card_fin]; push_cast; ring
end ReciprocityTheory.ChartRestriction.DS.DecInf
