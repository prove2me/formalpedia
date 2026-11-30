-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.propW_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:18.939727+00:00
-- url     : https://prove2.me/submissions/ce082558-62ce-4b5f-9497-785f7d05b441

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Theorems.hex_50.hex_fa.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_pi_single
import Theorems.hex_8b.hex_9d.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_pi_all
import Theorems.hex_b6.hex_be.Thm_Formalism_MainNotions_N_LocalShareBounds_wt_le_count
import Theorems.hex_fe.hex_b4.Thm_Formalism_MainNotions_N_LocalShareBounds_bad_cases
import Theorems.hex_16.hex_a4.Thm_Formalism_MainNotions_N_LocalShareBounds_le_five
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_5f.hex_7a.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_wtOf_le_one
import Theorems.hex_d3.hex_55.Thm_Formalism_MainNotions_N_LocalShareBounds_wtOf_off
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}
set_option maxHeartbeats 4000000
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (hC : Counts D) : PropW D := by
  classical
  intro eV CL hCL hL hA hr k hg S hS
  obtain ⟨Cii, Ciii, Civ, Cv⟩ := hC hA hr k hg
  obtain ⟨S0, hmem, hsum⟩ := D.ntypes.eSer_sum k
  have hw0 : ∀ v f, 0 ≤ wtOf D k (eV k v) f := fun v f => (hL k v).1 f
  have hw1 : ∀ v, ∑ f ∈ S0, wtOf D k (eV k v) f ≤ 1 := fun v => sum_wtOf_le_one k (eV k v) S0 hsum
  have hF0 : ∀ t : Tup D k, 0 ≤ ∏ v, wtOf D k (eV k v) (t v) :=
    fun t => Finset.prod_nonneg fun v _ => hw0 v (t v)
  have hite : ∀ (p : Prop) [Decidable p] (t : Tup D k), 0 ≤ (if p then ∏ v, wtOf D k (eV k v) (t v) else 0) := by
    intro p _ t; split_ifs
    · exact hF0 t
    · exact le_rfl
  have hg0 : (0 : ℝ) < D.host.g k := by exact_mod_cast (D.host.g_prime k).pos

  have P1 : ∀ v, ∑ f ∈ S0.filter (fun f => ¬ Squarefree f), wtOf D k (eV k v) f ≤ 3 / (D.host.g k : ℝ) :=
    fun v => (hL k v).2.2 _ fun f hf => (Finset.mem_filter.1 hf).2
  have P2 : ∀ v, ∑ f ∈ S0.filter (Eii D k), wtOf D k (eV k v) f ≤
      (1 + CL * D.R.r / D.host.g k) * (23 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ))) :=
    fun v => wt_le_count hCL hL k v _ (fun f hf => by
        obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hf).2; exact ⟨h1, h2⟩) _
      (Cii _ fun f hf => (Finset.mem_filter.1 hf).2)
  have P3 : ∀ v (c : (ZMod (D.host.g k))ˣ), ∑ f ∈ S0.filter (Eiii D k c), wtOf D k (eV k v) f ≤
      (1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) +
        (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) :=
    fun v c => wt_le_count hCL hL k v _ (fun f hf => by
        obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hf).2; exact ⟨h1, h2⟩) _
      (Ciii c _ fun f hf => (Finset.mem_filter.1 hf).2)
  have P4 : ∀ v, ∀ a ∈ Finset.Icc 1 (D.R.r / 2), ∑ f ∈ S0.filter (Eiv D k a), wtOf D k (eV k v) f ≤
      (1 + CL * D.R.r / D.host.g k) * (7 / 8) := by
    intro v a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.1 ha
    exact wt_le_count hCL hL k v _ (fun f hf => by
        obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hf).2; exact ⟨h1, h2⟩) _
      (Civ a ha1 (by omega) _ fun f hf => (Finset.mem_filter.1 hf).2)
  have P5 : ∀ v, ∑ f ∈ S0.filter (Ev D k), wtOf D k (eV k v) f ≤
      (1 + CL * D.R.r / D.host.g k) * (1 - 1 / (5 * Real.log D.R.r)) :=
    fun v => wt_le_count hCL hL k v _ (fun f hf => by
        obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hf).2; exact ⟨h1, h2⟩) _
      (Cv _ fun f hf => (Finset.mem_filter.1 hf).2)

  have cover : ∀ t : Tup D k, (∀ v, t v ∈ S0) → ¬ goodAt D k t →
      ∏ v, wtOf D k (eV k v) (t v) ≤
        ∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) +
        ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) +
        ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) +
          (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) +
        ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) +
        (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) := by
    intro t ht hbad
    have hlab : ∀ v, IsLab D k (t v) := fun v => (hmem (t v)).1 (ht v)
    have pick : ∀ (p : Prop) [Decidable p], p →
        ∏ v, wtOf D k (eV k v) (t v) ≤ (if p then ∏ v, wtOf D k (eV k v) (t v) else 0) :=
      fun p _ hp => by rw [if_pos hp]
    apply le_five (Finset.sum_nonneg fun v _ => hite _ t) (Finset.sum_nonneg fun v _ => hite _ t)
      (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ => add_nonneg (hite _ t) (hite _ t))
      (Finset.sum_nonneg fun a _ => hite _ t) (hite _ t)
    rcases bad_cases k t hlab hbad with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, j, hv | hv⟩ | ⟨a, ha, hv⟩ | hv
    · left
      refine le_trans (pick (¬ Squarefree (t v)) hv) ?_
      exact Finset.single_le_sum (f := fun v => if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)
        (fun v _ => hite _ t) (Finset.mem_univ v)
    · right; left
      refine le_trans (pick (Eii D k (t v)) hv) ?_
      exact Finset.single_le_sum (f := fun v => if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)
        (fun v _ => hite _ t) (Finset.mem_univ v)
    · right; right; left
      refine le_trans (pick (Eiii D k (D.nd.chiT k v j) (t v)) hv) ?_
      refine le_trans (le_add_of_nonneg_right (hite (Eiii D k (D.nd.chiT k v j)⁻¹ (t v)) t)) ?_
      refine le_trans (Finset.single_le_sum (f := fun j => (if Eiii D k (D.nd.chiT k v j) (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0)) (fun j _ => add_nonneg (hite _ t) (hite _ t))
          (Finset.mem_univ j)) ?_
      exact Finset.single_le_sum (f := fun v => ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0)))
        (fun v _ => Finset.sum_nonneg fun j _ => add_nonneg (hite _ t) (hite _ t)) (Finset.mem_univ v)
    · right; right; left
      refine le_trans (pick (Eiii D k (D.nd.chiT k v j)⁻¹ (t v)) hv) ?_
      refine le_trans (le_add_of_nonneg_left (hite (Eiii D k (D.nd.chiT k v j) (t v)) t)) ?_
      refine le_trans (Finset.single_le_sum (f := fun j => (if Eiii D k (D.nd.chiT k v j) (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0)) (fun j _ => add_nonneg (hite _ t) (hite _ t))
          (Finset.mem_univ j)) ?_
      exact Finset.single_le_sum (f := fun v => ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then
          ∏ v, wtOf D k (eV k v) (t v) else 0)))
        (fun v _ => Finset.sum_nonneg fun j _ => add_nonneg (hite _ t) (hite _ t)) (Finset.mem_univ v)
    · right; right; right; left
      refine le_trans (pick (∀ v, Eiv D k a (t v)) hv) ?_
      exact Finset.single_le_sum (f := fun a => if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)
        (fun a _ => hite _ t) ha
    · right; right; right; right
      exact pick (∀ v, Ev D k (t v)) hv
  have h1 : locShare D eV k S = ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ S0), ∏ v, wtOf D k (eV k v) (t v) := by
    unfold locShare
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · push Not at ht
      obtain ⟨v, hv⟩ := ht
      exact Finset.prod_eq_zero (Finset.mem_univ v) (wtOf_off k _ _ fun h => hv ((hmem (t v)).2 h))
  have h2 : S.filter (fun t => ∀ v, t v ∈ S0) ⊆ Fintype.piFinset (fun _ : D.nd.PlG k => S0) := by
    intro t ht; rw [Fintype.mem_piFinset]; exact (Finset.mem_filter.1 ht).2
  have hR0 : ∀ t : Tup D k, 0 ≤ ∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) + ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) := by
    intro t
    have := Finset.sum_nonneg (s := Finset.univ) fun v (_ : v ∈ Finset.univ) => hite (¬ Squarefree (t v)) t
    have := Finset.sum_nonneg (s := Finset.univ) fun v (_ : v ∈ Finset.univ) => hite (Eii D k (t v)) t
    have := Finset.sum_nonneg (s := Finset.univ) fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        add_nonneg (hite (Eiii D k (D.nd.chiT k v j) (t v)) t) (hite (Eiii D k (D.nd.chiT k v j)⁻¹ (t v)) t)
    have := Finset.sum_nonneg (s := Finset.Icc 1 (D.R.r / 2)) fun a (_ : a ∈ Finset.Icc 1 (D.R.r / 2)) =>
      hite (∀ v, Eiv D k a (t v)) t
    have := hite (∀ v, Ev D k (t v)) t
    linarith
  have b1 : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) ≤ (D.R.f : ℝ) * (3 / (D.host.g k : ℝ)) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ v : D.nd.PlG k, ∑ f ∈ S0.filter (fun f => ¬ Squarefree f), wtOf D k (eV k v) f :=
          Finset.sum_le_sum fun v _ => sum_pi_single S0 (fun v f => wtOf D k (eV k v) f) hw0 hw1 v (fun f => ¬ Squarefree f)
      _ ≤ ∑ v : D.nd.PlG k, 3 / (D.host.g k : ℝ) := Finset.sum_le_sum fun v _ => P1 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, D.nd.card_PlG k, nsmul_eq_mul]
  have b2 : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) ≤ (D.R.f : ℝ) * ((1 + CL * D.R.r / D.host.g k) * (23 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ)))) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ v : D.nd.PlG k, ∑ f ∈ S0.filter (Eii D k), wtOf D k (eV k v) f :=
          Finset.sum_le_sum fun v _ => sum_pi_single S0 (fun v f => wtOf D k (eV k v) f) hw0 hw1 v (Eii D k)
      _ ≤ ∑ v : D.nd.PlG k, (1 + CL * D.R.r / D.host.g k) * (23 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ))) := Finset.sum_le_sum fun v _ => P2 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, D.nd.card_PlG k, nsmul_eq_mul]
  have b3 : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) ≤ (D.R.f : ℝ) * ((D.R.m : ℝ) * ((1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) + (1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)))) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ v : D.nd.PlG k, ∑ j : Fin D.R.m, ((1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) + (1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_add_distrib]
          exact add_le_add
            ((sum_pi_single S0 (fun v f => wtOf D k (eV k v) f) hw0 hw1 v (Eiii D k (D.nd.chiT k v j))).trans (P3 v _))
            ((sum_pi_single S0 (fun v f => wtOf D k (eV k v) f) hw0 hw1 v (Eiii D k (D.nd.chiT k v j)⁻¹)).trans (P3 v _))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, D.nd.card_PlG k, nsmul_eq_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu0 : 0 ≤ (1 + CL * D.R.r / D.host.g k) := by positivity
  have b4 : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) ≤ (((D.R.r / 2 : ℕ) : ℝ)) * ((1 + CL * D.R.r / D.host.g k) * (7 / 8)) ^ D.R.f := by
    rw [Finset.sum_comm]
    calc _ = ∑ a ∈ Finset.Icc 1 (D.R.r / 2), ∏ v : D.nd.PlG k, ∑ f ∈ S0.filter (Eiv D k a), wtOf D k (eV k v) f :=
          Finset.sum_congr rfl fun a _ => sum_pi_all S0 (fun v f => wtOf D k (eV k v) f) (Eiv D k a)
      _ ≤ ∑ a ∈ Finset.Icc 1 (D.R.r / 2), ∏ v : D.nd.PlG k, ((1 + CL * D.R.r / D.host.g k) * (7 / 8)) :=
          Finset.sum_le_sum fun a ha => Finset.prod_le_prod
            (fun v _ => Finset.sum_nonneg fun f _ => hw0 v f) fun v _ => P4 v a ha
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, Finset.prod_const, Finset.card_univ, D.nd.card_PlG k, nsmul_eq_mul]
          norm_num
  have b5 : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) ≤ ((1 + CL * D.R.r / D.host.g k) * (1 - 1 / (5 * Real.log D.R.r))) ^ D.R.f := by
    calc _ = ∏ v : D.nd.PlG k, ∑ f ∈ S0.filter (Ev D k), wtOf D k (eV k v) f := sum_pi_all S0 (fun v f => wtOf D k (eV k v) f) (Ev D k)
      _ ≤ ∏ v : D.nd.PlG k, ((1 + CL * D.R.r / D.host.g k) * (1 - 1 / (5 * Real.log D.R.r))) :=
          Finset.prod_le_prod (fun v _ => Finset.sum_nonneg fun f _ => hw0 v f) fun v _ => P5 v
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, D.nd.card_PlG k]
  have hsplit : ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), (∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) + ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) =
      ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) + ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) := by
    simp only [Finset.sum_add_distrib]
  have hcard : (((D.R.r / 2 : ℕ) : ℝ)) ≤ (D.R.r : ℝ) / 2 := Nat.cast_div_le
  have hp4 : 0 ≤ ((1 + CL * D.R.r / D.host.g k) * (7 / 8)) ^ D.R.f := by positivity
  have b4' : (((D.R.r / 2 : ℕ) : ℝ)) * ((1 + CL * D.R.r / D.host.g k) * (7 / 8)) ^ D.R.f ≤ (D.R.r : ℝ) / 2 * (7 / 8 * (1 + CL * D.R.r / D.host.g k)) ^ D.R.f := by
    rw [mul_comm (1 + CL * D.R.r / D.host.g k) (7 / 8)]
    exact mul_le_mul_of_nonneg_right hcard (by rw [mul_comm]; exact hp4)
  have hWk : Wk D CL k = (D.R.f : ℝ) * (3 / (D.host.g k : ℝ)) + (D.R.f : ℝ) * ((1 + CL * D.R.r / D.host.g k) * (23 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ)))) +
      (D.R.f : ℝ) * ((D.R.m : ℝ) * ((1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) + (1 + CL * D.R.r / D.host.g k) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)))) + (D.R.r : ℝ) / 2 * (7 / 8 * (1 + CL * D.R.r / D.host.g k)) ^ D.R.f +
      ((1 + CL * D.R.r / D.host.g k) * (1 - 1 / (5 * Real.log D.R.r))) ^ D.R.f := by
    unfold Wk; ring
  calc locShare D eV k S = ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ S0), ∏ v, wtOf D k (eV k v) (t v) := h1
    _ ≤ ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ S0), (∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) + ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) :=
        Finset.sum_le_sum fun t ht => cover t (Finset.mem_filter.1 ht).2 (hS t (Finset.mem_filter.1 ht).1)
    _ ≤ ∑ t ∈ Fintype.piFinset (fun _ : D.nd.PlG k => S0), (∑ v, (if ¬ Squarefree (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, (if Eii D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + ∑ v, ∑ j, ((if Eiii D k (D.nd.chiT k v j) (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if Eiii D k (D.nd.chiT k v j)⁻¹ (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) + ∑ a ∈ Finset.Icc 1 (D.R.r / 2), (if ∀ v, Eiv D k a (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0) + (if ∀ v, Ev D k (t v) then ∏ v, wtOf D k (eV k v) (t v) else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg h2 fun t _ _ => hR0 t
    _ ≤ Wk D CL k := by rw [hsplit, hWk]; linarith
end Formalism.MainNotions.N.LocalShareBounds
