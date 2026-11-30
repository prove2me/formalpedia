-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.SegHyp.Pcap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:27:29.900058+00:00
-- url     : https://prove2.me/submissions/24a06a5b-fd86-4ab5-92a9-7bee66b5ce8e

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_4e.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseA_mul
import Theorems.hex_53.hex_de.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_le
import Theorems.hex_6e.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_base_exponent_le_a
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_ec.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_degree_le_two_b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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


section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
private theorem mul_sum_pow_lt_le_pow_of_segHyp (H : SegHyp p S b' de be aS Q) :
    ∀ n : ℕ, ∀ hn : n < s, (p : ℝ) * (∑ j : Fin s, if (j : ℕ) < n then (p : ℝ) ^ (S.d j) else 0) ≤
      (p : ℝ) ^ (S.d ⟨n, hn⟩) := by
  have hp : (5 : ℝ) ≤ p := H.p0
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, mul_zero]
    positivity
  | succ n ih =>
    intro hn
    have hn' : n < s := Nat.lt_of_succ_lt hn
    have hterm : ∀ j : Fin s, (if (j : ℕ) < n + 1 then (p : ℝ) ^ (S.d j) else 0) =
        (if (j : ℕ) < n then (p : ℝ) ^ (S.d j) else 0) +
          (if j = ⟨n, hn'⟩ then (p : ℝ) ^ (S.d j) else 0) := by
      intro j
      by_cases h1 : (j : ℕ) < n
      · have h2 : j ≠ ⟨n, hn'⟩ := by
          intro h
          rw [h] at h1
          exact lt_irrefl _ h1
        have h1' : (j : ℕ) < n + 1 := by omega
        simp [h1, h2, h1']
      · by_cases h3 : j = ⟨n, hn'⟩
        · subst h3
          simp
        · have h4 : ¬ (j : ℕ) < n + 1 := by
            intro h
            exact h3 (Fin.ext (by show (j : ℕ) = n; omega))
          simp [h1, h3, h4]
    have hsplit : (∑ j : Fin s, if (j : ℕ) < n + 1 then (p : ℝ) ^ (S.d j) else 0) =
        (∑ j : Fin s, if (j : ℕ) < n then (p : ℝ) ^ (S.d j) else 0) + (p : ℝ) ^ (S.d ⟨n, hn'⟩) := by
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit]
    have hgap : S.d ⟨n, hn'⟩ + 2 ≤ S.d ⟨n + 1, hn⟩ := by
      have hlt : S.d ⟨n, hn'⟩ < S.d ⟨n + 1, hn⟩ :=
        H.dmono (show (⟨n, hn'⟩ : Fin s) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      obtain ⟨u, hu⟩ := H.dodd ⟨n, hn'⟩
      obtain ⟨v, hv⟩ := H.dodd ⟨n + 1, hn⟩
      omega
    have ihn := ih hn'
    have hpe : (0 : ℝ) ≤ (p : ℝ) ^ (S.d ⟨n, hn'⟩) := by positivity
    have h12 : (1 : ℝ) + p ≤ (p : ℝ) ^ 2 := by nlinarith
    calc (p : ℝ) * ((∑ j : Fin s, if (j : ℕ) < n then (p : ℝ) ^ (S.d j) else 0) +
          (p : ℝ) ^ (S.d ⟨n, hn'⟩))
        ≤ (p : ℝ) ^ (S.d ⟨n, hn'⟩) * (1 + p) := by nlinarith
      _ ≤ (p : ℝ) ^ (S.d ⟨n, hn'⟩) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h12 hpe
      _ = (p : ℝ) ^ (S.d ⟨n, hn'⟩ + 2) := (pow_add _ _ _).symm
      _ ≤ (p : ℝ) ^ (S.d ⟨n + 1, hn⟩) := pow_le_pow_right₀ (by linarith) hgap
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace SegHyp
theorem _root_.solution (H : SegHyp p S b' de be aS Q) (b : SegBlock s r) (i : Fin s) :
    (p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ) ≤ (S.a : ℝ) / (p : ℝ) ^ (S.d i) + 2 * (b' / p) := by
  have hp5 : (5 : ℝ) ≤ p := H.p0
  have hp0 : (0 : ℝ) < p := by linarith
  have hdi : S.d i < S.G := (H.dlt i).2
  have hX : (0 : ℝ) < (p : ℝ) ^ (S.G - S.d i) := pow_pos hp0 _
  have hdi0 : (0 : ℝ) < (p : ℝ) ^ (S.d i) := pow_pos hp0 _
  have hXn : (p : ℝ) ^ (S.G - S.d i) ≠ 0 := hX.ne'
  have hqn : (p : ℝ) ^ (S.d i) ≠ 0 := hdi0.ne'
  have hpn : (p : ℝ) ≠ 0 := hp0.ne'
  have hGi : (p : ℝ) ^ S.G = (p : ℝ) ^ (S.G - S.d i) * (p : ℝ) ^ (S.d i) := by
    rw [← pow_add, Nat.sub_add_cancel hdi.le]
  have hA : (p : ℝ) ^ (S.G - S.d i) * (S.A0 p : ℝ) ≤ (S.a : ℝ) / (p : ℝ) ^ (S.d i) := by
    have h1 := base_exponent_le_a p (by have := H.p5; omega) S H.errorNonneg
    calc (p : ℝ) ^ (S.G - S.d i) * (S.A0 p : ℝ)
        ≤ (p : ℝ) ^ (S.G - S.d i) * ((S.a : ℝ) / (p : ℝ) ^ S.G) :=
          mul_le_mul_of_nonneg_left h1 hX.le
      _ = (S.a : ℝ) / (p : ℝ) ^ (S.d i) := by
          rw [hGi]
          field_simp
  have hj : ∀ j : Fin s, (p : ℝ) ^ (S.G - S.d i) *
      (if (j : ℕ) < (i : ℕ) then (coarseA p S b j : ℝ) else 0) ≤
      (2 * b' / (p : ℝ) ^ (S.d i)) * (if (j : ℕ) < (i : ℕ) then (p : ℝ) ^ (S.d j) else 0) := by
    intro j
    split_ifs with hji
    · have hdj : S.d j < S.d i := H.dmono (show j < i from hji)
      have hdjG : S.d j ≤ S.G := (H.dlt j).2.le
      have hc := coarseA_mul p S b j
      have hb := H.top_degree_le_two_b j
      have hGj : (p : ℝ) ^ S.G = (p : ℝ) ^ (S.G - S.d j) * (p : ℝ) ^ (S.d j) := by
        rw [← pow_add, Nat.sub_add_cancel hdjG]
      have hpj : (0 : ℝ) ≤ (p : ℝ) ^ (S.d j) := by positivity
      have key : (p : ℝ) ^ (S.G - S.d i) * (coarseA p S b j : ℝ) * (p : ℝ) ^ (S.d i) ≤
          2 * b' * (p : ℝ) ^ (S.d j) := by
        have e1 : (p : ℝ) ^ (S.G - S.d i) * (coarseA p S b j : ℝ) * (p : ℝ) ^ (S.d i) =
            ((coarseA p S b j : ℝ) * (p : ℝ) ^ (S.G - S.d j)) * (p : ℝ) ^ (S.d j) := by
          calc (p : ℝ) ^ (S.G - S.d i) * (coarseA p S b j : ℝ) * (p : ℝ) ^ (S.d i)
              = (coarseA p S b j : ℝ) * ((p : ℝ) ^ (S.G - S.d i) * (p : ℝ) ^ (S.d i)) := by ring
            _ = (coarseA p S b j : ℝ) * ((p : ℝ) ^ (S.G - S.d j) * (p : ℝ) ^ (S.d j)) := by
                rw [← hGi, hGj]
            _ = ((coarseA p S b j : ℝ) * (p : ℝ) ^ (S.G - S.d j)) * (p : ℝ) ^ (S.d j) := by ring
        rw [e1]
        exact mul_le_mul_of_nonneg_right (hc.trans hb) hpj
      rw [div_mul_eq_mul_div, le_div_iff₀ hdi0]
      exact key
    · simp
  have hsum : (p : ℝ) ^ (S.G - S.d i) *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (coarseA p S b j : ℝ) else 0) ≤
      (2 * b' / (p : ℝ) ^ (S.d i)) * (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (p : ℝ) ^ (S.d j) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hj j)
  have hK := mul_sum_pow_lt_le_pow_of_segHyp H (i : ℕ) i.2
  rw [Fin.eta] at hK
  have hb0 : 0 ≤ 2 * b' / (p : ℝ) ^ (S.d i) := by
    have := H.bpos
    positivity
  have hS : (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (p : ℝ) ^ (S.d j) else 0) ≤
      (p : ℝ) ^ (S.d i) / p := by
    rw [le_div_iff₀ hp0, mul_comm]
    exact hK
  have hT : (2 * b' / (p : ℝ) ^ (S.d i)) *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (p : ℝ) ^ (S.d j) else 0) ≤ 2 * (b' / p) := by
    calc (2 * b' / (p : ℝ) ^ (S.d i)) *
          (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (p : ℝ) ^ (S.d j) else 0)
        ≤ (2 * b' / (p : ℝ) ^ (S.d i)) * ((p : ℝ) ^ (S.d i) / p) := mul_le_mul_of_nonneg_left hS hb0
      _ = 2 * (b' / p) := by
          field_simp
  have hc := cap_le p S b (i : ℕ)
  calc (p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ)
      ≤ (p : ℝ) ^ (S.G - S.d i) * ((S.A0 p : ℝ) +
          ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (coarseA p S b j : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hc hX.le
    _ = (p : ℝ) ^ (S.G - S.d i) * (S.A0 p : ℝ) + (p : ℝ) ^ (S.G - S.d i) *
          (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then (coarseA p S b j : ℝ) else 0) := mul_add _ _ _
    _ ≤ (S.a : ℝ) / (p : ℝ) ^ (S.d i) + 2 * (b' / p) := add_le_add hA (hsum.trans hT)
end SegHyp
end Formalism.MainNotions.ColumnSystems.Pf
