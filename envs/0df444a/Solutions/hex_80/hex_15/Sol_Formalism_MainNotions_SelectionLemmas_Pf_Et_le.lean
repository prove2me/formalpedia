-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Et_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:23.566588+00:00
-- url     : https://prove2.me/submissions/490cc25b-79a2-444e-aecd-476ce7162b22

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Theorems.hex_a0.hex_6b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sg_mul_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_68.hex_8e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_evL_nodup
import Theorems.hex_cf.hex_f1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_evL
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_8a.hex_df.Thm_Formalism_MainNotions_SelectionLemmas_Pf_r_le_length
import Theorems.hex_76.hex_12.Thm_Formalism_MainNotions_SelectionLemmas_Pf_row_eq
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
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section locP_coef_Lsh
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
private theorem late_index_map_mem_letters (hX : X.Hyp p K) (j x : ℤ) (hx : x ∈ X.toLate j) (i : Fin r) :
    X.row j x i ∈ X.F.letters j := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hmem := (mem_late X j x).1 hx
  have hlen := r_le_length hX.valid j x hmem.1 hmem.2
  have hi := i.isLt
  rw [row_eq]
  have h2 : (evL X.F j x).length - r + (i : ℕ) < (evL X.F j x).length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  exact ((mem_evL X.F j x _).1 (List.getElem_mem h2)).1
private theorem late_index_map_injective (hX : X.Hyp p K) (j x : ℤ) (hx : x ∈ X.toLate j) :
    Function.Injective (X.row j x) := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hmem := (mem_late X j x).1 hx
  have hlen := r_le_length hX.valid j x hmem.1 hmem.2
  intro i i' h
  have hi := i.isLt
  have hi' := i'.isLt
  rw [row_eq, row_eq] at h
  have h2 : (evL X.F j x).length - r + (i : ℕ) < (evL X.F j x).length := by omega
  have h2' : (evL X.F j x).length - r + (i' : ℕ) < (evL X.F j x).length := by omega
  rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h2'] at h
  have h3 := (evL_nodup X.F j x).getElem_inj_iff.1 h
  ext
  omega
end locP_coef_Lsh
end Formalism.MainNotions.SelectionLemmas.Pf
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
open Classical
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hOcc : LeadingLetterInAtMostTwoSegments) (hX : X.Hyp p K) (t : Fin n') :
    (X.Et p K t : ℝ) ≤ 4 * (X.Ns : ℝ) * X.a / (Dat.k (r := r) K ^ 2 * X.Y) := by
  have B := basics hX
  have hY0 : 0 ≤ X.Y := by linarith [B.Y1]
  have hlhs : 0 ≤ (32:ℝ) * p * X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns * X.Q ^ 2 * ((X.E₀ : ℝ) + X.mStar + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Nat.cast_nonneg _)) hY0) (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) (by positivity)
  have ha0 : 0 ≤ X.a := le_trans hlhs hX.P3
  have hk5 := B.k5
  have hden : 0 < Dat.k (r := r) K ^ 2 * X.Y := by
    have : (0:ℝ) < Dat.k (r := r) K := by linarith
    have : (0:ℝ) < X.Y := by linarith [B.Y1]
    positivity
  set c : ℝ := 2 * X.a / (Dat.k (r := r) K ^ 2 * X.Y) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hden.le
  have hcnt : ∀ j : ℤ, ∀ x ∈ X.toLate j,
      (Finset.univ.filter fun i : Fin r => posOf n' (X.row j x i) = t).card ≤
        ((X.F.letters j).filter fun y => posOf n' y = t).card := by
    intro j x hx
    apply Finset.card_le_card_of_injOn (fun i => X.row j x i)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨late_index_map_mem_letters hX j x hx i, hi⟩
    · intro i _ i' _ h
      exact late_index_map_injective hX j x hx h
  have hterm : ∀ j : ℤ, ∀ x ∈ X.toLate j,
      (((X.sg p K j x * ∑ i : Fin r, if posOf n' (X.row j x i) = t then p ^ X.F.dist j (X.row j x i) else 0 : ℕ)) : ℝ)
        ≤ c * (((X.F.letters j).filter fun y => posOf n' y = t).card : ℝ) := by
    intro j x hx
    push_cast
    rw [Finset.mul_sum]
    calc ∑ i : Fin r, (X.sg p K j x : ℝ) *
          (if posOf n' (X.row j x i) = t then (p : ℝ) ^ X.F.dist j (X.row j x i) else 0)
        ≤ ∑ i : Fin r, (if posOf n' (X.row j x i) = t then c else 0) := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact sg_mul_le hX j x hx i
          · simp
      _ = c * ((Finset.univ.filter fun i : Fin r => posOf n' (X.row j x i) = t).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
          gcongr
          exact_mod_cast hcnt j x hx
  have hOcc' := hOcc p n' r K X hX t
  have hOccR : (∑ j ∈ Finset.range X.F.J,
      (((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card : ℝ)) ≤ 2 := by
    exact_mod_cast hOcc'
  unfold Dat.Et
  rw [Nat.cast_sum]
  calc _ ≤ ∑ j ∈ Finset.range X.F.J,
        (X.Ns : ℝ) * (c * (((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Nat.cast_sum]
        calc _ ≤ ∑ x ∈ X.toLate (j : ℤ),
              c * (((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card : ℝ) :=
              Finset.sum_le_sum fun x hx => hterm _ x hx
          _ = ((X.toLate (j : ℤ)).card : ℝ) *
              (c * (((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              have hl : (X.toLate (j : ℤ)).card ≤ X.Ns := (Finset.card_filter_le _ _).trans (hX.card _)
              gcongr
    _ = (X.Ns : ℝ) * (c * ∑ j ∈ Finset.range X.F.J,
          (((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card : ℝ)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (X.Ns : ℝ) * (c * 2) := by gcongr
    _ = 4 * (X.Ns : ℝ) * X.a / (Dat.k (r := r) K ^ 2 * X.Y) := by
        rw [hc]
        ring
end Formalism.MainNotions.SelectionLemmas.Pf
