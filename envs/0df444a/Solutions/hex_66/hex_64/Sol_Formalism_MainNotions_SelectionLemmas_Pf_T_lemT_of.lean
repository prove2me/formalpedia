-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.lemT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:36.062147+00:00
-- url     : https://prove2.me/submissions/20ee142a-f46d-4bfd-aee4-502019f20cd4

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_bb.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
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



set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution (ha : PathWeightEqRank) (hb : PathCountFinite) (hc : AtypicalPathSmallWeight) (hd : TypicalPathOrdersSmall) : LemT := by
  classical
  intro N n0 r K _ _ LL B od bb a La p H
  obtain ⟨hfin, hcard⟩ := ha N n0 r K LL B od bb a La p H
  obtain ⟨hPfin, hPcard⟩ := hb N n0 r K LL B od bb a La p H
  have hc' := hc N n0 r K LL B od bb a La p H
  have hd' := hd N n0 r K LL B od bb a La p H
  set SA := SAll (r := r) (K := K) LL n0 B with hSA
  set SG := SGood (r := r) (K := K) LL n0 B od bb La p with hSG
  have hGA : SG ⊆ SA := fun q hq => ⟨hq.1, hq.2.2⟩
  have hGfin : SG.Finite := hfin.subset hGA
  refine ⟨hGfin, ?_⟩
  let SB : Set (QT N r K) := {q | q ∈ SA ∧ ¬ Typ LL B od bb La p q.1}
  have hBfin : SB.Finite := hfin.subset fun q hq => hq.1
  have hcov : SA ⊆ SG ∪ SB := by
    intro q hq
    by_cases ht : Typ LL B od bb La p q.1
    · exact Or.inl ⟨hq.1, hd' q.1 hq.1 ht, hq.2⟩
    · exact Or.inr ⟨hq, ht⟩
  have h1 : SA.ncard ≤ SG.ncard + SB.ncard :=
    le_trans (Set.ncard_le_ncard hcov (hGfin.union hBfin)) (Set.ncard_union_le _ _)
  set cR : ℝ := Real.exp (9 * (N : ℝ) ^ 2 * ell0 N a -
          min (La * ((K : ℝ) - 2 * N) / (16 * ((r + K : ℕ) : ℝ))) (((K : ℝ) - 2 * N) / 12)) * (rkA r K n0 B : ℝ) with hcR
  have hcR0 : 0 ≤ cR := by positivity

  have h2 : (SB.ncard : ℝ) ≤ ((SP (r := r) (K := K) LL n0 B).ncard : ℝ) * cR := by
    rw [Set.ncard_eq_toFinset_card _ hBfin, Set.ncard_eq_toFinset_card _ hPfin]
    have hmaps : ∀ q ∈ hBfin.toFinset, q.1 ∈ hPfin.toFinset := by
      intro q hq
      rw [Set.Finite.mem_toFinset] at hq ⊢
      exact hq.1.1
    have hfib : ∀ μ ∈ hPfin.toFinset, ((hBfin.toFinset.filter fun q => q.1 = μ).card : ℝ) ≤ cR := by
      intro μ hμ
      rw [Set.Finite.mem_toFinset] at hμ
      by_cases ht : Typ LL B od bb La p μ
      · have : hBfin.toFinset.filter (fun q => q.1 = μ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hqμ
          rw [Set.Finite.mem_toFinset] at hq
          exact hq.2 (hqμ ▸ ht)
        rw [this]; simpa using hcR0
      · refine le_trans ?_ (hc' μ hμ ht)
        have hIfin : ({I | IsSt (tanPart μ) I} : Set (ℤ → Finset (Fin K))).Finite := by
          refine (hfin.image Prod.snd).subset ?_
          intro I hI
          exact ⟨(μ, I), ⟨hμ, hI⟩, rfl⟩
        rw [Set.ncard_eq_toFinset_card _ hIfin]
        have : (hBfin.toFinset.filter fun q => q.1 = μ).card ≤ hIfin.toFinset.card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro q hq
            simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.Finite.mem_toFinset] at hq
            simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
            have := hq.1.1.2
            rwa [hq.2] at this
          · intro q hq q' hq' hqq
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq hq'
            exact Prod.ext (hq.2.trans hq'.2.symm) hqq
        exact_mod_cast this
    have hsum : (hBfin.toFinset.card : ℝ) =
        ∑ μ ∈ hPfin.toFinset, ((hBfin.toFinset.filter fun q => q.1 = μ).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := hBfin.toFinset) (t := hPfin.toFinset)
        (fun q hq => hmaps q hq)
      rw [this]; push_cast; rfl
    rw [hsum]
    calc ∑ μ ∈ hPfin.toFinset, ((hBfin.toFinset.filter fun q => q.1 = μ).card : ℝ)
        ≤ ∑ _μ ∈ hPfin.toFinset, cR := Finset.sum_le_sum hfib
      _ = (hPfin.toFinset.card : ℝ) * cR := by rw [Finset.sum_const, nsmul_eq_mul]

  have hk0 : (0 : ℝ) < ((r + K : ℕ) : ℝ) := by
    have : 0 < r + K := by have := H.r1; omega
    exact_mod_cast this
  have hmin : min La ((r + K : ℕ) : ℝ) / 32 ≤
      min (La * ((K : ℝ) - 2 * N) / (16 * ((r + K : ℕ) : ℝ))) (((K : ℝ) - 2 * N) / 12) := by
    have hH4 := H.H4
    refine le_min ?_ ?_
    · have h3 : La / 32 ≤ La * ((K : ℝ) - 2 * N) / (16 * ((r + K : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have := mul_le_mul_of_nonneg_left hH4 H.La_pos.le
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) h3
    · have h3 : ((r + K : ℕ) : ℝ) / 32 ≤ ((K : ℝ) - 2 * N) / 12 := by linarith
      exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) h3
  have hrk0 : (0 : ℝ) ≤ (rkA r K n0 B : ℝ) := Nat.cast_nonneg _
  have h3 : (SB.ncard : ℝ) ≤
      Real.exp (11 * (N : ℝ) ^ 2 * ell0 N a - min La ((r + K : ℕ) : ℝ) / 32) * (rkA r K n0 B : ℝ) := by
    refine le_trans h2 (le_trans (mul_le_mul_of_nonneg_right hPcard hcR0) ?_)
    rw [hcR, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hrk0
    linarith
  have h1' : (rkA r K n0 B : ℝ) ≤ (SG.ncard : ℝ) + (SB.ncard : ℝ) := by
    rw [← hcard]; exact_mod_cast h1
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf.T
