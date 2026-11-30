-- Prove2me | solution 1 for GlobalTheory.BadShare.Basic.sum_edge_eq_phiJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:16:54.014048+00:00
-- url     : https://prove2.me/submissions/16b4b4b2-b837-4ba7-b154-2401e5a44861

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_BadShare_Basic_sum_ite_entN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
noncomputable section
open Polynomial Classical
namespace GlobalTheory.BadShare.Basic
section Central
variable {G : Type} [Group G] [Fintype G]
end Central
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
private theorem sum_range_eq_sum_split_of_last_eq_zero {R : Type} [AddCommMonoid R] (f F : ℕ → R) (s k N : ℕ) (hN : N = k + 2 * s + 1)
    (hF : ∀ i, F i = if i + 1 ≠ s ∧ ¬(0 < k ∧ i + 1 = s + k) then f i else 0) (hf : f (N - 1) = 0) :
    ∑ i ∈ Finset.range N, F i = ∑ i ∈ Finset.range (s - 1), f i + (if 1 ≤ s then f (s + k) else 0) +
      ∑ i ∈ Finset.range (s - 1), f (s + k + 1 + i) + ∑ a ∈ Finset.range (k - 1), f (s + a) := by
  have pos : ∀ i, i + 1 ≠ s → ¬(0 < k ∧ i + 1 = s + k) → F i = f i := fun i h1 h2 => by
    rw [hF, if_pos ⟨h1, h2⟩]
  have neg : ∀ i, ¬(i + 1 ≠ s ∧ ¬(0 < k ∧ i + 1 = s + k)) → F i = 0 := fun i h => by
    rw [hF, if_neg h]
  subst hN
  rcases s with _ | t <;> rcases k with _ | j
  · rw [show 0 + 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one, pos 0 (by omega) (by omega)]
    simpa using hf
  · rw [show j + 1 + 2 * 0 + 1 = j + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      neg j (by omega), pos (j + 1) (by omega) (by omega), show f (j + 1) = 0 by simpa using hf]
    simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, Nat.add_sub_cancel, zero_add, add_zero]
    rw [if_neg (by omega), zero_add]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    exact pos i (by omega) (by omega)
  · rw [show 0 + 2 * (t + 1) + 1 = t + 1 + 1 + t + 1 by omega, Finset.sum_range_succ, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ, neg t (by omega), pos (t + 1) (by omega) (by omega),
      pos (t + 1 + 1 + t) (by omega) (by omega), show f (t + 1 + 1 + t) = 0 by
        rw [show t + 1 + 1 + t = 0 + 2 * (t + 1) + 1 - 1 by omega]; exact hf]
    rw [Nat.add_sub_cancel, if_pos (by omega), Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
    have e1 : ∑ i ∈ Finset.range t, F i = ∑ i ∈ Finset.range t, f i :=
      Finset.sum_congr rfl (fun i hi => pos i (by simp at hi; omega) (by omega))
    have e2 : ∑ i ∈ Finset.range t, F (t + 1 + 1 + i) = ∑ i ∈ Finset.range t, f (t + 1 + 0 + 1 + i) :=
      Finset.sum_congr rfl (fun i hi => pos _ (by omega) (by omega))
    rw [e1, e2]
    abel_nf
  · rw [show j + 1 + 2 * (t + 1) + 1 = t + 1 + j + 1 + 1 + t + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_add,
      Finset.sum_range_succ, neg t (by omega), neg (t + 1 + j) (by omega),
      pos (t + 1 + j + 1) (by omega) (by omega), pos (t + 1 + j + 1 + 1 + t) (by omega) (by omega),
      show f (t + 1 + j + 1 + 1 + t) = 0 by
        rw [show t + 1 + j + 1 + 1 + t = j + 1 + 2 * (t + 1) + 1 - 1 by omega]; exact hf]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, if_pos (by omega)]
    have e1 : ∑ i ∈ Finset.range t, F i = ∑ i ∈ Finset.range t, f i :=
      Finset.sum_congr rfl (fun i hi => pos i (by simp at hi; omega) (by simp at hi; omega))
    have e2 : ∑ i ∈ Finset.range j, F (t + 1 + i) = ∑ i ∈ Finset.range j, f (t + 1 + i) :=
      Finset.sum_congr rfl (fun i hi => pos _ (by omega) (by simp at hi; omega))
    have e3 : ∑ i ∈ Finset.range t, F (t + 1 + j + 1 + 1 + i) =
        ∑ i ∈ Finset.range t, f (t + 1 + (j + 1) + 1 + i) :=
      Finset.sum_congr rfl (fun i hi => pos _ (by omega) (by omega))
    rw [e1, e2, e3]
    abel_nf
end GlobalTheory.BadShare.Basic
end
end

set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
open Formalism.MainNotions.ArithmeticCylinders
namespace GlobalTheory.BadShare.Basic
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (s k : ℕ) (hN : N = k + 2 * s + 1) (h : s + k < N)
    (M : Matrix (Fin N) (Fin N) (ZMod g)) :
    (∑ a, ∑ b, if (levOfChar ψ hψ N true s k h).Edge a b then M a b else 0) = phiJ k s M := by
  unfold levOfChar Lev.Edge
  simp only [↓reduceIte]
  have inner : ∀ a : Fin N, (∑ b : Fin N, if ((b : ℕ) = a + 1 ∧ (a : ℕ) + 1 ≠ s ∧ ¬(0 < k ∧ (a : ℕ) + 1 = s + k) ∨
      (a : ℕ) + 1 = s ∧ (b : ℕ) = s + k) then M a b else 0) =
      (if (a : ℕ) + 1 ≠ s ∧ ¬(0 < k ∧ (a : ℕ) + 1 = s + k) then entN M a (a + 1) else 0) +
        (if (a : ℕ) + 1 = s then entN M a (s + k) else 0) := by
    intro a
    have hb : ∀ b : Fin N, (if ((b : ℕ) = a + 1 ∧ (a : ℕ) + 1 ≠ s ∧ ¬(0 < k ∧ (a : ℕ) + 1 = s + k) ∨
        (a : ℕ) + 1 = s ∧ (b : ℕ) = s + k) then M a b else 0) =
        (if (a : ℕ) + 1 ≠ s ∧ ¬(0 < k ∧ (a : ℕ) + 1 = s + k) then (if (b : ℕ) = a + 1 then M a b else 0) else 0) +
          (if (a : ℕ) + 1 = s then (if (b : ℕ) = s + k then M a b else 0) else 0) := by
      intro b
      by_cases p1 : (b : ℕ) = a + 1 <;> by_cases p2 : (a : ℕ) + 1 = s <;>
        by_cases p3 : (0 < k ∧ (a : ℕ) + 1 = s + k) <;> by_cases p4 : (b : ℕ) = s + k <;> simp [p1, p2, p3, p4]
    rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_irrel,
      sum_ite_entN, sum_ite_entN, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun a _ => inner a), Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≠ s ∧ ¬(0 < k ∧ i + 1 = s + k) then entN M i (i + 1) else 0) N,
    Fin.sum_univ_eq_sum_range (fun i => if i + 1 = s then entN M i (s + k) else 0) N,
    sum_range_eq_sum_split_of_last_eq_zero (fun i => entN M i (i + 1)) (fun i => if i + 1 ≠ s ∧ ¬(0 < k ∧ i + 1 = s + k) then entN M i (i + 1) else 0)
      s k N hN (fun i => rfl) (by unfold entN; rw [dif_neg (by omega)])]
  have e2 : ∑ i ∈ Finset.range N, (if i + 1 = s then entN M i (s + k) else 0) =
      if 1 ≤ s then entN M (s - 1) (s + k) else 0 := by
    rcases s with _ | t
    · rw [if_neg (by omega)]
      exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
    · rw [if_pos (by omega), Nat.add_sub_cancel]
      simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq' (Finset.range N) t, if_pos (Finset.mem_range.mpr (by omega))]
  have e3 : ∑ i ∈ Finset.range (s - 1), entN M (s + k + 1 + i) (s + k + 1 + i + 1) =
      ∑ i ∈ Finset.range (s - 1), entN M (s + k + 1 + i) (s + k + 2 + i) :=
    Finset.sum_congr rfl (fun i _ => by rw [show s + k + 1 + i + 1 = s + k + 2 + i by omega])
  rw [e2, e3]
  unfold phiJ
  by_cases hs : 1 ≤ s
  · simp only [if_pos hs]
    abel
  · simp only [if_neg hs]
    abel
end GlobalTheory.BadShare.Basic
