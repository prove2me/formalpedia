-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.key_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:52.04625+00:00
-- url     : https://prove2.me/submissions/e24d05e4-fdef-4101-81bf-ce8a70951b05

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_b0.hex_89.Thm_Formalism_MainNotions_TestSideCounting_dg_false_diag
import Theorems.hex_52.hex_fa.Thm_Formalism_MainNotions_TestSideCounting_tail_inj
import Theorems.hex_16.hex_50.Thm_Formalism_MainNotions_TestSideCounting_no_zero_low
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
private theorem sum_mul_dg_diag_eq_sum_filter (m n : ℕ) (β : Fin (m + 1) →₀ ℕ) (t : Fin (m + 1)) (ht : t.val < m)
    (hn : t.val + 1 = n) :
    ∑ c, β c * dg m false c (t, t) = ∑ c : Fin (m + 1) with n ≤ c.val, β c := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [dg_false_diag m c t ht]
  by_cases hc : t < c
  · rw [Fin.lt_def] at hc
    rw [if_pos (Fin.lt_def.mpr hc), if_pos (by omega), mul_one]
  · rw [Fin.lt_def] at hc
    rw [if_neg (fun h => hc (Fin.lt_def.mp h)), if_neg (by omega), mul_zero]
end Formalism.MainNotions.TestSideCounting
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (m : ℕ) (top vec : Bool) (d : ℕ) (ν : Fin (m + 1) → ℕ) (htop : top = false → d = 0)
    (α α' : Fin (m + 1) →₀ ℕ) (hα : ∑ c, α c = d) (hα' : ∑ c, α' c = d) (x x' : Xs m top vec ν)
    (h : (∑ c, α c • dg m vec c) + x.1 = (∑ c, α' c • dg m vec c) + x'.1) : α = α' := by
  ext c
  cases top
  · have hd := htop rfl
    have h1 : α c = 0 := Finset.sum_eq_zero_iff.mp (hα.trans hd) c (Finset.mem_univ c)
    have h2 : α' c = 0 := Finset.sum_eq_zero_iff.mp (hα'.trans hd) c (Finset.mem_univ c)
    rw [h1, h2]
  · cases vec
    · have hz : ∀ y : Xs m true false ν, ∀ t : Fin (m + 1), y.1 (t, t) = 0 := by
        intro y t
        obtain ⟨⟨hI, _⟩, htop'⟩ := y.2
        have hrow := (htop' rfl).2 rfl
        exact no_zero_low y.1 hI (fun z hz t' => by
          have hz0 : z = 0 := Fin.ext hz
          rw [hz0]
          exact hrow t') t.val t t rfl le_rfl
      have htail : ∀ n, (∑ c : Fin (m + 1) with n ≤ c.val, α c) =
          ∑ c : Fin (m + 1) with n ≤ c.val, α' c := by
        intro n
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          have z0 : ∀ β : Fin (m + 1) →₀ ℕ, (∑ c : Fin (m + 1) with 0 ≤ c.val, β c) = ∑ c, β c := by
            intro β
            rw [Finset.filter_true_of_mem (fun c _ => Nat.zero_le c.val)]
          rw [z0 α, z0 α', hα, hα']
        · by_cases hnm : n ≤ m
          · have ht : n - 1 < m + 1 := by omega
            have he := congrArg (fun f => f ((⟨n - 1, ht⟩ : Fin (m + 1)), (⟨n - 1, ht⟩ : Fin (m + 1)))) h
            simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at he
            rw [hz x, hz x', add_zero, add_zero,
              sum_mul_dg_diag_eq_sum_filter m n α _ (by show n - 1 < m; omega) (by show n - 1 + 1 = n; omega),
              sum_mul_dg_diag_eq_sum_filter m n α' _ (by show n - 1 < m; omega) (by show n - 1 + 1 = n; omega)] at he
            exact he
          · have z1 : ∀ β : Fin (m + 1) →₀ ℕ, (∑ c : Fin (m + 1) with n ≤ c.val, β c) = 0 := by
              intro β
              apply Finset.sum_eq_zero
              intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              have := c.isLt
              omega
            rw [z1 α, z1 α']
      have hfun := tail_inj (fun c => α c) (fun c => α' c) htail
      exact congrFun hfun c
    · have hcol : ∀ y : Xs m true true ν, ∀ a : Fin (m + 1), y.1 (a, 0) = if a = 0 then ν 0 else 0 := by
        intro y a
        obtain ⟨⟨_, hs⟩, htop'⟩ := y.2
        have h00 : y.1 (0, 0) = ν 0 := (htop' rfl).1 rfl
        have hsum := hs 0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), h00] at hsum
        have hrest : ∑ b ∈ Finset.univ.erase (0 : Fin (m + 1)), y.1 (b, 0) = 0 := by omega
        split_ifs with ha
        · rw [ha]
          exact h00
        · exact Finset.sum_eq_zero_iff.mp hrest a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
      have he := congrArg (fun f => f (c, (0 : Fin (m + 1)))) h
      simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at he
      rw [hcol x, hcol x'] at he
      have hs1 : ∀ β : Fin (m + 1) →₀ ℕ, ∑ c', β c' * dg m true c' (c, 0) = β c := by
        intro β
        rw [Finset.sum_eq_single c]
        · simp [dg]
        · intro b _ hb
          simp [dg, Finsupp.single_apply, hb]
        · intro hc
          exact absurd (Finset.mem_univ c) hc
      rw [hs1 α, hs1 α'] at he
      split_ifs at he <;> omega
end Formalism.MainNotions.TestSideCounting
