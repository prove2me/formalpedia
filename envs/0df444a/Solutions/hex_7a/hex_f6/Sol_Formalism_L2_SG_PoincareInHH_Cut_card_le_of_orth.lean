-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.card_le_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:28.828839+00:00
-- url     : https://prove2.me/submissions/678e4a5c-0a51-407a-a0c0-15959bf8f770

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Theorems.hex_24.hex_e5.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sum_sum
import Theorems.hex_d0.hex_93.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_self_re
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {n : ℕ}
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (ε : Fin n → Bool) (q : ℕ) (w : Fin (q + 1) → Fin n → ℂ)
    (horth : ∀ j k, j ≠ k → hJ ε (w j) (w k) = 0) (hneg : ∀ j : Fin (q + 1), j ≠ Fin.last q → (hJ ε (w j) (w j)).re < 0)
    (hlast : (hJ ε (w (Fin.last q)) (w (Fin.last q))).re ≤ 0) (hne : w (Fin.last q) ≠ 0) :
    q + 1 ≤ (univ.filter fun i => ε i = false).card := by
  classical
  have hli : LinearIndependent ℂ (fun j (s : {i // ε i = false}) => w j s.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set x : Fin n → ℂ := ∑ j, g j • w j with hx
    have hπx : ∀ i, ε i = false → x i = 0 := by
      intro i hi
      have h := congrFun hg ⟨i, hi⟩
      simpa [hx, Finset.sum_apply] using h
    have hnn : ∀ i ∈ (univ : Finset (Fin n)),
        0 ≤ (if ε i then (1 : ℝ) else -1) * Complex.normSq (x i) := by
      intro i _
      cases h : ε i
      · simp [hπx i h]
      · simp [Complex.normSq_nonneg]
    have hself : (hJ ε x x).re = ∑ i, (if ε i then (1 : ℝ) else -1) * Complex.normSq (x i) :=
      hJ_self_re ε x
    have hdiag : hJ ε x x = ∑ j, conj (g j) * g j * hJ ε (w j) (w j) := by
      rw [hx, hJ_sum_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hkj; rw [horth j k (Ne.symm hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hre : (hJ ε x x).re = ∑ j, Complex.normSq (g j) * (hJ ε (w j) (w j)).re := by
      rw [hdiag, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
    have hterm : ∀ j ∈ (univ : Finset (Fin (q + 1))),
        Complex.normSq (g j) * (hJ ε (w j) (w j)).re ≤ 0 := by
      intro j _
      have h0 := Complex.normSq_nonneg (g j)
      by_cases hj : j = Fin.last q
      · subst hj; nlinarith [hlast]
      · nlinarith [hneg j hj]
    have hzero : (hJ ε x x).re = 0 :=
      le_antisymm (by rw [hre]; exact Finset.sum_nonpos hterm) (by rw [hself]; exact Finset.sum_nonneg hnn)
    have hg0 : ∀ j, j ≠ Fin.last q → g j = 0 := by
      intro j hj
      have h1 := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 (by rw [← hre]; exact hzero) j (Finset.mem_univ j)
      rcases mul_eq_zero.1 h1 with h | h
      · exact Complex.normSq_eq_zero.1 h
      · exact absurd h (hneg j hj).ne
    have hx0 : x = 0 := by
      funext i
      cases h : ε i
      · exact hπx i h
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by rw [← hself]; exact hzero) i (Finset.mem_univ i)
        rw [h] at h1
        simpa using h1
    have hxl : x = g (Fin.last q) • w (Fin.last q) := by
      rw [hx, Finset.sum_eq_single (Fin.last q)]
      · intro j _ hj; rw [hg0 j hj, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro j
    by_cases hj : j = Fin.last q
    · subst hj
      rw [hx0] at hxl
      exact (smul_eq_zero.1 hxl.symm).resolve_right hne
    · exact hg0 j hj
  simpa [Fintype.card_subtype] using hli.fintype_card_le_finrank
end Formalism.L2.SG.PoincareInHH.Cut
