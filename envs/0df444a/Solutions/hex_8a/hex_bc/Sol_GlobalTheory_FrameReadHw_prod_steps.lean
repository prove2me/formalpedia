-- Prove2me | solution 1 for GlobalTheory.FrameReadHw.prod_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:33:38.507264+00:00
-- url     : https://prove2.me/submissions/670699e1-8ffe-4ef9-93b5-e7f54eb87a83

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_d8.hex_63.Thm_GlobalTheory_FrameReadHw_sum_mul_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
variable {R : Type} [CommRing R]
namespace GlobalTheory.FrameReadHw
theorem _root_.solution {n : ℕ} (L : ℕ → R) (hL : L 0 = 1) (A B : ℕ → ℕ) (hA : Antitone A) (hB : Antitone B)
    (hAn : A n = 0) (hBn : B n = 0) (s : ℤ) (lam : DomWeight n)
    (hw : ∀ i : Fin n, lam.w i = s + A i - B (n - 1 - i)) :
    (∏ i ∈ Finset.range n, L (i + 1) ^ (A i - A (i + 1))) *
      ∏ i ∈ Finset.range n, (L n ^ i * L (n - 1 - i)) ^ (B i - B (i + 1)) =
    L n ^ (((∑ i ∈ Finset.range n, B i : ℕ) : ℤ) + lam.detShift - s).toNat *
      ∏ i : Fin n, L (i + 1) ^ (lam.natW i - Formalism.GradedWeylDivisibility.nuNext lam.natW i) := by
  rcases n with _ | m
  · simp [hL]
  have hd : lam.detShift = s + A m - B 0 := by
    rw [DomWeight.detShift, dif_pos (Nat.succ_pos m), hw]; simp
  have hs := sum_mul_step B hB (m + 1)
  rw [Finset.sum_range_succ _ (m + 1), hBn] at hs
  have he : (((∑ i ∈ Finset.range (m + 1), B i : ℕ) : ℤ) + lam.detShift - s).toNat =
      ∑ i ∈ Finset.range (m + 1), i * (B i - B (i + 1)) + A m := by
    rw [hd]; omega
  have hlast : lam.natW (Fin.last m) - Formalism.GradedWeylDivisibility.nuNext lam.natW (Fin.last m) = 0 := by
    have : lam.natW (Fin.last m) = 0 := by
      rw [DomWeight.natW, hd, hw]; simp
    omega
  have hstep : ∀ i : Fin m, lam.natW i.castSucc - Formalism.GradedWeylDivisibility.nuNext lam.natW i.castSucc =
      (A i - A (i + 1)) + (B (m - 1 - i) - B (m - 1 - i + 1)) := by
    intro i
    have hi := i.isLt
    rw [Formalism.GradedWeylDivisibility.nuNext, dif_pos (by simpa using hi)]
    simp only [DomWeight.natW, hd, hw, Fin.val_castSucc]
    have e1 : m + 1 - 1 - (i : ℕ) = m - 1 - i + 1 := by omega
    have e2 : m + 1 - 1 - ((i : ℕ) + 1) = m - 1 - i := by omega
    rw [e1, e2]
    have h1 := hA (Nat.le_succ i)
    have h2 := hA (show (i : ℕ) + 1 ≤ m by omega)
    have h3 := hB (Nat.le_succ (m - 1 - i))
    have h4 := hB (Nat.zero_le (m - 1 - i))
    simp only [Nat.succ_eq_add_one] at h1 h3
    omega
  rw [he, Fin.prod_univ_castSucc, hlast]
  simp only [hstep, Fin.val_castSucc]
  rw [Fin.prod_univ_eq_prod_range (fun i => L (i + 1) ^ ((A i - A (i + 1)) + (B (m - 1 - i) - B (m - 1 - i + 1)))) m]
  simp only [mul_pow, pow_add, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_range_succ (fun i => L (i + 1) ^ (A i - A (i + 1))), hAn,
    Finset.prod_range_succ (fun i => L (m + 1 - 1 - i) ^ (B i - B (i + 1))),
    show m + 1 - 1 - m = 0 by omega, hL,
    ← Finset.prod_range_reflect (fun i => L (m + 1 - 1 - i) ^ (B i - B (i + 1)))]
  have : ∏ j ∈ Finset.range m, L (m + 1 - 1 - (m - 1 - j)) ^ (B (m - 1 - j) - B (m - 1 - j + 1)) =
      ∏ j ∈ Finset.range m, L (j + 1) ^ (B (m - 1 - j) - B (m - 1 - j + 1)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show m + 1 - 1 - (m - 1 - j) = j + 1 by omega]
  rw [this]
  simp only [Nat.sub_zero, one_pow, pow_zero]
  ring
end GlobalTheory.FrameReadHw
