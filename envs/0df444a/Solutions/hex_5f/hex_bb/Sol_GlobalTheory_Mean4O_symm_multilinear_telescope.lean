-- Prove2me | solution 1 for GlobalTheory.Mean4O.symm_multilinear_telescope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:05.756786+00:00
-- url     : https://prove2.me/submissions/79ecc618-48ca-404f-a9ec-179077c321ab

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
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



set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution {e : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (num : MultilinearMap ℝ (fun _ : Fin (e + 1) => V) ℝ)
    (hs : ∀ (v : Fin (e + 1) → V) (π : Equiv.Perm (Fin (e + 1))), num (v ∘ π) = num v) (x d : V) :
    num (fun _ => x + d) - num (fun _ => x) =
      ∑ i ∈ Finset.range (e + 1), num (Fin.cons d (fun l : Fin e => if (l : ℕ) < i then x + d else x)) := by
  set T : ℕ → ℝ := fun i => num (fun k : Fin (e + 1) => if (k : ℕ) < i then x + d else x) with hT
  have h1 : num (fun _ => x + d) = T (e + 1) := by
    simp only [hT]
    congr 1
    funext k
    rw [if_pos k.2]
  have h0 : num (fun _ => x) = T 0 := by
    simp [hT]
  rw [h1, h0, ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < e + 1 := Finset.mem_range.1 hi
  have ha : T (i + 1) = num (Fin.cons (x + d) (fun l : Fin e => if (l : ℕ) < i then x + d else x)) := by
    simp only [hT]
    congr 1
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp
    · simp
  have hf : (Fin.cons x (fun l : Fin e => if (l : ℕ) < i then x + d else x) : Fin (e + 1) → V) =
      fun k : Fin (e + 1) => if 0 < (k : ℕ) ∧ (k : ℕ) ≤ i then x + d else x := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp
    · simp [Nat.succ_le_iff]
  have hb : T i = num (Fin.cons x (fun l : Fin e => if (l : ℕ) < i then x + d else x)) := by
    rw [hf, ← hs _ (Equiv.swap 0 ⟨i, hi'⟩)]
    simp only [hT]
    congr 1
    funext k
    simp only [Function.comp]
    refine if_congr ?_ rfl rfl
    have hk0 : k = 0 ↔ (k : ℕ) = 0 := Fin.ext_iff
    have hki : k = ⟨i, hi'⟩ ↔ (k : ℕ) = i := Fin.ext_iff
    rw [Equiv.swap_apply_def]
    by_cases c0 : k = 0
    · rw [if_pos c0]
      have := hk0.1 c0
      simp only
      omega
    · rw [if_neg c0]
      by_cases ci : k = ⟨i, hi'⟩
      · rw [if_pos ci]
        have := hki.1 ci
        simp only [Fin.val_zero]
        omega
      · rw [if_neg ci]
        have h2 := mt hk0.2 c0
        have h3 := mt hki.2 ci
        omega
  rw [ha, hb, MultilinearMap.cons_add]
  ring
end GlobalTheory.Mean4O
