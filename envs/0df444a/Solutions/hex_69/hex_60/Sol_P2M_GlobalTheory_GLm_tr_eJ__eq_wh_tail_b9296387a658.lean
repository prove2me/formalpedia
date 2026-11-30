-- Prove2me | solution 1 for P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:25:28.087712+00:00
-- url     : https://prove2.me/submissions/95084814-1958-460a-82d5-2bb115735677

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Theorems.hex_d3.hex_65.Thm_GlobalTheory_GLm_TraceTail_isUnit_of_isUniUp
import Theorems.hex_f1.hex_63.Thm_GlobalTheory_GLm_TraceTail_val_toG
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_GLm_TraceTail_tr_eDat
import Theorems.hex_c2.hex_ed.Thm_GlobalTheory_GLm_TraceTail_card_uniUp
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_GLm_TraceTail_isUniUp_iff
import Theorems.hex_ba.hex_d3.Thm_GlobalTheory_GLm_TraceTail_entN_tl
import Theorems.hex_f8.hex_fd.Thm_GlobalTheory_GLm_TraceTail_fibre_iff
import Theorems.hex_40.hex_42.Thm_GlobalTheory_GLm_TraceTail_sup_split
import Theorems.hex_2c.hex_c1.Thm_GlobalTheory_GLm_TraceTail_exp_split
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
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open scoped Classical
namespace GlobalTheory.GLm
theorem _root_.solution (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (N k : ℕ) (χ : Gn g N → ℂ)
    (hk : k < N) :
    tr (eJ' g N k ψ) χ = wh ψ (fun h : Gn g k => tail ψ (k + 1) χ (diag1 h (k + 1))) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = k + 1 + r := ⟨N - (k + 1), by omega⟩
  have c1 := card_uniUp (g := g) (k + 1 + r) (fun b => b = k)
  have c2 := card_uniUp (g := g) k (fun _ => False)
  simp only [forall_eq] at c1
  simp only [false_imp_iff, implies_true, and_true] at c2
  unfold wh eU eJ'
  rw [tr_eDat, tr_eDat]
  have e1 : ((Finset.univ.filter fun u : Gn g (k + 1 + r) => IsUniUp (u : Mt g (k + 1 + r)) ∧
      ∀ a, a < k → entN (u : Mt g (k + 1 + r)) a k = 0).card : ℂ) =
      ((Finset.univ.filter fun u : Gn g k => IsUniUp (u : Mt g k)).card : ℂ) *
        (g : ℂ) ^ ((k + 1) * r + r * (r - 1) / 2) := by
    have h1 := exp_split k r
    rw [c2]
    refine (congrArg _ (Eq.trans (by congr) c1)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_add]
    congr 1
    convert h1
  refine Eq.trans (congrArg₂ _ (congrArg _ (Eq.trans (by congr) e1)) rfl) ?_
  rw [mul_inv, mul_assoc]
  congr 1
  unfold tail
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  have : ∀ (c : ℂ) (A : Prop) [Decidable A] (B : Gn g (k + 1 + r) → Prop) [DecidablePred B] (f : Gn g (k + 1 + r) → ℂ) (d : ℂ),
      (if A then d * (c * ∑ x, if B x then f x else 0) else 0) =
        c * ∑ x, if A ∧ B x then d * f x else 0 := by
    intro c A _ B _ f d
    by_cases hA : A
    · simp only [hA, if_true, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    · simp [hA]
  simp only [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [fibre_iff hk]
  split_ifs with hx
  · have hx' := (isUniUp_iff _).1 hx.1
    have hU : IsUnit (tl k (x : Mt g (k + 1 + r))) := by
      refine isUnit_of_isUniUp ((isUniUp_iff _).2 fun a b ha hb => ?_)
      rw [entN_tl _ _ ha hb]
      exact hx' a b (by omega) (by omega)
    rw [Finset.sum_eq_single (toG (tl k (x : Mt g (k + 1 + r))))]
    · rw [if_pos ⟨hx, val_toG hU⟩, val_toG hU, sup_split hk _ hx.2, AddChar.map_add_eq_mul, mul_inv]
      ring
    · intro u _ hu
      exact if_neg fun h => hu (Units.ext (h.2.trans (val_toG hU).symm))
    · simp
  · simp [hx]
end GlobalTheory.GLm
