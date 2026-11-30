-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.cross_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:59.375134+00:00
-- url     : https://prove2.me/submissions/ed4fd94b-53d8-4000-87d5-5e1e6ea95d13

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_19.hex_63.Thm_GlobalTheory_FiltrationEquivalenceRelation_mem_orth_succ
import Theorems.hex_11.hex_12.Thm_GlobalTheory_FiltrationEquivalenceRelation_swap
import Theorems.hex_e4.hex_b8.Thm_GlobalTheory_FiltrationEquivalenceRelation_sum_word
import Theorems.hex_e8.hex_12.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ew_cons
import Theorems.hex_7d.hex_d4.Thm_GlobalTheory_FiltrationEquivalenceRelation_cross_one
import Theorems.hex_e0.hex_08.Thm_GlobalTheory_FiltrationEquivalenceRelation_swap_dd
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hU : KSt E U) [FiniteDimensional ℂ U] (hπ : IsPr π U) {c0 : ℝ}
    (hC : ∀ v ∈ U, CK E v = (c0 : ℂ) • v)
    (hb : ∀ ν, ∀ y ∈ Fil E U 2, Hw E ν y → Ph E π 1 y ≠ 0 → c0 + ((p + q : ℕ) : ℝ) + 2 ≤ casK ν) :
    ∀ (k : ℕ) (x : V), x ∈ (Fil E U k)ᗮ → (k : ℝ) * ∑ w, ‖π (Ew E k w x)‖ ^ 2 ≤ ∑ w, ∑ a, ∑ b,
      (⟪Kc E a b (π (Ew E k w x)), π (Ew E k w (Kc E a b x) - Kc E a b (Ew E k w x))⟫_ℂ).re
  | 0, x, _ => by simp [Ew]
  | k + 1, x, hx => by
    rw [sum_word, sum_word]
    simp only [Ew_cons]
    have e : ∀ (c d : Ix p q) (w : Fin k → Ix p q × Ix p q) (a b : Ix p q),
        (⟪Kc E a b (π (Ew E k w (Nc E c d x))),
          π (Ew E k w (Nc E c d (Kc E a b x)) - Kc E a b (Ew E k w (Nc E c d x)))⟫_ℂ).re =
        (⟪Kc E a b (π (Ew E k w (Nc E c d x))),
          π (Ew E k w (Kc E a b (Nc E c d x)) - Kc E a b (Ew E k w (Nc E c d x)))⟫_ℂ).re +
        (⟪Kc E a b (π (Nc E c d (Ew E k w x))),
          π (Nc E c d (Kc E a b (Ew E k w x)) - Kc E a b (Nc E c d (Ew E k w x)))⟫_ℂ).re := by
      intro c d w a b
      rw [← swap_dd h hU hπ a b c d k w x hx, ← swap h hU hπ c d k w x hx, ← Complex.add_re,
        ← inner_add_right, ← map_add, map_sub (Ew E k w)]
      congr 3
      abel
    simp only [e, Finset.sum_add_distrib]
    have k1 := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
      Finset.sum_le_sum (s := Finset.univ) fun d _ =>
        solution h hU hπ hC hb k _ (((mem_orth_succ h hπ).mp hx).2 c d)
    have k2 := Finset.sum_le_sum (s := Finset.univ) fun (w : Fin k → Ix p q × Ix p q) _ =>
      cross_one h hU hπ hC hb (Ew E k w x)
    have sw : ∀ f : Ix p q → Ix p q → (Fin k → Ix p q × Ix p q) → ℝ,
        ∑ w, ∑ c, ∑ d, f c d w = ∑ c, ∑ d, ∑ w, f c d w := by
      intro f
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [sw, sw] at k2
    simp only [← Finset.mul_sum] at k1
    simp only [← swap h hU hπ _ _ k _ x hx] at k2 ⊢
    push_cast
    linarith
end GlobalTheory.FiltrationEquivalenceRelation
