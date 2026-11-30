-- Prove2me | solution 1 for GlobalTheory.MeanTop.Inhab.joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:01.283245+00:00
-- url     : https://prove2.me/submissions/b1c3db4d-6dcc-466d-a903-535ab4fe52ff

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Theorems.hex_85.hex_b7.Thm_GlobalTheory_MeanTop_Inhab_exists_wts
import Theorems.hex_6c.hex_5b.Thm_GlobalTheory_MeanTop_Inhab_f_pos
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_MeanTop_Inhab_page_b
import Theorems.hex_b8.hex_8a.Thm_GlobalTheory_MeanTop_Inhab_page_params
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology
namespace GlobalTheory.MeanTop.Inhab
theorem _root_.solution {D : D7} (Y : ShimX D.what₂.Tau) (K : Type) [Field K] [NumberField K] [StarRing K] (kc c0 : ℕ) (CI Ce C2 : ℝ)
    (hCe : 0 ≤ Ce) (hC2 : 0 ≤ C2) (h1 : 1 ≤ kc) (h2 : kc < Y.j) (h3 : Y.N - Y.j < Y.j) (hrd : 4 ≤ D.host.rdE)
    (hbad : Y.lev.card ≤ 15)
    (sl : ℝ → (D.what₂.Tau → Fin Y.N → ℝ) → Y.Comp → ℝ) (hsl : ∀ B u, GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.IsSlope Y B u (sl B u)) :
    ∃ (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P) (W : Wts D.what₂.Tau Y.N), W.kc = kc ∧ W.c0 = c0 ∧ PageParams P ∧ MeanTie Y F W shifts CI ∧
      LiftTie Y F W ∧ MeanSizes Y W shifts ∧ SumBound P W shifts Ce C2 ∧
      ∃ e : Y.Comp ≃ F.ι, ∀ c, F.sl (e c) = sl (bZero Y W) (reWt W.u') c := by
  have hj := Y.j_lt
  have hD : 1 ≤ WeightThresholdDefs.dimY Y := by
    show 1 ≤ Fintype.card D.what₂.Tau * (Y.N * (Y.N - 1) / 2)
    rw [D.what₂.card_Tau]
    have a : 3 * 2 ≤ Y.N * (Y.N - 1) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_pos (f_pos D) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, Y.N = kc + (n + 1) := ⟨Y.N - kc - 1, by omega⟩
  obtain ⟨b0, hW⟩ := exists_wts D.what₂.Tau Y.N kc Y.j (25 * WeightThresholdDefs.dimY Y ^ 2 * ((kc + 1) * (n + 1))) (WeightThresholdDefs.dimY Y) c0
    (32 * D.R.f * Y.N ^ 2) h1 h2 hj h3 (by
      have : 1 ≤ (kc + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
      have h25 : 4 * WeightThresholdDefs.dimY Y + 4 ≤ 25 * WeightThresholdDefs.dimY Y ^ 2 := by nlinarith
      exact h25.trans (Nat.le_mul_of_pos_right _ this))
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2187 + |Real.log D.host.rdE| + |dlogL D 1| + |b0| + 4 * (D.R.f : ℝ) * (Y.N : ℝ) ^ 2 := ⟨_, rfl⟩
  have n1 := abs_nonneg (Real.log D.host.rdE)
  have n2 := abs_nonneg (dlogL D 1)
  have n3 := abs_nonneg b0
  have n4 : 0 ≤ 4 * (D.R.f : ℝ) * (Y.N : ℝ) ^ 2 := by positivity
  have hb : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  obtain ⟨W, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hW (Real.exp x) (by linarith [le_abs_self b0])
  have hP : PageParams (page D Y.N W.kc x W.S W.eta) :=
    page_params D Y.N W.kc x W.S W.eta hrd (by linarith) (by linarith [le_abs_self (Real.log D.host.rdE)]) (by linarith)
      (by omega) w10 (by rw [w3]; exact w11) (by rw [w3]; exact w12)
  have hm : (Y.N : ℝ) - W.kc = (n : ℝ) + 1 := by
    rw [w3]
    have : (Y.N : ℝ) = kc + (n + 1) := by exact_mod_cast hn
    linarith
  refine ⟨page D Y.N W.kc x W.S W.eta, fac Y K x W shifts CI (sl (bZero Y W) (reWt W.u')), W, w3, w7, hP,
    ⟨w4, w6, w2, ?_, ⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, hsl _ _⟩,
      ⟨by rw [page_b, w8], rfl, rfl, rfl, D.what₂.card_Tau⟩, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩,
    ⟨w1, by rw [w8]; linarith, by exact_mod_cast w9, hbad, by norm_num [shifts], by norm_num [shifts],
      by norm_num [shifts]⟩, ?_, Equiv.refl _, fun _ => rfl⟩
  · rw [w5]
    show ((⌈(5 * ((Y.N : ℝ) - W.kc)) ^ 2 * ((W.Dd : ℕ) : ℝ) ^ 2 * ((W.kc : ℝ) + 1) / ((Y.N : ℝ) - W.kc)⌉ : ℤ) : ℝ) = _
    have e : (5 * ((Y.N : ℝ) - W.kc)) ^ 2 * ((W.Dd : ℕ) : ℝ) ^ 2 * ((W.kc : ℝ) + 1) / ((Y.N : ℝ) - W.kc) =
        ((25 * WeightThresholdDefs.dimY Y ^ 2 * ((kc + 1) * (n + 1)) : ℕ) : ℝ) := by
      rw [hm, w3, w6]; push_cast; field_simp; ring
    rw [e, Int.ceil_natCast]; norm_cast
  · have hT : (0 : ℝ) ≤ W.T := Nat.cast_nonneg _
    have hl : 0 ≤ l1 W.u1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hLL : 0 ≤ (page D Y.N W.kc x W.S W.eta).LL0 := by
      have a1 : 1 ≤ (page D Y.N W.kc x W.S W.eta).llx := hP.2.2.2.2.2.2.2.2.2.2.2.1
      have a2 : 0 ≤ Real.log ((page D Y.N W.kc x W.S W.eta).b * (page D Y.N W.kc x W.S W.eta).rd) := by
        rw [page_b]
        apply Real.log_nonneg
        show 1 ≤ Real.exp x * D.host.rdE
        nlinarith
      unfold SlopeBoundParameters.LL0
      exact add_nonneg (add_nonneg (mul_nonneg a2 (by linarith)) (abs_nonneg _)) hlx
    have hY : 0 ≤ addY C2 (page D Y.N W.kc x W.S W.eta) := by
      unfold addY
      rw [page_b]
      show 0 ≤ C2 * (D.R.f : ℝ) * ((Y.N : ℝ) - W.kc) * Real.exp x * Real.log x
      rw [hm]; positivity
    have hC : 0 ≤ Ce * (page D Y.N W.kc x W.S W.eta).LL0 * (W.T * l1 W.u1) := by positivity
    unfold SumBound shifts
    simp only [Finset.sum_singleton]
    push_cast
    nlinarith
end GlobalTheory.MeanTop.Inhab
