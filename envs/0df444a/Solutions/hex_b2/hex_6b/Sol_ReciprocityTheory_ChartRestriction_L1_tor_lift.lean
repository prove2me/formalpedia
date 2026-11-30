-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.tor_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:38.04247+00:00
-- url     : https://prove2.me/submissions/638f7a23-2ca0-4f0e-8f8d-2110585abb4a

import Mathlib
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
import Definitions.hex_50.hex_76.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorHensel
import Definitions.hex_24.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorSub
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Theorems.hex_2b.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_cubic_close
import Theorems.hex_37.hex_88.Thm_ReciprocityTheory_ChartRestriction_L1_norm_one_of_close
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_8f.hex_a6.Thm_Formalism_L2_Th1_E_UnitDiff_of
import Theorems.hex_04.hex_bf.Thm_Formalism_L2_Th1_E_nonsingular_norm
import Theorems.hex_b8.hex_de.Thm_ReciprocityTheory_ChartRestriction_L1_exists_sqrt
import Theorems.hex_c4.hex_20.Thm_ReciprocityTheory_ChartRestriction_L1_good_coeff
import Theorems.hex_41.hex_fb.Thm_ReciprocityTheory_ChartRestriction_L1_good_int
import Theorems.hex_31.hex_2e.Thm_ReciprocityTheory_ChartRestriction_L1_inSub_neg
import Theorems.hex_c8.hex_c9.Thm_ReciprocityTheory_ChartRestriction_L1_integral_of_not_mem_formalGroup
import Theorems.hex_30.hex_79.Thm_ReciprocityTheory_ChartRestriction_L1_res_full
import Theorems.hex_28.hex_15.Thm_ReciprocityTheory_ChartRestriction_L1_tch_mem_kur
import Theorems.hex_76.hex_20.Thm_ReciprocityTheory_ChartRestriction_L1_tch_norm_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (h : GoodPair l g2 g3) (P : (shortW g2 g3).toAffine.Point) (hP0 : P ≠ 0)
    (hx : ‖px _ P‖ ≤ 1) (hy : ‖py _ P‖ = 1) :
    ∃ Q : (shortW g2 g3).toAffine.Point, InSub (MaximalUnramifiedExtension l) Q ∧ InFormalGroupPoints (P - Q) := by
  have hI := good_int h
  have hC := good_coeff h
  obtain ⟨-, -, -, h4, h6, -⟩ := hI
  obtain ⟨-, -, -, m4, m6⟩ := hC
  have hl2 : l ≠ 2 := by have := h.five; omega
  cases P with
  | zero => exact absurd rfl hP0
  | some x y hns =>
    change ‖x‖ ≤ 1 at hx
    change ‖y‖ = 1 at hy
    obtain ⟨a, haT, hxa⟩ := res_full l x hx
    have haK : a ∈ MaximalUnramifiedExtension l := tch_mem_kur l haT
    have ha1 : ‖a‖ ≤ 1 := tch_norm_le l haT
    have hE : y ^ 2 = x ^ 3 + (shortW g2 g3).a₄ * x + (shortW g2 g3).a₆ := by
      have := (WeierstrassCurve.Affine.equation_iff _ _).1 hns.1
      simpa [shortW] using this
    set p := (shortW g2 g3).a₄ with hp
    set q := (shortW g2 g3).a₆ with hq
    have hc1 : ‖a ^ 3 + p * a + q‖ = 1 := by
      refine norm_one_of_close (d := y ^ 2) (by rw [norm_pow, hy, one_pow]) ?_
      rw [hE]
      exact cubic_close hx ha1 h4 hxa
    have hcK : a ^ 3 + p * a + q ∈ MaximalUnramifiedExtension l :=
      add_mem (add_mem (pow_mem haK 3) (mul_mem m4 haK)) m6
    obtain ⟨b, hbK, hb2, hb1⟩ := exists_sqrt l hl2 _ hcK hc1
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hb1
      exact zero_ne_one hb1
    have hQns : (shortW g2 g3).toAffine.Nonsingular a b := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      refine ⟨?_, Or.inr ?_⟩
      · rw [WeierstrassCurve.Affine.equation_iff]
        simp only [shortW] at hb2 hp hq ⊢
        rw [hb2, hp, hq]
        ring
      · simp only [shortW]
        intro hh
        apply hb0
        have h2 : (2 : ℂ_[l]) * b = 0 := by linear_combination hh
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 two_ne_zero
        · exact h3
    set P : (shortW g2 g3).toAffine.Point := .some x y hns with hPdef
    set Q : (shortW g2 g3).toAffine.Point := .some a b hQns with hQdef
    have hQS : InSub (MaximalUnramifiedExtension l) Q := ⟨haK, hbK⟩
    by_cases h1 : InFormalGroupPoints (P - Q)
    · exact ⟨Q, hQS, h1⟩
    by_cases h2 : InFormalGroupPoints (P + Q)
    · exact ⟨-Q, inSub_neg _ _ (good_coeff h) Q hQS, by rwa [sub_neg_eq_add]⟩
    exfalso
    obtain ⟨d0, dx, -⟩ := integral_of_not_mem_formalGroup h _ h1
    obtain ⟨s0, sx, -⟩ := integral_of_not_mem_formalGroup h _ h2
    have hu := Formalism.L2.Th1.E.UnitDiff_of Formalism.L2.Th1.E.nonsingular_norm ℂ_[l] (shortW g2 g3) (good_int h) P Q
      hP0 (WeierstrassCurve.Affine.Point.some_ne_zero _) s0 d0 hx hy.le ha1 hb1.le sx dx
    change ‖x - a‖ = 1 at hu
    exact absurd hu hxa.ne
end ReciprocityTheory.ChartRestriction.L1
