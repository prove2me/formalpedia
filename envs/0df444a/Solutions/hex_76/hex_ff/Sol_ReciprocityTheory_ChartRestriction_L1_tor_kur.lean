-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.tor_kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:04:46.788203+00:00
-- url     : https://prove2.me/submissions/9df614ae-8dec-4e29-bea6-cce2adf79a85

import Mathlib
import Definitions.hex_39.hex_ff.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorTwo
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Definitions.hex_33.hex_f3.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorContr
import Definitions.hex_8d.hex_a9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorClose
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Theorems.hex_53.hex_ee.Thm_ReciprocityTheory_ChartRestriction_L1_tor_x_mem
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d7.hex_2b.Thm_ReciprocityTheory_ChartRestriction_L1_sqrt_mem
import Theorems.hex_35.hex_f3.Thm_ReciprocityTheory_ChartRestriction_L1_tor_two
import Theorems.hex_28.hex_ab.Thm_ReciprocityTheory_ChartRestriction_L1_tor_y_unit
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
theorem _root_.solution (h : GoodPair l g2 g3) (P : (shortW g2 g3).toAffine.Point) (N : ℕ) (hN0 : 0 < N)
    (hN : ¬ l ∣ N) (hNP : N • P = 0) (hP0 : P ≠ 0) : px _ P ∈ MaximalUnramifiedExtension l ∧ py _ P ∈ MaximalUnramifiedExtension l := by
  by_cases h2 : P + P = 0
  · exact tor_two h P hP0 h2
  have hx := tor_x_mem h P N hN0 hN hNP h2
  have hy := tor_y_unit h P N hN hNP h2
  refine ⟨hx, ?_⟩
  have hl : l ≠ 2 := by have := h.five; omega
  have heq : (py _ P) ^ 2 = (px _ P) ^ 3 - g2 / 4 * px _ P - g3 / 4 := by
    match P, hP0 with
    | .zero, hP0 => exact absurd rfl hP0
    | .some x y hxy, _ =>
      have := (Affine.equation_iff _ _).mp hxy.1
      simp only [shortW, px, py] at this ⊢
      linear_combination this
  have h4 : (4 : ℂ_[l]) ∈ MaximalUnramifiedExtension l := by exact_mod_cast natCast_mem (MaximalUnramifiedExtension l) 4
  refine sqrt_mem l hl _ _ ?_ hy heq
  exact sub_mem (sub_mem (pow_mem hx 3) (mul_mem (div_mem h.mem2 h4) hx)) (div_mem h.mem3 h4)
end ReciprocityTheory.ChartRestriction.L1
