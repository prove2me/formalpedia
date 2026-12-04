-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.weierstrass_preparation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:56:20.734373+00:00
-- url     : https://prove2.me/submissions/a1269e5e-5479-4d5a-88a5-28dfaface0b3

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_a2.hex_6a.Thm_GroundTheory_PAdicHodge_Laurent_prep_limit
import Theorems.hex_d5.hex_4a.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_trunc_lt
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_7b.hex_3b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_highIndex_lt
import Theorems.hex_ab.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lt_lowIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {τ₁ τ₂ : ℝ} {f : ℤ → K} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (h₁ : ConvergesAt f τ₁) (h₂ : ConvergesAt f τ₂) (hf : f ≠ 0) :
    ∃ P u : ℤ → K, (∀ n, n < lowIndex f τ₁ ∨ highIndex f τ₂ < n → P n = 0) ∧
      ConvergesAt u τ₁ ∧ ConvergesAt u τ₂ ∧ gaussNorm (u - Pi.single 0 1) τ₁ < 1 ∧
      gaussNorm (u - Pi.single 0 1) τ₂ < 1 ∧ f = cmul P u := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  set L := lowIndex f τ₁
  set H := highIndex f τ₂
  have hLH : L ≤ H :=
    (lowIndex_le_highIndex hτ₁ h₁ hf).trans (highIndex_mono hτ₁ hτ h₁ h₂ hf)
  have hF₁ := gaussNorm_pos hτ₁ h₁ hf
  have hF₂ := gaussNorm_pos hτ₂ h₂ hf
  have hlt₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ < gaussNorm f τ₁ :=
    gaussNorm_sub_trunc_lt hτ₁ h₁ hf fun n hn => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hn
      rcases hn with hn | hn
      · exact weight_lt_of_lt_lowIndex hτ₁ h₁ hf hn
      · exact weight_lt_of_highIndex_lt hτ₁ h₁ hf
          (lt_of_le_of_lt (highIndex_mono hτ₁ hτ h₁ h₂ hf) hn)
  have hlt₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ < gaussNorm f τ₂ :=
    gaussNorm_sub_trunc_lt hτ₂ h₂ hf fun n hn => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hn
      rcases hn with hn | hn
      · exact weight_lt_of_lt_lowIndex hτ₂ h₂ hf
          (lt_of_lt_of_le hn (lowIndex_mono hτ₁ hτ h₁ h₂ hf))
      · exact weight_lt_of_highIndex_lt hτ₂ h₂ hf hn
  set lam := max (gaussNorm (f - trunc f (Set.Icc L H)) τ₁ / gaussNorm f τ₁)
    (gaussNorm (f - trunc f (Set.Icc L H)) τ₂ / gaussNorm f τ₂)
  have hlam0 : 0 ≤ lam := le_max_of_le_left (div_nonneg (gaussNorm_nonneg hτ₁) hF₁.le)
  have hlam1 : lam < 1 := max_lt ((div_lt_one hF₁).2 hlt₁) ((div_lt_one hF₂).2 hlt₂)
  exact prep_limit hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ (lowIndex_mem hτ₁ h₁ hf) (h₁.le_gaussNorm)
    (highIndex_mem hτ₂ h₂ hf) (h₂.le_gaussNorm) hlam0 hlam1
    ((div_le_iff₀ hF₁).1 (le_max_left _ _)) ((div_le_iff₀ hF₂).1 (le_max_right _ _))
end GroundTheory.PAdicHodge.Laurent
