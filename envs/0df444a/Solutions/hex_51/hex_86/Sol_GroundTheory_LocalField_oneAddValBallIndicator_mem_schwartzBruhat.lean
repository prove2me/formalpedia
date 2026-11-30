-- Prove2me | solution 1 for GroundTheory.LocalField.oneAddValBallIndicator_mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:52.685263+00:00
-- url     : https://prove2.me/submissions/876abab8-24ea-4423-8016-f7a624e12f22

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_e4.hex_7c.Thm_GroundTheory_LocalField_oneAddValBallIndicator_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_ca.hex_30.Thm_GroundTheory_LocalField_isLocallyConstant_of_add_valBall
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
omit [MeasurableSpace K] [BorelSpace K]
namespace GroundTheory.LocalField
theorem _root_.solution {c : ℤ} (hc : 0 ≤ c) :
    oneAddValBallIndicator c ∈ schwartzBruhat K := by
  refine ⟨isLocallyConstant_of_add_valBall (N := c) fun x h hh => ?_, ?_⟩
  · have hiff : x + h - 1 ∈ valBall K c ↔ x - 1 ∈ valBall K c := by
      rw [show x + h - 1 = (x - 1) + h by ring]
      exact ⟨fun h' => by simpa using sub_mem h' hh, fun h' => add_mem h' hh⟩
    classical
    rw [oneAddValBallIndicator_apply, oneAddValBallIndicator_apply]
    exact if_congr hiff rfl rfl
  · refine HasCompactSupport.intro (isCompact_valBall 0) fun x hx => ?_
    classical
    rw [oneAddValBallIndicator_apply, if_neg]
    intro h1
    have h0 : (1 : K) ∈ valBall K 0 := by rw [mem_valBall_iff_le_ord one_ne_zero, ord_one]
    exact hx (by simpa using add_mem (valBall_antitone hc h1) h0)
end GroundTheory.LocalField
