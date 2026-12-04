-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.quotTr_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:35:37.035765+00:00
-- url     : https://prove2.me/submissions/15723843-d70b-48f9-894b-087ff4f2b7ee

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_c4.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_toOne
import Theorems.hex_d3.hex_e2.Thm_GroundTheory_Automorphic_AutomorphicForm_quotTr_mk
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n) (g : AdelicGLn.AdelicGL K n) :
    quotTr φ g = quotTr φ 1 ∘ rightMul Γ₁ (toOne g) := by
  funext q
  obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
  rw [Function.comp_apply, rightMul_mk, quotTr_mk, quotTr_mk, Subgroup.coe_mul, mul_one,
    apply_mul_toOne hφ]
end GroundTheory.Automorphic.AutomorphicForm
