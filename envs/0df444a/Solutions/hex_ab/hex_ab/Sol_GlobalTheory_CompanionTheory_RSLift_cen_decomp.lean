-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.cen_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:42.081623+00:00
-- url     : https://prove2.me/submissions/6985bf8a-b282-46ae-92f8-6d8e0331de92

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_11.hex_69.Thm_GlobalTheory_CompanionTheory_RSLift_hecke_pos
import Theorems.hex_67.hex_26.Thm_GlobalTheory_CompanionTheory_RSLift_central_diagonal_commute
import Theorems.hex_53.hex_f2.Thm_GlobalTheory_CompanionTheory_RSLift_scalar_diagonal_mul
import Theorems.hex_a3.hex_91.Thm_GlobalTheory_CompanionTheory_RSLift_diagonal_embedding_scalar_diagonal
import Theorems.hex_4d.hex_4e.Thm_GlobalTheory_CompanionTheory_RSLift_scalar_diagonal_archimedean_finite_split
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_27.hex_9e.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup_iff_toFinite_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (z : Jd) : ∃ (a : ℚˣ) (t : ℝ) (ht : (t : ℂ) ≠ 0) (d : 𝔸fˣ), 0 < t ∧ d ∈ IdeleGroup.finiteLevel 0 ∧
    (∀ c : HeckeCharacter ℚ, IsOfFinOrder c → c.toIdele z = c.toIdele (IdeleGroup.ofFinite d)) ∧
    ∀ g : G2, dg2 z z * g = diagonal ℚ 2 (dg2 a a) * g * realEmb (kGL (t : ℂ) ht) * finEmb ℚ 2 (dg2 d d) := by
  have hz : z ∈ RationalIdeles.positiveSubgroup ⊔ (IdeleGroup.diagonal ℚ).range := by
    rw [RationalIdeles.positiveSubgroup_sup_diagonal_range]
    exact Subgroup.mem_top z
  obtain ⟨p, hp, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hz
  obtain ⟨hp1, hp2⟩ := RationalIdeles.mem_positiveSubgroup.1 hp
  have ht : (((RationalIdeles.realPart p : ℝˣ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp2.ne'
  refine ⟨a, _, ht, IdeleGroup.toFinite ℚ p, hp2,
    (IdeleGroup.mem_standardOpenSubgroup_iff_toFinite_mem p).1 hp1, fun c hc => ?_, fun g => ?_⟩
  · have hdec : p = ofInf (IdeleGroup.toInfinite ℚ p) * IdeleGroup.ofFinite (IdeleGroup.toFinite ℚ p) := by
      apply (IdeleGroup.prodEquiv ℚ).injective
      have a1 : ∀ x, IdeleGroup.prodEquiv ℚ (ofInf x) = (x, 1) := fun x =>
        (IdeleGroup.prodEquiv ℚ).apply_symm_apply _
      have a2 : ∀ y, IdeleGroup.prodEquiv ℚ (IdeleGroup.ofFinite y) = (1, y) := fun y =>
        (IdeleGroup.prodEquiv ℚ).apply_symm_apply _
      rw [map_mul, a1, a2, Prod.mk_mul_mk, mul_one, one_mul]
      rfl
    have h1 := hecke_pos hc (IdeleGroup.toInfinite ℚ p) hp2
    rw [map_mul, HeckeCharacter.toIdele_diagonal, mul_one]
    conv_lhs => rw [hdec]
    rw [map_mul, h1, one_mul]
  · rw [scalar_diagonal_mul, diagonal_embedding_scalar_diagonal, mul_assoc (_ * _) _ _, ← scalar_diagonal_archimedean_finite_split p hp2.ne', ← central_diagonal_commute, mul_assoc,
      central_diagonal_commute p g, ← mul_assoc]
end GlobalTheory.CompanionTheory.RSLift
