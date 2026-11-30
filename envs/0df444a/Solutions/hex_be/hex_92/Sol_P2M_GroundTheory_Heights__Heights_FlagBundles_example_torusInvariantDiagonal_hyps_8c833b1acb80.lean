-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_example_torusInvariantDiagonal_hyps_8c833b1acb80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:29:31.74569+00:00
-- url     : https://prove2.me/submissions/0a4128fa-5ee2-4ea0-a3b8-ebd4dd2d0178

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution :
    DirectSum.IsInternal exampleLine ∧ (∀ i, Module.finrank ℂ (exampleLine i) = 1) ∧
    Function.Injective exampleChar ∧
    (∀ i, ∀ v ∈ exampleLine i, ∀ t : Circle, exampleRep t v = ((exampleChar i t : Circle) : ℂ) • v) ∧
    (∀ x y, exampleForm y x = conj (exampleForm x y)) ∧
    (∀ t x y, exampleForm (exampleRep t x) (exampleRep t y) = exampleForm x y) := by
  refine ⟨?_, fun i => finrank_span_singleton ((Pi.basisFun ℂ (Fin 2)).ne_zero i), ?_, ?_, ?_, ?_⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Pi.basisFun ℂ (Fin 2)).linearIndependent.iSupIndep_span_singleton ?_
    show ⨆ i, ℂ ∙ Pi.basisFun ℂ (Fin 2) i = ⊤
    rw [← Submodule.span_range_eq_iSup, Module.Basis.span_eq]
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have := DFunLike.congr_fun h (Circle.exp Real.pi)
      have h2 := congrArg (fun z : Circle => (z : ℂ)) this
      simp [exampleChar, Circle.coe_exp] at h2
      norm_num at h2
    · have := DFunLike.congr_fun h (Circle.exp Real.pi)
      have h2 := congrArg (fun z : Circle => (z : ℂ)) this
      simp [exampleChar, Circle.coe_exp] at h2
      norm_num at h2
    · rfl
  · intro i v hv t
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    ext j
    simp [exampleRep, Pi.single_apply]
    split_ifs with hj
    · subst hj; ring
    · simp
  · intro x y
    simp [exampleForm, mul_comm]
  · intro t x y
    have hc : ∀ z : Circle, conj (z : ℂ) * z = 1 := fun z => by
      rw [Complex.conj_mul', Circle.norm_coe]; simp
    simp only [exampleForm, exampleRep, LinearMap.mk₂'ₛₗ_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (conj (x i) * y i) * hc (exampleChar i t)
end GroundTheory.Heights₂.Heights.FlagBundles
