-- Prove2me | solution 1 for UpperTheory.exists_lift_free_to_middle_of_shortExact_acy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:10:57.741692+00:00
-- url     : https://prove2.me/submissions/9b0604db-5f6e-4e57-9d54-fa46b3ce96b8

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_ed.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveClHypercohomologySingletonZero
import Definitions.hex_b4.hex_ff.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HypercohomologyPostClEqClComp
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToMiddleOfShortExactAcy
import Theorems.hex_a5.hex_b9.Thm_GlobalTheory_T_etaleCohomology_coefficient_longExactSequence
import Theorems.hex_76.hex_66.Thm_UpperTheory_bijective_cl_hypercohomology_singleton_zero
import Theorems.hex_93.hex_76.Thm_UpperTheory_hypercohomology_post_cl_eq_cl_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
namespace UpperTheory
theorem _root_.solution :
    ∀ (Q : Scheme.{0} → Prop) (S : ShortComplex (Shv ℤ)), S.ShortExact → Acy Q S.X₁ → ∀ P : PSh, Supp Q P → ∀ f : (free ℤ).obj P ⟶ S.X₃, ∃ h : (free ℤ).obj P ⟶ S.X₂, h ≫ S.g = f := by
  intro Q S hS hA P hP f
  obtain ⟨z, hz⟩ := GlobalTheory.T.etaleCohomology_coefficient_longExactSequence ℤ S hS
  have e := (hz (sgl ((free ℤ).obj P)) 0).2.1
  have hsub := hA P hP (0 + 1) (by norm_num)
  have h0 : HK.ext ℤ (sgl ((free ℤ).obj P)) z 0 (0 + 1) rfl (cl f) = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (e (cl f)).1 h0
  obtain ⟨h, rfl⟩ := (UpperTheory.bijective_cl_hypercohomology_singleton_zero _ _).2 y
  refine ⟨h, (UpperTheory.bijective_cl_hypercohomology_singleton_zero _ _).1 ?_⟩
  rw [← UpperTheory.hypercohomology_post_cl_eq_cl_comp]
  exact hy
end UpperTheory
