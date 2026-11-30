-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.existsUnique_zetaIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:41:41.385361+00:00
-- url     : https://prove2.me/submissions/59b3a4b5-49cc-4f52-aa99-652e6aa2c210

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_a2.hex_f1.Thm_GroundTheory_Automorphic_GodementJacquet_X_mul_mem_zetaIdeal
import Theorems.hex_77.hex_cf.Thm_GroundTheory_Automorphic_GodementJacquet_X_inv_mul_mem_zetaIdeal
import Theorems.hex_b0.hex_1a.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denominator_zetaIdeal
import Theorems.hex_c9.hex_86.Thm_GroundTheory_Automorphic_GodementJacquet_one_mem_zetaIdeal
import Theorems.hex_10.hex_0a.Thm_GroundTheory_Automorphic_GodementJacquet_existsUnique_eq_laurent_div
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] :
    ∃! P : ℂ[X], P.eval 0 = 1 ∧ ∀ R : RatFunc ℂ, R ∈ zetaIdeal π μ ↔
      ∃ L ∈ laurentSubalgebra, R = L / algebraMap ℂ[X] (RatFunc ℂ) P := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨D, hD0, hD⟩ := exists_denominator_zetaIdeal hπ μ
  refine existsUnique_eq_laurent_div _ (fun R hR => X_mul_mem_zetaIdeal μ hR)
    (fun R hR => X_inv_mul_mem_zetaIdeal μ hR) (one_mem_zetaIdeal μ hπ.1) ⟨D, ?_, hD⟩
  intro h
  rw [h, eval_zero] at hD0
  exact zero_ne_one hD0
end GroundTheory.Automorphic.GodementJacquet
