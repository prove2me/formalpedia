-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.mem_valBall_neg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:25.819313+00:00
-- url     : https://prove2.me/submissions/14f7fbb3-a68f-463f-bdbd-eb576da95b5d

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_fe.hex_e5.Thm_GroundTheory_Automorphic_GodementJacquet_mem_valBall_iff_exists
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul
import Theorems.hex_06.hex_cc.Thm_GroundTheory_LocalField_ord_pow
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer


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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {A : ℕ} {x : F} :
    x ∈ LocalField.valBall F (-(A : ℤ)) ↔ (uniformizer F : F) ^ A * x ∈ 𝒪[F] := by
  have hϖ : (uniformizer F : F) ≠ 0 := Cartan.uniformizer_ne_zero F
  have hϖA : (uniformizer F : F) ^ A ∈ LocalField.valBall F (A : ℤ) :=
    (mem_valBall_iff_exists (r := A)).2 ⟨1, one_mem _, by rw [mul_one]⟩
  constructor
  · intro hx
    have := LocalField.mul_mem_valBall hϖA hx
    rw [add_neg_cancel] at this
    exact LocalField.mem_valBall_zero_iff.1 this
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    have h0 := LocalField.mem_valBall_zero_iff.2 h
    have hne : (uniformizer F : F) ^ A * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ) hx
    rw [LocalField.mem_valBall_iff_le_ord hne, LocalField.ord_mul (pow_ne_zero _ hϖ) hx,
      LocalField.ord_pow hϖ, LocalField.ord_uniformizer (irreducible_uniformizer F)] at h0
    rw [LocalField.mem_valBall_iff_le_ord hx]
    linarith
end GroundTheory.Automorphic.GodementJacquet
