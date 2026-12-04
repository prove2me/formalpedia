-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:44.822048+00:00
-- url     : https://prove2.me/submissions/83e95d09-1307-49f3-8e29-c7df2c2a11ef

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (J : Ideal ℤ) [hJ : J.IsPrime] (h0 : J ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ J = Ideal.span {(p : ℤ)} := by
  have h := Int.ideal_span_absNorm_eq_self J
  refine ⟨Ideal.absNorm J, ?_, h.symm⟩
  have hne : ((Ideal.absNorm J : ℕ) : ℤ) ≠ 0 := by
    intro h'
    rw [h', Ideal.span_singleton_eq_bot.2 rfl] at h
    exact h0 h.symm
  rw [← h] at hJ
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime hne).1 hJ)
end GroundTheory.ProfCoh.CyclotomicLayer
