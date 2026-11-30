-- Prove2me | solution 1 for GlobalTheory.NormSum.mem_ratG_intG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:22:12.994469+00:00
-- url     : https://prove2.me/submissions/2549482e-bb25-41eb-b51c-dcda14cd4e13

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Theorems.hex_a4.hex_ac.Thm_GlobalTheory_NormSum_PtsMem_inc_injective
import Theorems.hex_62.hex_74.Thm_GlobalTheory_NormSum_PtsMem_unitary_of_isRat
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_NormSum_PtsMem_exists_isRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory.NormSum.PtsMem
namespace GlobalTheory.NormSum
theorem _root_.solution : ∀ (D : D7) (N : ℕ), (∀ g : GA D N, g ∈ ratG D N ↔ ∃ γ, IsRat D (g : GL (Fin N) (AE D)) γ) ∧ (∀ k : GA D N, k ∈ intG D N ↔ IntG D (k : GL (Fin N) (AE D))) ∧ (∀ γ : Matrix (Fin N) (Fin N) D.host.E, γ * (γ.map D.host.conj).transpose = 1 → ∃ g : GA D N, IsRat D (g : GL (Fin N) (AE D)) γ) ∧ (∀ (g : GA D N) γ, IsRat D (g : GL (Fin N) (AE D)) γ → γ * (γ.map D.host.conj).transpose = 1) ∧ Function.Injective (inc D) := by
  intro D N
  refine ⟨fun g => ?_, fun k => ?_, exists_isRat D, unitary_of_isRat D, inc_injective D⟩
  · have : ratG D N = ratSub D N := Subgroup.closure_eq (ratSub D N)
    rw [this]; rfl
  · have : intG D N = intSub D N := Subgroup.closure_eq (intSub D N)
    rw [this]; rfl
end GlobalTheory.NormSum
