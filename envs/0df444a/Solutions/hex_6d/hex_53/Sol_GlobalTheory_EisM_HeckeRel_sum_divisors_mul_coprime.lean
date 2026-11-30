-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.sum_divisors_mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:42.329901+00:00
-- url     : https://prove2.me/submissions/b9241f55-42c3-47b2-b80f-0b6d4d1a8171

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution {A B : ℕ} (hAB : A.Coprime B) (F : ℕ → ℂ) :
    ∑ x ∈ (A * B).divisors, F x = ∑ x ∈ A.divisors, ∑ y ∈ B.divisors, F (x * y) := by
  rw [Nat.Coprime.divisors_mul hAB, Finset.sum_map]
  exact (Finset.sum_attach _ (fun q : ℕ × ℕ => F (q.1 * q.2))).trans (Finset.sum_product _ _ _)
end GlobalTheory.EisM.HeckeRel
