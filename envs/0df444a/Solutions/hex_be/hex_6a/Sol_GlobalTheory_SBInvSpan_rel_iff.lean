-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:11.210297+00:00
-- url     : https://prove2.me/submissions/d3b9ef85-fad0-41f6-a45e-3954d6f2ea47

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [DecidableEq m]
variable [Fintype p]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t c : k} (ht : t ≠ 0) {X : Matrix m p k} {h : Matrix p p k}
    (hh : ∀ Y : Matrix m p k, (∃ (A : Matrix m m k) (B : Matrix m p k), (∀ i j, A i j ∈ 𝒪[k]) ∧
      (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔ ∀ i j, (Y * h) i j ∈ 𝒪[k]) (Y : Matrix m p k) :
    Rel t c X Y ↔ ∀ i j, (t⁻¹ • (Y * h - X * h)) i j ∈ 𝒪[k] := by
  rw [← Matrix.sub_mul, ← Matrix.smul_mul, ← hh]
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ⟨A, B, hA, hB, by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
  · rintro ⟨A, B, hA, hB, e⟩
    exact ⟨A, B, hA, hB, by rw [← e, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]⟩
end GlobalTheory.SBInvSpan
