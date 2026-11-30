-- Prove2me | solution 1 for GlobalTheory.NormSum.KernelAt.Cmb.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:18:28.629056+00:00
-- url     : https://prove2.me/submissions/099ac864-1e8a-4116-86a1-58e19b6da37e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates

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
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt
variable {D : D7} {T : Tor D} {N N' : ℕ} {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {B : AddSubgroup (VC D N N')}
  {F₀ : VC D N N' → ℂ} {n : ℕ}
namespace GlobalTheory.NormSum.KernelAt
namespace Cmb
theorem _root_.solution {C : ℝ} {κ : Type} [Fintype κ] {G : κ → VC D N N' → ℂ} (hG : ∀ k, Cmb D T lam B F₀ n C (G k)) :
    Cmb D T lam B F₀ n C (fun z => ∑ k, G k z) := by
  choose ι inst r s hs hr hG using hG
  refine ⟨Σ k, ι k, inferInstance, fun i => r i.1 i.2, fun i => s i.1 i.2, fun i => hs _ _, fun i => hr _ _, ?_⟩
  funext z
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hG k]
end Cmb
end GlobalTheory.NormSum.KernelAt
