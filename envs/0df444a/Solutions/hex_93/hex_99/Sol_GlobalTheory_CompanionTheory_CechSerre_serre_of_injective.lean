-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:59.203336+00:00
-- url     : https://prove2.me/submissions/b81be586-9a78-42e9-acfd-cdb7b9754629

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (𝒮 : Serre.{w} R)
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (hN : 𝒮.P N) : 𝒮.P M := by
  refine 𝒮.mid PUnit.{w + 1} M N 0 f ?_ (𝒮.zero _ inferInstance) hN
  intro x
  constructor
  · intro hx
    exact ⟨0, hf (by simpa using hx.symm) ⟩
  · rintro ⟨y, rfl⟩
    simp
end GlobalTheory.CompanionTheory.CechSerre
