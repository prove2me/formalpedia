-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.exact_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:20.316297+00:00
-- url     : https://prove2.me/submissions/48f150db-a042-4455-a105-4cccf076cb00

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
namespace GlobalTheory.CompanionTheory.CosieveBC
theorem _root_.solution {X Y Z : Type*} [Nonempty X] [Zero Y] [Zero Z] (a : X → Y) (f : Y → Z) (ha : ∀ x, a x = 0)
    (hf0 : f 0 = 0) (h : Function.Injective f) : Function.Exact a f := by
  intro y
  constructor
  · intro hy
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x, by rw [ha, h (hy.trans hf0.symm)]⟩
  · rintro ⟨x, rfl⟩
    rw [ha, hf0]
end GlobalTheory.CompanionTheory.CosieveBC
