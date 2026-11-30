-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.idx_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:30:03.312148+00:00
-- url     : https://prove2.me/submissions/5789c6e7-9d00-45de-83d0-b000b8e58324

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution {A B A' B' : Submodule R W} (ρ : W → W → Prop) (hfin : idx B' A' ≠ 0)
    (hex : ∀ y ∈ B, ∃ z ∈ B', ρ y z)
    (hinj : ∀ y ∈ B, ∀ y₂ ∈ B, ∀ z z₂, ρ y z → ρ y₂ z₂ → -z + z₂ ∈ A' → -y + y₂ ∈ A) :
    idx B A ≤ idx B' A' := by
  unfold idx AddSubgroup.relIndex AddSubgroup.index at *
  haveI := Nat.finite_of_card_ne_zero hfin
  choose f hf hρ using hex
  refine Nat.card_le_card_of_injective
    (fun q => QuotientAddGroup.mk (⟨f q.out.1 q.out.2, hf _ _⟩ : B'.toAddSubgroup)) ?_
  intro q q' h
  have h1 := QuotientAddGroup.eq.1 h
  rw [← q.out_eq, ← q'.out_eq]
  exact QuotientAddGroup.eq.2 (hinj _ q.out.2 _ q'.out.2 _ _ (hρ _ _) (hρ _ _) h1)
end GlobalTheory.DegCnt.InnerIndex
