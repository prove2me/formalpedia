-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.latMod_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:30:06.016853+00:00
-- url     : https://prove2.me/submissions/2bb0905e-0b41-4769-9df2-c8ecd8d16d14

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
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K] [StarRing K] [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution {M M' : Submodule (𝓞 K) V} {S S' I : Submodule K V} (hM : IsLatMod M S I)
    (hM' : IsLatMod M' S' I) : IsLatMod (M ⊔ M') (S ⊔ S') I := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨N, hN, rfl⟩, -⟩ := hM
    obtain ⟨⟨N', hN', rfl⟩, -⟩ := hM'
    exact ⟨N ⊔ N', hN.sup hN', (sup_sup_distrib_right _ _ _).symm⟩
  · rw [← hM.2, ← hM'.2, ← Submodule.span_union]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      exact add_mem (Submodule.subset_span (Or.inl ha)) (Submodule.subset_span (Or.inr hb))
    · rintro x (hx | hx)
      exacts [Submodule.mem_sup_left hx, Submodule.mem_sup_right hx]
end GlobalTheory.DegCnt.InnerIndex
