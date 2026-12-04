-- Prove2me | solution 1 for GlobalTheory.Mass.CyclicGenus.Cyc.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:43:04.49315+00:00
-- url     : https://prove2.me/submissions/f2c2d43d-c19b-486e-a271-98768a0489ef

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.CyclicGenus
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace GlobalTheory.Mass.CyclicGenus
namespace Cyc
theorem _root_.solution {A B : Submodule R W} {I : Ideal R} (h : Cyc A B I) {r : R} (hr : r ∈ I)
    {y : W} (hy : y ∈ A) : r • y ∈ B := by
  obtain ⟨x, -, h1, h2⟩ := h
  obtain ⟨a, ha⟩ := h1 y hy
  have : r • y = r • (y - a • x) + a • (r • x) := by rw [smul_sub, smul_comm a r x]; abel
  rw [this]
  exact B.add_mem (B.smul_mem r ha) (B.smul_mem a ((h2 r).2 hr))
end Cyc
end GlobalTheory.Mass.CyclicGenus
