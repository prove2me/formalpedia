-- Prove2me | solution 2 for GlobalTheory.Mass.CyclicGenus.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:41.621367+00:00
-- url     : https://prove2.me/submissions/1cca8986-0b6d-4ed4-8e87-4c623810f5ff

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Theorems.hex_c5.hex_59.Thm_GlobalTheory_Mass_CyclicGenus_cj_cj
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mass_CyclicGenus_mem_conj
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_Mass_Hyperplane_cj_cj
import Theorems.hex_4e.hex_56.Thm_GlobalTheory_Mass_SplitOver_cj_cj
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_Mass_SplitOver_mem_conj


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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mass.CyclicGenus
theorem _root_.solution (P : Ideal (𝓞 K)) : conjIdeal (K := K) (conjIdeal (K := K) P) = P := by
  ext r
  rw [mem_conj, mem_conj, cj_cj]
end GlobalTheory.Mass.CyclicGenus
