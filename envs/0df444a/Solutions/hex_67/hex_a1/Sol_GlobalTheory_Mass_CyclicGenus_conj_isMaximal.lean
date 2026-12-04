-- Prove2me | solution 1 for GlobalTheory.Mass.CyclicGenus.conj_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:02.964294+00:00
-- url     : https://prove2.me/submissions/62909a76-ca4f-4589-bbc2-0c5b175689ea

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Theorems.hex_c5.hex_59.Thm_GlobalTheory_Mass_CyclicGenus_cj_cj
import Theorems.hex_41.hex_8e.Thm_Formalism_HermitianLatticesTheory_locBasic_conj_eq
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_Mass_Hyperplane_cj_cj
import Theorems.hex_4e.hex_56.Thm_GlobalTheory_Mass_SplitOver_cj_cj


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
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsMaximal) : (conjIdeal (K := K) P).IsMaximal := by
  rw [locBasic_conj_eq genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range]
  exact Ideal.comap_isMaximal_of_surjective _ (Function.Involutive.surjective cj_cj)
end GlobalTheory.Mass.CyclicGenus
