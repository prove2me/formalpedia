-- Prove2me | solution 1 for GlobalTheory.CharValCompare.standard_rank_one_lattice_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:13.627363+00:00
-- url     : https://prove2.me/submissions/a3869ebc-252a-479b-87a5-ab166d5979a3

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_f0.hex_fe.Thm_GlobalTheory_CharValCompare_mem_localization_rank_one_lattice
import Theorems.hex_4e.hex_be.Thm_GlobalTheory_CharValCompare_mem_localization_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.CharValCompare
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {I : Submodule (𝓞 E) E}
    (h : localization₂ P.asIdeal I = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) : localization₂ P.asIdeal (lat1 I) = stdAt E 1 P := by
  ext x
  rw [mem_localization_rank_one_lattice, h, stdAt, mem_localization_standardLattice, Fin.forall_fin_one, mem_localization_one]
end GlobalTheory.CharValCompare
