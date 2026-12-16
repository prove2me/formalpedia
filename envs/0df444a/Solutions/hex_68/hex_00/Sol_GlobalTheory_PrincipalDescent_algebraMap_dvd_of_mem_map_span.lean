-- Prove2me | solution 1 for GlobalTheory.PrincipalDescent.algebraMap_dvd_of_mem_map_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:22.953494+00:00
-- url     : https://prove2.me/submissions/9125dc9e-b133-4140-a30b-10560990cc9d

import Mathlib
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_f1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatPrincipalHeightOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincipalDescent
namespace GlobalTheory.PrincipalDescent
theorem _root_.solution {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime]
    {x y : R} (hx : algebraMap R (Localization.AtPrime P) x ∈
      (Ideal.span {y}).map (algebraMap R (Localization.AtPrime P))) :
    algebraMap R (Localization.AtPrime P) y ∣ algebraMap R (Localization.AtPrime P) x := by
  rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hx
end GlobalTheory.PrincipalDescent
