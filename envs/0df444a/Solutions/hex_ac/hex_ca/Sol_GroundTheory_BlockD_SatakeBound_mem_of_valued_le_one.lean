-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.mem_of_valued_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:52.313362+00:00
-- url     : https://prove2.me/submissions/c07d19e8-7c30-40de-84b2-aeb144ccbbd3

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn IsDedekindDomain NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa
  Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution {x : w.adicCompletion K} (hx : Valued.v x ≤ 1) :
    x ∈ 𝒪[w.adicCompletion K] :=
  (GroundTheory.Global.mem_valuationInteger_iff w x).2
    ((HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 K) K w).2 hx)
end GroundTheory.BlockD.SatakeBound
