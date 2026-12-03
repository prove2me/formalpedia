-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.lenAt_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:03.544879+00:00
-- url     : https://prove2.me/submissions/2460e488-72ef-4165-887a-eb2111616dfe

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_7a.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_locLen_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec.Len
theorem _root_.solution (w : slopeLatticeData.FinPl K) (A B C : Submodule (𝓞 K) V) (hCB : C ≤ B) (hBA : B ≤ A) :
    slopeLatticeData.lenAt w A C = slopeLatticeData.lenAt w B C + slopeLatticeData.lenAt w A B := by
  have := w.2.isPrime
  exact locLen_tower w.1 A B C hCB hBA
end Formalism.L2.GlobalTheoryTheory.FamRec.Len
