-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.lattice_N_prime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:52:28.694217+00:00
-- url     : https://prove2.me/submissions/f9238dee-f3db-45ce-bf21-4fac4fa23ce2

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_84.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealPow_sgZ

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
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : NprimeEq := by
  intro D L m A hdef u
  rw [hdef u]
  show slopeLatticeData.modLat (sgZ L u) (L.NuLat u) = _
  unfold slopeLatticeData.modLat HermitianLatticesTheory.idealSmul
  rw [idealPow_sgZ]
  rfl
end Formalism.L2.GlobalTheoryTheory.FamRec
