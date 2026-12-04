-- Prove2me | solution 1 for Formalism.IndefR.Fin.disjoint_Pg_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:24:08.865571+00:00
-- url     : https://prove2.me/submissions/138011c8-c84d-4b1e-b585-f649a25909af

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
import Theorems.hex_c0.hex_cd.Thm_Formalism_IndefR_Fin_g_mem_of_div
import Theorems.hex_bb.hex_48.Thm_Formalism_IndefR_Fin_char_mem
import Theorems.hex_5e.hex_73.Thm_Formalism_IndefR_Fin_not_two_primes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Links
variable {T : Type}
namespace Formalism.IndefR.Fin
theorem _root_.solution (L : LevCh D T) {μ0 : T} (hL : L.Is μ0) (t : T) : Disjoint L.Pg (L.Q t) := by
  rw [Finset.disjoint_left]
  intro P hP hPQ
  obtain ⟨i, hi⟩ := (hL.Pg P).1 hP
  obtain ⟨⟨q, hq, hcard, -, hqg⟩, -⟩ := hL.Q_pl t P hPQ
  exact Formalism.IndefR.Fin.not_two_primes P.isPrime.ne_top (D.host.g_prime i) hq (fun h => hqg i h.symm)
    (g_mem_of_div L.C hi) (char_mem hq hcard)
end Formalism.IndefR.Fin
