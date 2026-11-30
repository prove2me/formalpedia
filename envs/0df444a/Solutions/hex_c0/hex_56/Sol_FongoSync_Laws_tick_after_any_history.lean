-- Prove2me | solution 1 for FongoSync.Laws.tick_after_any_history
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:07:55.599182+00:00
-- url     : https://prove2.me/submissions/bc76eaaf-e839-498e-8c97-98b80faadecf

import Definitions.hex_a9.hex_5b.Def_FongoSync_Examples
import Definitions.hex_ae.hex_71.Def_FongoSync_Model
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Definitions.hex_d4.hex_17.Def_FongoSync_Laws
import Theorems.hex_ce.hex_5d.Thm_FongoSync_Clock_tick_after_any_history


set_option autoImplicit false
open FongoSync FongoSync.Laws
open FongoSync
namespace FongoSync.Laws
theorem _root_.solution (c : Clock) (events : List Event) (wall : Nat) :
    c.last < ((c.run events).1.tick wall).1 ∧
      ∀ r ∈ (c.run events).2, r < ((c.run events).1.tick wall).1 :=
  c.tick_after_any_history events wall
end FongoSync.Laws
