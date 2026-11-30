-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.comap_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:57:26.701285+00:00
-- url     : https://prove2.me/submissions/dc5b84b4-d4e1-4379-ae10-a61b8755c383

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {E' : Type*} [Fintype E'] (g : E' → E) (hg : Function.Injective g) (e : E') :
    (P.comap g hg).b e = P.b (g e) :=
  rfl
end Nikodym.LowerBound.PrivateFamily
