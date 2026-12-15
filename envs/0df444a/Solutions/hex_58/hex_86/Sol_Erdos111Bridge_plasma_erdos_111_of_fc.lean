-- Prove2me | solution 1 for Erdos111Bridge.plasma_erdos_111_of_fc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:04:58.497501+00:00
-- url     : https://prove2.me/submissions/e49d786c-ffca-4ee4-be32-cad256f4df2b

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge
import Theorems.hex_68.hex_b7.Thm_Plasma_chromaticCardinal_eq
import Theorems.hex_d0.hex_9f.Thm_Erdos111Bridge_hG_le_h
import Theorems.hex_92.hex_a8.Thm_Erdos111Bridge_h_le_hG

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

/-- **The two `h`-functions agree for every `n ≥ 1`.** -/
theorem h_eq_hG {V : Type*} (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n = hG G n :=
  le_antisymm (h_le_hG G n hn) (hG_le_h G n hn)

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
theorem solution (hF : FC.Erdos111Statement) : Plasma.Erdos111Statement := by
  intro V G hG1
  have hF' := hF V G (by rw [← Plasma.chromaticCardinal_eq]; exact hG1)
  refine hF'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h_eq_hG G n hn]
