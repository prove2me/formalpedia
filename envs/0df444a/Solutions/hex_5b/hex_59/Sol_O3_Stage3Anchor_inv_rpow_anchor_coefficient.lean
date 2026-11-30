-- Prove2me | solution 1 for O3.Stage3Anchor.inv_rpow_anchor_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:10.255336+00:00
-- url     : https://prove2.me/submissions/250a76e5-84ca-439f-a2ee-be7b4dd390d2

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming

set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {q n : ℝ} (hn : 0 < n) :
    1 / n ^ (q - 1) = n⁻¹ * n ^ (2 - q) := by
  have hpow : n ^ (q - 1) * n ^ (2 - q) = n := by
    rw [← Real.rpow_add hn]
    have hexp : q - 1 + (2 - q) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hne : n ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  field_simp [hne, hn.ne']
  nlinarith
end O3.Stage3Anchor
