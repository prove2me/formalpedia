-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.second_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:48.867732+00:00
-- url     : https://prove2.me/submissions/08274c31-f318-4d6f-9cee-3739837ae79f

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B) :
    2873744161801659 / 10 ^ 15 < B ∧ B < 2873744161801662 / 10 ^ 15 := by
  exact ⟨h.2.2.1, h.2.2.2.1⟩
end IsEndpointPair
end Besicovitch
