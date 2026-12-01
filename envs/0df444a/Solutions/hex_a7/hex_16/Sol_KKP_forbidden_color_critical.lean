-- Prove2me | solution 1 for KKP.forbidden_color_critical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:10.469187+00:00
-- url     : https://prove2.me/submissions/d2c7155c-9002-4de1-9fe1-b6a05826f281

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Theorems.hex_c6.hex_dc.Thm_KKP_forbidden_chromaticNumber

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution :
    ∃ i j : Fin 5, forbiddenGraph.Adj i j ∧
      (forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < forbiddenGraph.chromaticNumber := by
  refine ⟨0, 1, by decide, ?_⟩
  rw [forbidden_chromaticNumber]
  exact lt_of_le_of_lt
    (SimpleGraph.Colorable.chromaticNumber_le ⟨forbiddenDeletedColoring⟩) (by norm_num)
end KKP
