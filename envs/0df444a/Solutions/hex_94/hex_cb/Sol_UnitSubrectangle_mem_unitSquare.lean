-- Prove2me | solution 1 for UnitSubrectangle.mem_unitSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:44.205933+00:00
-- url     : https://prove2.me/submissions/31e244ed-b9bd-4d24-8831-0af8e4e8360d

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Theorems.hex_d5.hex_63.Thm_Fraction_eq_one
import Theorems.hex_df.hex_b9.Thm_Fraction_eq_zero


set_option autoImplicit true
universe u
open scoped unitInterval
open UnitSubrectangle
open Set
namespace UnitSubrectangle
theorem _root_.solution (t : I × I) : t ∈ UnitSubrectangle zero_lt_one zero_lt_one := by
  unfold UnitSubrectangle
  rw [Fraction.eq_zero, Fraction.eq_one]
  exact ⟨⟨t.1.2.1, t.1.2.2⟩, ⟨t.2.2.1, t.2.2.2⟩⟩
end UnitSubrectangle
