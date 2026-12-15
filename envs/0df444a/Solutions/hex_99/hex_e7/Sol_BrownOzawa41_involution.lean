-- Prove2me | solution 1 for BrownOzawa41.involution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.159605+00:00
-- url     : https://prove2.me/submissions/fb985aff-c5bb-447a-b9be-ddc1d53da5c9

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x : SkewMonoidAlgebra A G) : adj (adj x) = x := by
  ext g
  simp [hs]
