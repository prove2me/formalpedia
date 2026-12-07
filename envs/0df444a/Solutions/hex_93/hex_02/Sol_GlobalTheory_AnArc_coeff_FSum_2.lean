-- Prove2me | solution 2 for GlobalTheory.AnArc.coeff_FSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:58.5023+00:00
-- url     : https://prove2.me/submissions/f96a4526-9c04-4b03-aae1-ab2ec8a0b6d2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
attribute [instance] AnArc.acg AnArc.free AnArc.fin AnArc.mod AnArc.discrete
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
theorem solution (j : ℕ) [NeZero j] (α : A.X) (th : (Fin A.gB → ℂ) → ℂ) (v : A.V) (n : ℤ) :
    (A.FSum j α th v).coeff n = ∑ μ ∈ A.level j α n, A.term j α th μ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
