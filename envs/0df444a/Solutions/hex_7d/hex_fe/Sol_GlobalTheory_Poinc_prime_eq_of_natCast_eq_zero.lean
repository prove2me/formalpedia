-- Prove2me | solution 1 for GlobalTheory.Poinc.prime_eq_of_natCast_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:23:09.152559+00:00
-- url     : https://prove2.me/submissions/9b96e199-b478-4abc-afdf-eae227648cd3

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_a3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBirationalModelSemiAbelianAmpleFrames
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc
theorem _root_.solution {K : Type*} [Field K] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : (p : K) = 0) (h2 : (q : K) = 0) : p = q := by
  have hne : ringChar K ≠ 1 := CharP.ringChar_ne_one
  rcases (Nat.dvd_prime hp).mp (ringChar.dvd h1) with h | h
  · exact absurd h hne
  rcases (Nat.dvd_prime hq).mp (ringChar.dvd h2) with h' | h'
  · exact absurd h' hne
  omega
