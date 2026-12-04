-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.apDiag_rowLens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:30.5303+00:00
-- url     : https://prove2.me/submissions/37a94606-bf3e-433c-a9ba-5db8dab8cdc3

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_0b.hex_fb.Thm_Formalism_L2_DIV_NumDatum_aPlus_ge_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ N.R.m) (z : RPl N.R) :
    ((N.apDiag j z).rowLens : Multiset ℕ) = N.apRows j z := by
  have hpos : ∀ x ∈ ((List.range (N.R.sigW j).1).map (N.apN j z)).insertionSort (· ≥ ·), 0 < x := by
    intro x hx
    rw [(List.perm_insertionSort _ _).mem_iff, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    unfold apN
    rw [Int.lt_toNat]
    have h3 := N.aPlus_ge_one j h1 h2 z i hi
    have h4 : (1 : ℤ) ≤ ⌊N.aPlus j z i⌋ := Int.le_floor.2 (by exact_mod_cast h3)
    push_cast
    omega
  unfold apDiag apRows
  rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  exact Multiset.coe_eq_coe.2 (List.perm_insertionSort _ _)
end Formalism.L2.DIV.NumDatum
