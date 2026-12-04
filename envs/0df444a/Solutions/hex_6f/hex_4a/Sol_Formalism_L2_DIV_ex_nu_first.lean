-- Prove2me | solution 1 for Formalism.L2.DIV.ex_nu_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:30.764796+00:00
-- url     : https://prove2.me/submissions/c3862b0b-9336-4685-ae15-4374bf514a99

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_cb.hex_ca.Thm_Formalism_L2_DIV_example_rank_first
import Theorems.hex_97.hex_80.Thm_Formalism_L2_DIV_example_rank_second
import Theorems.hex_c4.hex_09.Thm_Formalism_L2_DIV_example_exponent_first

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
open Formalism.MainNotions.G
namespace Formalism.L2.DIV
theorem _root_.solution (δ : Code numEx) (z : RPl numEx.R) : numEx.nu δ 1 z 0 = 141 := by
  have h : (0 : ℕ) < numEx.R.k := by show 0 < 8; norm_num
  have h' : ¬ (1 ≤ (⟨0, h⟩ : Fin numEx.R.k).1 ∧ (⟨0, h⟩ : Fin numEx.R.k).1 + 1 < numEx.R.k) := by
    rintro ⟨a, -⟩; exact absurd a (by norm_num)
  unfold NumDatum.nu NumDatum.srcPar NumDatum.uW
  rw [dif_pos h, dif_neg h', example_exponent_first]
  have e1 : (numEx.hc z).u ⟨0, h⟩ = 113 / 2 := rfl
  rw [e1, example_rank_first, example_rank_second]
  norm_num
end Formalism.L2.DIV
