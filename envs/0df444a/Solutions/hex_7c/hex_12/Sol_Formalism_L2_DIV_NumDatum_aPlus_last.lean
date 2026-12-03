-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aPlus_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:49:10.478161+00:00
-- url     : https://prove2.me/submissions/dbe3530b-3d12-46d7-8b78-4c933e727c76

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_3d.hex_3e.Thm_Formalism_L2_DIV_NumDatum_sigW_fst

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
    1 ≤ N.aPlus j z ((N.R.sigW j).1 - 1) := by
  have hk := N.R.m_add_three_le_k
  have hi : (N.R.sigW j).1 - 1 = N.R.k - 1 + (j - 1) := by rw [N.sigW_fst]; omega
  have hnV : (N.R.nV : ℚ) = N.R.k + N.R.m - 1 + N.R.t := by
    unfold Formalism.BasicNotions.Ranks.nV Formalism.BasicNotions.Ranks.r
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ N.R.k + N.R.m by omega)]
    push_cast
    ring
  have hic : ((N.R.k - 1 + (j - 1) : ℕ) : ℚ) = N.R.k + j - 2 := by
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ N.R.k by omega), Nat.cast_sub h1]
    push_cast
    ring
  have hjm : j - 1 < N.R.m := by omega
  have hs : N.sigPar z (N.R.k - 1 + (j - 1)) = -(N.hc z).b ⟨j - 1, hjm⟩ := by
    unfold NumDatum.sigPar
    rw [dif_neg (show ¬ (N.R.k - 1 + (j - 1) < N.R.k - 1) by omega),
      dif_pos (show N.R.k - 1 + (j - 1) - (N.R.k - 1) < N.R.m by omega)]
    exact congrArg (fun x => -(N.hc z).b x) (Fin.ext (show N.R.k - 1 + (j - 1) - (N.R.k - 1) = j - 1 by omega))
  have he : N.eQ j z = (N.hc z).e ⟨j - 1, hjm⟩ := by
    unfold NumDatum.eQ
    rw [dif_pos ⟨h1, h2⟩]
  have g := (N.hc z).gap_be ⟨j - 1, hjm⟩
  unfold NumDatum.aPlus
  rw [hi, hs, he, hnV, hic]
  linarith
end Formalism.L2.DIV.NumDatum
