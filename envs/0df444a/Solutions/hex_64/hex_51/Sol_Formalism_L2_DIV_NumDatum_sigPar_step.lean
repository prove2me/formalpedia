-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.sigPar_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:31.871137+00:00
-- url     : https://prove2.me/submissions/9786b1a6-68e1-4eb0-859b-9b00077fe923

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas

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
theorem _root_.solution (z : RPl N.R) (i : ℕ) (hi : i + 1 < N.R.k - 1 + N.R.m) :
    N.sigPar z (i + 1) + 1 ≤ N.sigPar z i := by
  have hk := N.R.m_add_three_le_k
  have ht : (0 : ℚ) ≤ N.R.t := Nat.cast_nonneg _
  unfold NumDatum.sigPar
  by_cases h1 : i + 1 < N.R.k - 1
  ·
    have h0 : i < N.R.k - 1 := by omega
    rw [dif_pos h1, dif_pos h0]
    have a1 : (N.hc z).v ⟨i + 1, h1⟩ < (N.hc z).u ⟨i + 1, by omega⟩ := (N.hc z).u_gt_v ⟨i + 1, h1⟩
    have a2 : (N.hc z).u ⟨i + 1, by omega⟩ < (N.hc z).v ⟨i, h0⟩ := (N.hc z).v_gt_u ⟨i, h0⟩
    obtain ⟨x, hx⟩ := (N.hc z).v_int ⟨i + 1, h1⟩
    obtain ⟨y, hy⟩ := (N.hc z).v_int ⟨i, h0⟩
    rw [hx] at a1 ⊢
    rw [hy] at a2 ⊢
    have hxy : x < y := by exact_mod_cast a1.trans a2
    have := Int.add_one_le_iff.mpr hxy
    exact_mod_cast this
  · by_cases h0 : i < N.R.k - 1
    ·
      rw [dif_neg h1, dif_pos h0, dif_pos (show i + 1 - (N.R.k - 1) < N.R.m by omega)]
      have hb0 : (N.hc z).b ⟨i + 1 - (N.R.k - 1), by omega⟩ = (N.hc z).b ⟨0, by omega⟩ :=
        congrArg (N.hc z).b (Fin.ext (show i + 1 - (N.R.k - 1) = 0 by omega))
      have a1 : -(N.hc z).b ⟨0, by omega⟩ < (N.hc z).u ⟨N.R.k - 1, by omega⟩ :=
        (N.hc z).u_last_gt (by omega) (by omega)
      have hu : (N.hc z).u ⟨N.R.k - 1, by omega⟩ = (N.hc z).u ⟨i + 1, by omega⟩ :=
        congrArg (N.hc z).u (Fin.ext (show N.R.k - 1 = i + 1 by omega))
      have a2 : (N.hc z).u ⟨i + 1, by omega⟩ < (N.hc z).v ⟨i, h0⟩ := (N.hc z).v_gt_u ⟨i, h0⟩
      obtain ⟨x, hx⟩ := (N.hc z).b_int ⟨0, by omega⟩
      obtain ⟨y, hy⟩ := (N.hc z).v_int ⟨i, h0⟩
      rw [hu, hx] at a1
      rw [hy] at a2
      rw [hb0, hx, hy]
      have hxy : -x < y := by exact_mod_cast a1.trans a2
      have := Int.add_one_le_iff.mpr hxy
      push_cast
      exact_mod_cast this
    ·
      have hl : i - (N.R.k - 1) < N.R.m := by omega
      rw [dif_neg h1, dif_neg h0, dif_pos (show i + 1 - (N.R.k - 1) < N.R.m by omega), dif_pos hl]
      have g1 := (N.hc z).gap_be ⟨i - (N.R.k - 1), hl⟩
      have g2 : ((N.R.t : ℚ) + 3) / 2 ≤ (N.hc z).b ⟨i - (N.R.k - 1) + 1, by omega⟩ -
          (N.hc z).e ⟨i - (N.R.k - 1), hl⟩ :=
        (N.hc z).gap_eb ⟨i - (N.R.k - 1), hl⟩ (by show i - (N.R.k - 1) + 1 < N.R.m; omega)
      have hb : (N.hc z).b ⟨i - (N.R.k - 1) + 1, by omega⟩ = (N.hc z).b ⟨i + 1 - (N.R.k - 1), by omega⟩ :=
        congrArg (N.hc z).b (Fin.ext (show i - (N.R.k - 1) + 1 = i + 1 - (N.R.k - 1) by omega))
      rw [hb] at g2
      linarith
end Formalism.L2.DIV.NumDatum
