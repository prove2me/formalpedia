-- Prove2me | solution 1 for H11K.validS_of_B
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:03:29.162988+00:00
-- url     : https://prove2.me/submissions/536eb790-3d8e-4728-8a3e-1d066e83a928

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_59.hex_e4.Def_ArdaRH65K_Turing121_Arb4_Edge
import Definitions.hex_bd.hex_dd.Def_ArdaRH65K_Turing121_Arb4_Gamma
import Definitions.hex_85.hex_66.Def_ArdaRH65K_Turing121_Arb4_Line
import Definitions.hex_62.hex_91.Def_ArdaRH65K_Turing121_Arb4_Q
import Definitions.hex_4e.hex_f7.Def_ArdaRH65K_Turing121_Arb4_Seg
import Definitions.hex_c0.hex_59.Def_ArdaRH65K_Turing121_Arb4_Side
import Definitions.hex_a6.hex_98.Def_ArdaRH65K_Turing121_Arb4_Slab
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_35.hex_e0.Def_ArdaRH65K_Turing121_ArgChangeGlue
import Definitions.hex_34.hex_8b.Def_ArdaRH65K_Turing121_ArgGammaR
import Definitions.hex_43.hex_d5.Def_ArdaRH65K_Turing121_ArgHoriz
import Definitions.hex_9b.hex_8b.Def_ArdaRH65K_Turing121_ArgZetaTwo
import Definitions.hex_56.hex_78.Def_ArdaRH65K_Turing121_BandGlue
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_30.hex_c6.Def_ArdaRH65K_Turing121_EMZetaOfflineCheck
import Definitions.hex_48.hex_41.Def_ArdaRH65K_Turing121_EMZetaOfflineCore
import Definitions.hex_3e.hex_28.Def_ArdaRH65K_Turing121_EMZetaOfflineEval
import Definitions.hex_d7.hex_f2.Def_ArdaRH65K_Turing121_EMZetaOfflineSlab
import Definitions.hex_20.hex_cf.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabCheck
import Definitions.hex_dc.hex_2b.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabClear
import Definitions.hex_7a.hex_58.Def_ArdaRH65K_Turing121_EMZetaOfflineSound
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_61.hex_33.Def_ArdaRH65K_Turing121_EdgeClearGlue
import Definitions.hex_11.hex_2a.Def_ArdaRH65K_Turing121_H1000Line
import Definitions.hex_dd.hex_36.Def_ArdaRH65K_Turing121_H1000Octant
import Definitions.hex_d4.hex_97.Def_ArdaRH65K_Turing121_H1000Phase
import Definitions.hex_55.hex_2a.Def_ArdaRH65K_Turing121_H1000Point
import Definitions.hex_53.hex_f3.Def_ArdaRH65K_Turing121_H11K_Turing
import Definitions.hex_31.hex_97.Def_ArdaRH65K_Turing121_HeightFloorCheck
import Definitions.hex_47.hex_ff.Def_ArdaRH65K_Turing121_KernelGammaEnvelope
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_e7.hex_43.Def_ArdaRH65K_Turing121_RHInBoxAnalytic
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Definitions.hex_04.hex_96.Def_ArdaRH65K_Turing121_TuringBand
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Mathlib
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.IntervalCases
import Theorems.hex_8e.hex_e4.Thm_H11K_validS_of_sqrt
namespace Arb4
end Arb4
namespace Arb4.Q
end Arb4.Q
namespace BandGlue
end BandGlue
namespace BandGlue.BandData
end BandGlue.BandData
/-  Arb4_Q.lean -- lane Arb4 (h1000 compaction): exact rational arithmetic for Boolean kernel
    checkers.

    A certificate side condition such as the error budget of an octant piece is a polynomial
    inequality between explicit rationals.  Closing it by `norm_num` stores the whole normalisation
    trace in the olean (about 300 KB per budget at height 1000).  Here the same inequality is
    computed by `decide +kernel` over plain `Int`/`Nat` arithmetic (GMP-accelerated literals) and
    transported to `ℝ` by ONE soundness theorem per operation, proved once:

      * `Q`             -- an UNNORMALISED rational `n / (dm + 1)` (`n : ℤ`, `dm : ℕ`): the
                           denominator is positive by construction, so no positivity bookkeeping;
                           `val` is its real value, `frac n d` the rational `n / d` (`d ≥ 1`);
      * `add sub mul neg qabs npow div sumQ` -- the operations, `val_*` their homomorphism laws;
      * `le lt`         -- the Boolean comparisons, `le_sound`, `lt_sound`.

    Trust: every theorem is proved from its stated hypotheses; axioms [propext, Classical.choice,
    Quot.sound] (Arb4_AxiomGuard).  No `sorry`.  conjecture1_proved = False.
-/


namespace Arb4



namespace Q





























/-! ## The value homomorphism -/

theorem den_pos (a : Q) : (0 : ℝ) < (a.dm : ℝ) + 1 := by positivity

theorem den_ne (a : Q) : (a.dm : ℝ) + 1 ≠ 0 := ne_of_gt (den_pos a)

theorem val_frac (n : ℤ) {d : ℕ} (hd : 1 ≤ d) : (frac n d).val = (n : ℝ) / (d : ℝ) := by
  simp only [val, frac]
  rw [Nat.cast_sub hd]
  push_cast
  ring_nf

@[simp] theorem val_ofNat (m : ℕ) : (ofNat m).val = (m : ℝ) := by
  simp [val, ofNat]



theorem cast_den_mul (a b : Q) :
    (((a.dm * b.dm + a.dm + b.dm : ℕ) : ℝ) + 1) = ((a.dm : ℝ) + 1) * ((b.dm : ℝ) + 1) := by
  push_cast; ring

theorem val_add (a b : Q) : (add a b).val = a.val + b.val := by
  have h1 := den_ne a
  have h2 := den_ne b
  simp only [val, add]
  rw [cast_den_mul]
  push_cast
  field_simp

theorem val_sub (a b : Q) : (sub a b).val = a.val - b.val := by
  have h1 := den_ne a
  have h2 := den_ne b
  simp only [val, sub]
  rw [cast_den_mul]
  push_cast
  field_simp

theorem val_mul (a b : Q) : (mul a b).val = a.val * b.val := by
  simp only [val, mul]
  rw [cast_den_mul]
  push_cast
  rw [mul_div_mul_comm]





theorem val_npow (a : Q) : ∀ k, (npow a k).val = a.val ^ k
  | 0 => by simp [npow, val]
  | k + 1 => by rw [npow, val_mul, val_npow a k, pow_succ]





/-! ## The comparisons -/

theorem le_sound {a b : Q} (h : le a b = true) : a.val ≤ b.val := by
  have hz : a.n * ((b.dm : ℤ) + 1) ≤ b.n * ((a.dm : ℤ) + 1) := of_decide_eq_true h
  have hr : (a.n : ℝ) * ((b.dm : ℝ) + 1) ≤ (b.n : ℝ) * ((a.dm : ℝ) + 1) := by exact_mod_cast hz
  simp only [val]
  rw [div_le_div_iff₀ (den_pos a) (den_pos b)]
  exact hr

theorem lt_sound {a b : Q} (h : lt a b = true) : a.val < b.val := by
  have hz : a.n * ((b.dm : ℤ) + 1) < b.n * ((a.dm : ℤ) + 1) := of_decide_eq_true h
  have hr : (a.n : ℝ) * ((b.dm : ℝ) + 1) < (b.n : ℝ) * ((a.dm : ℝ) + 1) := by exact_mod_cast hz
  simp only [val]
  rw [div_lt_div_iff₀ (den_pos a) (den_pos b)]
  exact hr







/-! ## Literal conversions (small proof terms for the generated certificates) -/











end Q

end Arb4


/-  H11K_Turing.lean -- lane H11K: the Turing band template with SHARP pi pins, for WIDE bands.

    `TuringBand.band_count_eq` pins the band count with `3.14 < π < 3.1416`.  The upper pin
    `2 H1 + H2 - L3 + H4 + H5 < 2 * 3.14 * (N + 1)` then loses `2 (π - 3.14) N ≈ 0.0032 N` radians,
    which (with the K6a range `[-249/250, 249/250]` alone costing about 4 radians) caps a band at
    roughly 700 zeros.  A single band over `[31851/4, 11004]` holds 3541 zeros.  This file re-proves
    the same template with `3.141592 < π < 3.141593` (`Real.pi_gt_d6`, `Real.pi_lt_d6`); the RvM
    edge decomposition (`DiffractionCore.zero_count_band_edge_decomp`), the Blaschke split and the
    count-exhaustion core are reused unchanged.

      * `band_count_eq_sharp`, `turing_band_on_line_sharp` -- `TuringBand.band_count_eq` /
        `turing_band_on_line` with the sharp pins (proofs copied, constants changed);
      * `ValidS`, `stmt_of_validS` -- `BandGlue.BandData.Valid` / `stmt_of_valid` with the sharp
        pins; the conclusion is the band's canonical statement `d.Stmt σ0 σ1` (the same Prop,
        `TuringBand.BandStatement`, whatever the pins), so every other piece of `BandGlue` applies;
      * `validBS`, `validS_of_B` -- the decidable side conditions as ONE Boolean (as `Arb4.validB`);
      * `boxCert_of_parts_sharp` -- `Arb4.boxCert_of_parts` with `ValidS`.

    Trust: every theorem is proved from its stated hypotheses; axioms [propext, Classical.choice,
    Quot.sound] (H11K_AxiomGuard).  No `sorry`.  conjecture1_proved = False.
-/


open Complex

section
namespace H11K
end H11K
open H11K





open BandGlue BandGlue.BandData







open Arb4 Arb4.Q




set_option maxHeartbeats 1000000
theorem solution (d : BandData) (t0 t1 cim q : Q) (E : EnclQ) (hT0 : d.T0 = t0.val)
    (hT1 : d.T1 = t1.val) (hc : d.c = (⟨1 / 2, cim.val⟩ : ℂ)) (hR : d.R = Real.sqrt q.val)
    (h : validBS t0 t1 cim q d.n E = true) :
    ValidS (1 / 4000000) (3999999 / 4000000) (withEncl d E) := by
  simp only [validBS, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0, ht⟩, hq⟩, h0⟩, h1⟩, ha⟩, hb⟩, hn⟩, hpL⟩, hpH⟩ := h
  have ht0' := lt_sound ht0
  have ht' := le_sound ht
  have hq' := lt_sound hq
  have h0' := le_sound h0
  have h1' := le_sound h1
  have ha' := lt_sound ha
  have hb' := lt_sound hb
  have hpL' := lt_sound hpL
  have hpH' := lt_sound hpH
  rw [val_ofNat, Nat.cast_zero] at ht0' hq'
  rw [val_add, val_npow, val_sub, val_frac _ (by norm_num)] at ha' hb'
  simp only [pinLQ, pinHQ, val_add, val_sub, val_mul, val_ofNat,
    val_frac _ (by norm_num : 1 ≤ 1000000)] at hpL' hpH'
  refine validS_of_sqrt (withEncl d E) t0.val t1.val cim.val q.val hT0 hT1 hc hR hn ht0' ht'
    hq' h0' h1' (by push_cast at ha' ⊢; linarith) (by push_cast at hb' ⊢; linarith) ?_ ?_
  · show 2 * 3.141593 * ((d.n : ℝ) - 1) < 2 * E.L1.val + E.L2.val - E.H3.val + E.L4.val + E.L5.val
    push_cast at hpL' ⊢
    norm_num at hpL' ⊢
    linarith
  · show 2 * E.H1.val + E.H2.val - E.L3.val + E.H4.val + E.H5.val < 2 * 3.141592 * ((d.n : ℝ) + 1)
    push_cast at hpH' ⊢
    norm_num at hpH' ⊢
    linarith
