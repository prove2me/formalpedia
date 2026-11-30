-- Prove2me | solution 1 for H11K.turing_band_on_line_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:17:35.483784+00:00
-- url     : https://prove2.me/submissions/8e266a34-7b70-4a20-a575-487c2fab20ba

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
import Theorems.hex_0b.hex_fa.Thm_BoxLocalization_exhaustion_by_count
import Theorems.hex_44.hex_a7.Thm_H11K_band_count_eq_sharp
import Theorems.hex_ba.hex_1f.Thm_RHInBoxAnalytic_zeta_blaschke_split_ball
/-  Corner- and count-generic RH-in-box counting core.

    `conjecture1_proved = False`.  This is a verification of the STRUCTURE of the
    counting argument for arbitrary box corners and an arbitrary Finset of on-line
    zeros.  It is NOT a proof of the Riemann Hypothesis.

    The key reuse: `BoxLocalization.exhaustion_by_count` (already generic in `s`, `T`,
    `d`, and `n`) is applied with `n := T.card` and `hTcard := rfl`.  The fixed literal
    corners and the hard-coded 5-tuple `z1..z5` from `box_localization_core` are
    replaced by real-valued corner VARIABLES `sigma0 sigma1 T0 T1` and an abstract
    Finset `T` of any cardinality. -/

   -- reuse exhaustion_by_count

open Complex

namespace RHInBoxCore

/-- **Counting capstone, corner- and count-generic.**

    Let `s` be a finite support, `d : C -> Z` a multiplicity, `T subset s` a sub-Finset
    of on-line zeros (i.e. every `z in T` satisfies `z.re = 1/2`), and
    `sigma0 sigma1 T0 T1 : R` arbitrary box corners.  Hypotheses:
    * `hd1`      : `d rho >= 1` for every `rho in s`;
    * `hTsub`    : `T subset s`;
    * `hTline`   : every `z in T` has `z.re = 1/2`;
    * `hcount`   : `sum_{rho in s} d rho = T.card` (the total divisor equals the
                   number of on-line zeros; `T.card` replaces the fixed `5`);
    * `hzero_in` : every zeta zero in the box `[sigma0,sigma1] x [T0,T1]` lies in `s`.
    Conclusion: every such zeta zero has `re = 1/2`.

    `conjecture1_proved = False`. -/
theorem rh_in_box_core
    (sigma0 sigma1 T0 T1 : ℝ)
    (s T : Finset ℂ) (d : ℂ → ℤ)
    (hd1 : ∀ ρ ∈ s, (1 : ℤ) ≤ d ρ)
    (hTsub : T ⊆ s)
    (hTline : ∀ z ∈ T, z.re = 1 / 2)
    (hcount : (∑ ρ ∈ s, d ρ) = (T.card : ℤ))
    (hzero_in : ∀ ρ, (sigma0 ≤ ρ.re ∧ ρ.re ≤ sigma1) → (T0 ≤ ρ.im ∧ ρ.im ≤ T1) →
      riemannZeta ρ = 0 → ρ ∈ s) :
    ∀ ρ, (sigma0 ≤ ρ.re ∧ ρ.re ≤ sigma1) → (T0 ≤ ρ.im ∧ ρ.im ≤ T1) →
      riemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  obtain ⟨hsT, _⟩ := BoxLocalization.exhaustion_by_count hTsub rfl hd1 hcount
  intro ρ hre him hρ0
  have hρs : ρ ∈ s := hzero_in ρ hre him hρ0
  rw [hsT] at hρs
  exact hTline ρ hρs





end RHInBoxCore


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




theorem solution
    (sigma0 sigma1 T0 T1 : ℝ) (hT0 : 0 < T0) (hT : T0 ≤ T1)
    (hs0 : (-1 : ℝ) ≤ sigma0) (hs2 : sigma1 ≤ 2)
    (c : ℂ) (R : ℝ) (hRpos : 0 < R) (N : ℕ) (hN1 : 1 ≤ N)
    (L1 H1 L2 H2 L3 H3 L4 H4 L5 H5 : ℝ)
    (hbox_ball : ∀ ρ : ℂ, ((-1 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 2) → (T0 ≤ ρ.im ∧ ρ.im ≤ T1) →
      ρ ∈ Metric.ball c R)
    (hs1 : (1 : ℂ) ∉ Metric.ball c R)
    (hnzb : ∀ x ∈ Set.uIcc (-1 : ℝ) 2, riemannZeta (↑x + (T0 : ℂ) * I) ≠ 0)
    (hnzt : ∀ x ∈ Set.uIcc (-1 : ℝ) 2, riemannZeta (↑x + (T1 : ℂ) * I) ≠ 0)
    (hnzl : ∀ y ∈ Set.uIcc T0 T1, riemannZeta (((-1 : ℝ) : ℂ) + ↑y * I) ≠ 0)
    (hins : ∀ ρ ∈ RHInBoxAnalytic.zeroFinset c R hs1,
      (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ T0 < ρ.im ∧ ρ.im < T1)
    (hAV2 : DiffractionCore.argChangeVert riemannZeta 2 T0 T1 ∈ Set.Icc L1 H1)
    (hAHt : DiffractionCore.argChangeHoriz riemannZeta T1 2 (-1) ∈ Set.Icc L2 H2)
    (hAHb : DiffractionCore.argChangeHoriz riemannZeta T0 2 (-1) ∈ Set.Icc L3 H3)
    (hAG1 : DiffractionCore.argChangeVert Gammaℝ (-1) T0 T1 ∈ Set.Icc L4 H4)
    (hAG2 : DiffractionCore.argChangeVert Gammaℝ 2 T0 T1 ∈ Set.Icc L5 H5)
    (hpinL : 2 * 3.141593 * ((N : ℝ) - 1) < 2 * L1 + L2 - H3 + L4 + L5)
    (hpinH : 2 * H1 + H2 - L3 + H4 + H5 < 2 * 3.141592 * ((N : ℝ) + 1))
    (T : Finset ℂ)
    (hTline : ∀ z ∈ T, z.re = 1 / 2)
    (hTzero : ∀ z ∈ T, riemannZeta z = 0)
    (hTbox : ∀ z ∈ T, (sigma0 ≤ z.re ∧ z.re ≤ sigma1) ∧ (T0 ≤ z.im ∧ z.im ≤ T1))
    (hcard : (N : ℤ) = (T.card : ℤ)) :
    ∀ ρ, (sigma0 ≤ ρ.re ∧ ρ.re ≤ sigma1) → (T0 ≤ ρ.im ∧ ρ.im ≤ T1) →
      riemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  obtain ⟨E, _hE, hd1, hzin_ball, _hsplit⟩ :=
    RHInBoxAnalytic.zeta_blaschke_split_ball (-1) 2 T0 T1 c R hRpos hbox_ball hs1
  have hcnt := band_count_eq_sharp T0 T1 hT0 hT c R N hN1 L1 H1 L2 H2 L3 H3 L4 H4 L5 H5
    hbox_ball hs1 hnzb hnzt hnzl hins hAV2 hAHt hAHb hAG1 hAG2 hpinL hpinH
  have hball_of_box : ∀ ρ : ℂ, (sigma0 ≤ ρ.re ∧ ρ.re ≤ sigma1) →
      (T0 ≤ ρ.im ∧ ρ.im ≤ T1) → ρ ∈ Metric.ball c R := fun ρ hre him =>
    hbox_ball ρ ⟨le_trans hs0 hre.1, le_trans hre.2 hs2⟩ him
  have hTsub : T ⊆ RHInBoxAnalytic.zeroFinset c R hs1 := fun z hz =>
    hzin_ball z (hball_of_box z (hTbox z hz).1 (hTbox z hz).2) (hTzero z hz)
  have hcount' : (∑ ρ ∈ RHInBoxAnalytic.zeroFinset c R hs1,
      (MeromorphicOn.divisor riemannZeta (Metric.ball c R) : ℂ → ℤ) ρ) = (T.card : ℤ) := by
    rw [hcnt, hcard]
  have hzero_in : ∀ ρ, (sigma0 ≤ ρ.re ∧ ρ.re ≤ sigma1) → (T0 ≤ ρ.im ∧ ρ.im ≤ T1) →
      riemannZeta ρ = 0 → ρ ∈ RHInBoxAnalytic.zeroFinset c R hs1 := fun ρ hre him hz =>
    hzin_ball ρ (hball_of_box ρ hre him) hz
  exact RHInBoxCore.rh_in_box_core sigma0 sigma1 T0 T1
    (RHInBoxAnalytic.zeroFinset c R hs1) T
    (MeromorphicOn.divisor riemannZeta (Metric.ball c R) : ℂ → ℤ)
    hd1 hTsub hTline hcount' hzero_in
