-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:35:14.264294+00:00
-- url     : https://prove2.me/submissions/4f2e1d15-fd99-490d-837a-c1a827d71a09

import Mathlib
import Definitions.hex_50.hex_6e.Def_BFL_Step
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (c x : S) (t : Lev f) (ht : (t : ℝ) ≤ fhat f c) :
    (0 ≤ xi f c x t ∧ xi f c x t ≤ 2 * dist c x) ∧
      ∀ (F : Finset S) (u : Lev f → ℝ), 0 < u t →
        (certStep f c F x u t ↔
            key f c x u t < ⊤ ∧
              ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) ≤ qexc f c t F) ∧
          (regCertStep f c F x u t ↔
            key f c x u t < ⊤ ∧
              ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) ≤
                min (ENNReal.ofReal (t : ℝ)) (qexc f c t F)) ∧
          (certStep f c F x u t →
            qexc f c t (Fplus tb f F x u) ≤ ENNReal.ofReal (xi f c x t)) :=
  ⟨⟨Lib.xi_nonneg f c x t, Lib.xi_le f c x t⟩, fun F u hu =>
    ⟨Lib.certStep_iff f hf c x t F u hu, Lib.regCertStep_iff f hf c x t F u hu,
      Lib.qexc_Fplus_le tb f c x t F u⟩⟩
