-- Prove2me | solution 1 for TwoSidedPI.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:50:21.594251+00:00
-- url     : https://prove2.me/submissions/402cf0aa-c1cc-45d4-82e6-5a9e8490aa79

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1
import Theorems.hex_2f.hex_ee.Thm_TwoSidedPI_lemma_3
import Theorems.hex_ad.hex_c3.Thm_TwoSidedPI_lemma_4

open MeasureTheory TwoSidedPI

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    IsDSBB (mech1 M D rkB rkS) ∧ IsDSIC (mech1 M D rkB rkS) ∧ IsIR (mech1 M D rkB rkS) ∧
      (1 / 3 : ℝ) * ∫ v, opt M v ∂(Measure.pi D) ≤
        ∫ v, welfare1 M D rkB rkS v ∂(Measure.pi D) := by
  have ⟨hdsbb, hdsic, hir⟩ := lemma_3 M hE D hD0 hDi rkB hrkB rkS hrkS
  have happrox := lemma_4 M hE D hD0 hDi rkB hrkB rkS hrkS
  exact ⟨hdsbb, hdsic, hir, happrox⟩
