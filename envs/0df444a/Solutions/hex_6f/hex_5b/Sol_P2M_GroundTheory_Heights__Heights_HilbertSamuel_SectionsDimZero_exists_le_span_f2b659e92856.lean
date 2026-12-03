-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_exists_le_span_f2b659e92856
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:59:48.356317+00:00
-- url     : https://prove2.me/submissions/629d93c4-0d9d-4e70-9615-99b14ab3bff5

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_68.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_rat_2ce5f8cb5368
import Theorems.hex_af.hex_60.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_isAlgebraic_ratio_a456e2cba585


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : ∃ D : ℕ, Subalgebra.toSubmodule (chartRingQ y c) ≤
      Submodule.span ℚ {x | ∃ m, (∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ D) ∧ monVal (rt y c) m = x} := by
  set V : ℕ → Submodule ℚ Ω := fun D =>
    Submodule.span ℚ {x | ∃ m, (∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ D) ∧ monVal (rt y c) m = x} with hV
  have hmono : Monotone V := fun D D' h => Submodule.span_mono (by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨m, fun k => (hm k).trans h, rfl⟩)
  have hfin : Module.Finite ℚ (chartRingQ y c) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
      rintro _ ⟨p, rfl⟩
      exact (CoordCurveDegree.isAlgebraic_ratio hP c hc p).isIntegral)
  have hfg : (Subalgebra.toSubmodule (chartRingQ y c)).FG := Module.Finite.iff_fg.mp hfin
  have hcpt := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp
    ((Submodule.fg_iff_compact _).mp hfg)
  obtain ⟨_, ⟨D, rfl⟩, hD⟩ := hcpt (Set.range V) (Set.range_nonempty V)
    (directedOn_range.mpr hmono.directed_le) (by
      intro x hx
      change x ∈ chartRingQ y c at hx
      rw [chartRingQ, Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨f, rfl⟩ := hx
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [aeval_monomial_rat]
      refine Submodule.smul_mem _ _ ?_
      exact (le_sSup (Set.mem_range_self (∑ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k)) : V _ ≤ _) (Submodule.subset_span
        ⟨m, fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k), rfl⟩))
  exact ⟨D, hD⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
