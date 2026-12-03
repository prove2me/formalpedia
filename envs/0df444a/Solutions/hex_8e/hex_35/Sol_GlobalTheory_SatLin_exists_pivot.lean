-- Prove2me | solution 1 for GlobalTheory.SatLin.exists_pivot
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:36:26.841621+00:00
-- url     : https://prove2.me/submissions/fa28d1ac-597a-4111-b0a6-19bd23a82459

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SatLin
theorem solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {Ix : Type}
    (x : Ix → V) (hx : x ≠ 0) :
    ∃ (i₀ : Ix) (u : Ix → V), x i₀ ≠ 0 ∧ ∀ i, x i = x i₀ * u i := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (funext hc)
  obtain ⟨_, ⟨i₀, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal V)).has_min
    (Set.range fun i => Ideal.span {x i}) ⟨_, ⟨j, rfl⟩⟩
  have hdvd : ∀ i, x i₀ ∣ x i := by
    intro i
    rcases ValuationRing.dvd_total (x i₀) (x i) with h | h
    · exact h
    · have hle : Ideal.span {x i₀} ≤ Ideal.span {x i} := Ideal.span_singleton_le_span_singleton.mpr h
      have hn : ¬ Ideal.span {x i₀} < Ideal.span {x i} := hmax _ ⟨i, rfl⟩
      have heq : Ideal.span {x i₀} = Ideal.span {x i} := by
        by_contra hne
        exact hn (lt_of_le_of_ne hle hne)
      exact Ideal.span_singleton_le_span_singleton.mp heq.ge
  choose u hu using hdvd
  refine ⟨i₀, u, ?_, hu⟩
  intro h0
  exact hj (by rw [hu j, h0, zero_mul])
