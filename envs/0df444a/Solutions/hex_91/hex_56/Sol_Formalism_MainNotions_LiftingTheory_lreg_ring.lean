-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lreg_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:21:58.219019+00:00
-- url     : https://prove2.me/submissions/d4c5bc99-3132-4c18-b579-c1a9e5d37205

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (p : ℕ) (hreg : ∀ c : O, (p : O) * c = 0 → c = 0) (x q a m r r' : PowerSeries O)
    (d : ℕ) (hx : x = PowerSeries.X ^ d + (p : PowerSeries O) * r)
    (hq : q = (p : PowerSeries O) + x * r') (h : q * a = x * m) : ∃ a', a = x * a' := by
  have hpC : (p : PowerSeries O) = PowerSeries.C (p : O) := (map_natCast PowerSeries.C p).symm
  set b := m - r' * a with hb
  have h1 : (p : PowerSeries O) * a = x * b := by
    rw [hb, mul_sub, ← h, hq]; ring
  have h2 : PowerSeries.X ^ d * b = (p : PowerSeries O) * (a - r * b) := by
    have : x * b = PowerSeries.X ^ d * b + (p : PowerSeries O) * (r * b) := by rw [hx]; ring
    linear_combination -h1 - this
  set b' : PowerSeries O := PowerSeries.mk fun k => PowerSeries.coeff (k + d) (a - r * b) with hb'
  have h3 : b = (p : PowerSeries O) * b' := by
    ext k
    have := congrArg (PowerSeries.coeff (k + d)) h2
    rw [PowerSeries.coeff_X_pow_mul, hpC, PowerSeries.coeff_C_mul] at this
    rw [hpC, PowerSeries.coeff_C_mul, hb', PowerSeries.coeff_mk]
    exact this
  refine ⟨b', ?_⟩
  have h4 : (p : PowerSeries O) * (a - x * b') = 0 := by
    rw [mul_sub, h1, h3]; ring
  have h5 : a - x * b' = 0 := by
    ext k
    have := congrArg (PowerSeries.coeff k) h4
    rw [hpC, PowerSeries.coeff_C_mul, map_zero] at this
    rw [map_zero]
    exact hreg _ this
  exact sub_eq_zero.1 h5
end Formalism.MainNotions.LiftingTheory
