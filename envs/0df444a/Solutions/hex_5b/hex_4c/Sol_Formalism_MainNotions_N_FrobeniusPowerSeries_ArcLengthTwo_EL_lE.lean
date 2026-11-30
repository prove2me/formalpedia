-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo.EL_lE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:03:11.590136+00:00
-- url     : https://prove2.me/submissions/349f2554-e49c-4e44-a2f0-16d532e75306

import Definitions.hex_4f.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVSmulA
import Definitions.hex_97.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffXSubCPowSelf
import Theorems.hex_1d.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_EL_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open scoped TensorProduct
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O] (Br : PhiBridge W) (a : ZMod n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
theorem _root_.solution (K : ℕ) (F : PowerSeries O) :
    lE W K * EL Br a F = EL Br a (C (((PD.p : ℕ) : O) ^ K) * F) := by
  unfold lE
  rw [← EL_C Br a _ F, map_pow, map_natCast]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
