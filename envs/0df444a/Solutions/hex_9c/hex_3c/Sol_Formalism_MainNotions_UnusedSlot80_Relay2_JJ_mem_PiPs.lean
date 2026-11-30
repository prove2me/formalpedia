-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.JJ_mem_PiPs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:59.944126+00:00
-- url     : https://prove2.me/submissions/d1bae204-d771-4691-a1a0-97e6da26c5cf

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (j y M : ℕ) : Formalism.MainNotions.LiftingTheory.JJ W j y M ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W := by
  have h0 : W.π₀ ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W := Submonoid.subset_closure (Set.mem_insert _ _)
  have h1 : ∀ k, Formalism.MainNotions.LiftingTheory.pk W k ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W := fun k =>
    Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self (f := Formalism.MainNotions.ArcLiftingSetup.ps W) k))
  exact Submonoid.mul_mem _ (Submonoid.pow_mem _ h0 _)
    (Submonoid.prod_mem _ fun k _ => Submonoid.pow_mem _ (h1 k) _)
end Formalism.MainNotions.UnusedSlot80.Relay2
