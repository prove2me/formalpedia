-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:29.327451+00:00
-- url     : https://prove2.me/submissions/abce1aec-e87f-40e8-a827-6a7eb3c7e3ad

import Definitions.hex_d6.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemOfSecEq
import Definitions.hex_66.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdPsUnitE
import Theorems.hex_69.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_succ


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (e : ℕ) (E : ℕ → ℕ) :
    ∏ s ∈ Finset.range (e + 1), ps W s ^ E s =
      W.φA (∏ s ∈ Finset.range e, ps W s ^ E (s + 1)) * ps W 0 ^ E 0 := by
  rw [Finset.prod_range_succ', map_prod]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [map_pow, ← ps_succ]
end Formalism.MainNotions.UnusedSlot80.LevC
