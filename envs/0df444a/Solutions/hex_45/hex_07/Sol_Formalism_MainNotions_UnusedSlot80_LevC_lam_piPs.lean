-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.lam_piPs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:51:16.713347+00:00
-- url     : https://prove2.me/submissions/6b52e63f-9b4f-40bb-bae8-5e8c8c3f9d9f

import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers
import Definitions.hex_81.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_HorTrUnique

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
open Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (A : ArcP n) (a : ZMod n) (e : ℕ) : abelian₂ W A a e ∈ PiPs W :=
  Submonoid.prod_mem _ fun s _ => Submonoid.pow_mem _ (Submonoid.subset_closure
    (show ps W s ∈ insert W.π₀ (Set.range (ps W)) from Set.mem_insert_of_mem _ ⟨s, rfl⟩)) _
end Formalism.MainNotions.UnusedSlot80.LevC
