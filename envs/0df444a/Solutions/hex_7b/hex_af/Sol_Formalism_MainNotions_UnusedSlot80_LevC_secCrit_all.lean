-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.secCrit_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:14:53.249724+00:00
-- url     : https://prove2.me/submissions/324e4664-55cc-42b3-ac6a-b3cee2a3c172

import Definitions.hex_b5.hex_93.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritZero
import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Theorems.hex_08.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_LevC_step_mpr
import Theorems.hex_d9.hex_20.Thm_Formalism_MainNotions_UnusedSlot80_LevC_secCrit_zero
import Theorems.hex_75.hex_b7.Thm_Formalism_MainNotions_UnusedSlot80_LevC_step_mp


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
variable {W}
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (C : Ctx W) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts)
    (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hb : IsHor W T c' b sol) (h0 : ∀ e, SecCrit0 A c' e T b sol) :
    ∀ e, Formalism.MainNotions.UnusedSlot80.ArcC.SecCrit W A c' e T d b sol := by
  intro e
  induction e with
  | zero => exact secCrit_zero A c' T b sol
  | succ e IH =>
    intro x k f hxP hrep hfr
    constructor
    · intro hxN
      exact (step_mp C A hA c' hc' T hT b sol hb e IH (h0 e) x hxP hxN).2 k f hrep hfr
    · rintro ⟨κ, hS⟩
      exact step_mpr C A hA c' hc' T hT b sol hb e IH (h0 e) x k f hxP hrep hfr κ hS
end Formalism.MainNotions.UnusedSlot80.LevC
