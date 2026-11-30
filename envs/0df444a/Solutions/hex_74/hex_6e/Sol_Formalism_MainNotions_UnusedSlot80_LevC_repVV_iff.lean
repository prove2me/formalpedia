-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.repVV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:48:04.069252+00:00
-- url     : https://prove2.me/submissions/59a1e465-4d14-465d-9118-463975bdb257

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
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (T : LocLat G Qp LL O) (c' : ZMod n) (e M : ℕ) (Λ : LetA O n) {d : ℕ}
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (x : W.DD T) (f : Fin d → W.EE) :
    RepVV W T c' e M Λ b sol x f ↔
      ∃ κ Hh, (∀ k, IsHorTr W T b sol M κ k (Hh k)) ∧ RV W T c' e Λ κ Hh x f := by
  constructor
  · rintro ⟨κ, κ', Hh, a, h1, h2, h3⟩
    exact ⟨κ, Hh, h1, κ', a, h2, h3⟩
  · rintro ⟨κ, Hh, h1, κ', a, h2, h3⟩
    exact ⟨κ, κ', Hh, a, h1, h2, h3⟩
end Formalism.MainNotions.UnusedSlot80.LevC
