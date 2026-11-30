-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.crt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:40:21.996692+00:00
-- url     : https://prove2.me/submissions/5a9c6286-a383-4d0b-b960-74f8f6b4e9ed

import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers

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
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution {x z : LetA O n} (hx : x ∈ W.AΔ) (hz : z ∈ W.AΔ) (h : Cop W x z) :
    ∃ m : ℕ, ∃ u₀ ∈ W.AΔ, ∃ u₁ ∈ W.AΔ, Formalism.MainNotions.ArcLiftingSetup.lA W ^ m = u₀ + u₁ ∧
      (∃ r ∈ W.AΔ, u₀ = x * r) ∧ ∃ s ∈ W.AΔ, u₁ = z * s := by
  obtain ⟨m, r, hr, s, hs, e⟩ := h
  exact ⟨m, r * x, W.AΔ.mul_mem hr hx, s * z, W.AΔ.mul_mem hs hz, e, ⟨r, hr, mul_comm _ _⟩,
    ⟨s, hs, mul_comm _ _⟩⟩
end Formalism.MainNotions.UnusedSlot80.LevC
