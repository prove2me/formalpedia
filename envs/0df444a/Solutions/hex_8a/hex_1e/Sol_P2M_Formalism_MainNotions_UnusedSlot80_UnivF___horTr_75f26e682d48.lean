-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_UnivF___horTr_75f26e682d48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:59.55656+00:00
-- url     : https://prove2.me/submissions/055a1001-f78c-406f-88e7-ede7d56a9ad4

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution {c' : ZMod n} {R κ : ℕ} {k : Fin d} (hs : Formalism.MainNotions.LiftingTheory.IsSol W T c' b 0 (sol k))
    {x : W.DD T} (h : IsHorTr W T b sol R κ k x) :
    ∃ x', Formalism.MainNotions.LiftingTheory.InNΔi W T c' x' ∧ W.γ T x - x = W.π₀ ^ R • x' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨x', hx', he⟩ := hs R κ y hy
  exact ⟨x', hx', by rw [smul_zero, sub_zero] at he; exact he⟩
end Formalism.MainNotions.UnusedSlot80.UnivF
