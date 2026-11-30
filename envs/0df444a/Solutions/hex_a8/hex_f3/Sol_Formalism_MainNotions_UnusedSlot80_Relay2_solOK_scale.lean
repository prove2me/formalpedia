-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.solOK_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:39.583386+00:00
-- url     : https://prove2.me/submissions/13c30c6d-d12c-4b87-b369-3f28ff097747

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_42.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_scale
import Theorems.hex_5a.hex_60.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_lsmul_e56052db91e0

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
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (M : ℕ) {Z S : W.DD T} {κ : ℕ} (k : ℕ)
    (h : SolOK W T c M Z κ S) : SolOK W T c M Z (κ + k) (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • S) := by
  obtain ⟨⟨S', hS', rfl⟩, x, hx, e⟩ := h
  refine ⟨⟨_, InNΔi_lsmul W T c k hS', smul_comm _ _ _⟩, _, InNΔi_lsmul W T c k hx, ?_⟩
  rw [γ_lsmul]
  exact lin_scale _ _ _ _ _ _ _ _ _ e
end Formalism.MainNotions.UnusedSlot80.Relay2
