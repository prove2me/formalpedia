-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.solOK_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:58:30.493131+00:00
-- url     : https://prove2.me/submissions/91450e2c-3786-42b8-bbc7-7bf2bf1c09bb

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
import Theorems.hex_2a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_phij_pi0pow
import Theorems.hex_05.hex_be.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_formal_unique
import Theorems.hex_78.hex_f1.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_cong
import Theorems.hex_43.hex_3f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sub_7d8f4ee5fff6
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj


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
theorem _root_.solution (T : LocLat G Qp LL O) (hC : Ctx W T) (c : ZMod n) (j y M : ℕ)
    (hM : y ≤ (PD.p - 1) * M) {Z S₁ S₂ : W.DD T} {κ : ℕ}
    (h₁ : SolOK W T c M Z κ S₁) (h₂ : SolOK W T c M Z κ S₂) :
    ∃ K, Formalism.MainNotions.ArcLiftingSetup.InFP W T c j (Formalism.MainNotions.LiftingTheory.JJ W j y M)
      (Formalism.MainNotions.ArcLiftingSetup.lA W ^ K • (((W.φD T) ^ j) S₁ - ((W.φD T) ^ j) S₂)) := by
  obtain ⟨⟨S₁', hS₁', rfl⟩, x₁, hx₁, e₁⟩ := h₁
  obtain ⟨⟨S₂', hS₂', rfl⟩, x₂, hx₂, e₂⟩ := h₂
  obtain ⟨K, x, hx, hK⟩ := formal_unique W T c hC.inj hC.O2 hC.hπ hC.hw (hC.H1 c) hC.H2 M
    (W.π₀ • S₁' - W.π₀ • S₂') ⟨S₁' - S₂', InNΔi_sub W T c hS₁' hS₂', (smul_sub _ _ _).symm⟩
    ⟨x₁ - x₂, InNΔi_sub W T c hx₁ hx₂, by
      rw [map_sub]; exact lin_cong _ _ _ _ _ _ _ _ _ _ _ e₁ e₂⟩
  refine ⟨K, ?_⟩
  rw [← map_sub, ← φpow_lsmul, hK]
  exact phij_pi0pow W T c hC.hπ hC.Tr2 j y M hM hx
end Formalism.MainNotions.UnusedSlot80.Relay2
