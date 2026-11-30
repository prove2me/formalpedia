-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:11.267197+00:00
-- url     : https://prove2.me/submissions/cfaf4851-145d-412b-914d-8f82968b5c4d

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_06.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_smul_a2c92e7149f4
import Theorems.hex_4f.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_add_26f296f5cf97
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c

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
noncomputable section
open Classical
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
theorem _root_.solution (T : LocLat G Qp LL O) (hC : Ctx W T) (i : ZMod n) (r : ℕ) {x : W.DD T}
    (hx : Formalism.MainNotions.ArcLiftingSetup.InFNc W T i (W.π₀ ^ r) x) :
    Formalism.MainNotions.ArcLiftingSetup.InFNc W T i (W.π₀ ^ r) (W.γ T x - x) := by
  obtain ⟨y, hy, hyc, rfl⟩ := hx
  obtain ⟨y', hy', e⟩ := hC.H1 i r y (InNΔi_of W T i hy hyc)
  have hz : Formalism.MainNotions.LiftingTheory.InNΔi W T i ((Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) • y + W.π₀ • y') :=
    InNΔi_add W T i (InNΔi_osmul W T i _ (InNΔi_of W T i hy hyc)) (InNΔi_smul W T i hC.hπ hy')
  refine ⟨_, hz.1, InNΔi_letter W T i hz, ?_⟩
  rw [e, smul_add, smul_smul, ← pow_succ, smul_comm]
end Formalism.MainNotions.UnusedSlot80.Relay2
