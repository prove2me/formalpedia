-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.mkTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:45:04.0726+00:00
-- url     : https://prove2.me/submissions/da6b0a3d-c96a-4f0b-9cdb-1b87607c17dc

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_32.hex_65.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solData
import Theorems.hex_94.hex_09.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_intCoeffs
import Theorems.hex_34.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_isTr_of
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A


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
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n)
    (hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p) (c : ZMod n) {w τ : W.DD T}
    (hZ : ∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T c z' ∧ W.γ T w - w = W.π₀ • z')
    (hτ : Formalism.MainNotions.ArcLiftingSetup.InFP W T c A.j W.π₀ τ)
    (hG : Good W T c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) w τ) : Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ := by
  have hC := ctx_of W hinj hO2 h9 hH hTr hA T hT
  have hl : 2 ≤ PD.p := PD.hp.two_le
  obtain ⟨d, b, cf, hb, hsol, hc0, hbd⟩ :=
    solData W T c (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).2 (hH hA T hT c).2.2.1 _ hZ
  obtain ⟨y, hy⟩ := intCoeffs W hO2 hl (hH hA T hT c).2.2.2.1 cf hbd (A.M PD.p)
  exact isTr_of W T hC A c hM hτ hG b cf hb hsol hc0 _ y hy
end Formalism.MainNotions.UnusedSlot80.Relay2
