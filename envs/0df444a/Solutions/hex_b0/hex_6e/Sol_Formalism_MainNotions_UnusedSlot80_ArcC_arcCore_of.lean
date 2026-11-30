-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcC.arcCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:38.591339+00:00
-- url     : https://prove2.me/submissions/3135c0da-7f90-4423-970f-8a03f3225f53

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_ring
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_f5.hex_41.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_down
import Theorems.hex_c4.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_sat
import Theorems.hex_2e.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_pi
import Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open TensorProduct
namespace Formalism.MainNotions.UnusedSlot80.ArcC
theorem _root_.solution [NeZero n] (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hmod : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) (hsat : Formalism.MainNotions.ArcLiftingSetup.SATcore W)
    (hsatP : Formalism.MainNotions.ArcLiftingSetup.SATPcore W) (hF : ArcFrame W) : Formalism.MainNotions.ArcLiftingSetup.ArcCore W := by
  intro hCA h5p A hA c hc e hje hel c' a Λ M σ
  obtain ⟨hF0, hF1, hF2, hF3, hF4, hF6⟩ := hF
  have hs : W.s = 1 := hCA.2.1
  have hc' : c' ∈ A.cuts := ((hA.2.2.1 c hc).2.2).1
  have hup := fun T hT => arc_up W hs hR h5 A hA c' hc' e T hT
  refine ⟨arc_ring W (hTr hCA).2.1 hR.1 h5p A hA a e hje, fun T hT => ⟨hup T hT,
    fun x hx => arc_down W hs hR T A hA (h5 T _ _ hT.1 (jumpsLet_of_win W A hA T hT)) (hmod T hT.1) hΔ
      c' hc' e x hx,
    fun x hx hk => arc_sat W hCA hsat hR T hT.1 A c' e (hup T hT) x hx hk,
    fun d b sol hb => ⟨hF0 hCA h5p A hA c hc e hje hel T hT d b sol hb,
      hF1 hCA h5p A hA c hc e hje hel T hT d b sol hb,
      hF2 hCA h5p A hA c hc e hje hel T hT d b sol hb,
      hF3 hCA h5p A hA c hc e hje hel T hT d b sol hb,
      hF4 hCA h5p A hA c hc e hje hel T hT d b sol hb,
      fun x hx h0 => arc_pi W hCA hsatP hR T hT.1 A c' e M b sol x hx h0,
      hF6 hCA h5p A hA c hc e hje hel T hT d b sol hb⟩⟩⟩
end Formalism.MainNotions.UnusedSlot80.ArcC
