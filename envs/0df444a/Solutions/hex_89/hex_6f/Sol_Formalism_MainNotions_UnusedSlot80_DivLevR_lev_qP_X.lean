-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.DivLevR.lev_qP_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:13:45.950031+00:00
-- url     : https://prove2.me/submissions/e5f8dee6-8719-452b-818f-ea805e9c6bcb

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Theorems.hex_db.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_q_X
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_25.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_eat_qP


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.DivLevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.DivLevR
theorem _root_.solution (hR : ToolsR.RingP W) (a : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) :
    ∃ S : PowerSeries LL, constantCoeff S ≠ 0 ∧ W.lev a ζ (qP W) = X * S := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.1
  rw [ToolsR.eat_qP] at hw
  obtain ⟨R, hR0, hRq⟩ := lev_q_X (W := W) a ζ hζ
  have hLw : IsUnit (W.lev a ζ (w : LetA O n)) := w.isUnit.map _
  have hcw : constantCoeff (W.lev a ζ (w : LetA O n)) ≠ 0 := (hLw.map constantCoeff).ne_zero
  have e : X * R = W.lev a ζ (w : LetA O n) * W.lev a ζ (qP W) := by rw [← hRq, hw, map_mul]
  have h0 : constantCoeff (W.lev a ζ (qP W)) = 0 := by
    have := congrArg constantCoeff e
    rw [map_mul, map_mul, constantCoeff_X, zero_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hcw
    · exact h
  obtain ⟨S, hS⟩ := X_dvd_iff.mpr h0
  refine ⟨S, ?_, hS⟩
  rw [hS, mul_left_comm] at e
  have e2 := mul_left_cancel₀ X_ne_zero e
  intro hS0
  apply hR0
  rw [e2, map_mul, hS0, mul_zero]
end Formalism.MainNotions.UnusedSlot80.DivLevR
