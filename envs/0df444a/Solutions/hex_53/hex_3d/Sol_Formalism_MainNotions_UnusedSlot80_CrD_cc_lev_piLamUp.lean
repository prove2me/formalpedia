-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrD.cc_lev_piLamUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:08.427181+00:00
-- url     : https://prove2.me/submissions/6084d558-0e2f-4939-9282-56b188def4c4

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep
import Definitions.hex_83.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineFiltrationAntitone
import Theorems.hex_36.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_CrD_lamUp_eq
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_89.hex_6f.Thm_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_qP_X
import Theorems.hex_ec.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_pS_sub
import Theorems.hex_68.hex_f5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_qP_0b1195e35a52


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.CrD
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (A : ArcP n) (c' : ZMod n) (e : ℕ)
    (a : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) :
    constantCoeff (W.lev a ζ (W.π₀ * Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e)) ≠ 0 := by
  obtain ⟨S, -, hS⟩ := Formalism.MainNotions.UnusedSlot80.DivLevR.lev_qP_X (W := W) hR a ζ hζ
  have hq0 : constantCoeff (W.lev a ζ (Formalism.MainNotions.WachCoordinates.qP W)) = 0 := by
    rw [hS, map_mul, constantCoeff_X, zero_mul]
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  have hπ : constantCoeff (W.lev a ζ W.π₀) = -(PD.p : LL) := by
    have e1 : W.π₀ = Formalism.MainNotions.WachCoordinates.qP W - ((PD.p : ℕ) : LetA O n) := by
      unfold Formalism.MainNotions.WachCoordinates.qP; ring
    rw [e1, map_sub, map_sub, hq0, map_natCast, map_natCast]; ring
  have hps : ∀ s : ℕ, constantCoeff (W.lev a ζ (ps W (s + 1))) = (PD.p : LL) := by
    intro s
    obtain ⟨x, hx⟩ := Formalism.MainNotions.UnusedSlot80.ToolsR.φpow_qP (W := W) hR (s + 1) (by omega)
    have e1 : ps W (s + 1) = ((PD.p : ℕ) : LetA O n) + Formalism.MainNotions.WachCoordinates.qP W * x := by
      have := Formalism.MainNotions.UnusedSlot80.ToolsR.pS_sub (W := W) (s + 1)
      rw [hx] at this
      have e2 : ps W (s + 1) = Formalism.MainNotions.WachCoordinates.pS W (s + 1) := rfl
      rw [e2, ← this]; ring
    rw [e1, map_add, map_mul, map_add, map_mul, hq0, zero_mul, add_zero, map_natCast, map_natCast]
  rw [lamUp_eq, map_mul, map_prod, map_mul, map_prod, hπ]
  refine mul_ne_zero (neg_ne_zero.mpr hp) (Finset.prod_ne_zero_iff.mpr fun s _ => ?_)
  rw [map_pow, map_pow, hps]
  exact pow_ne_zero _ hp
end Formalism.MainNotions.UnusedSlot80.CrD
