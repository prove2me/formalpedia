-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.levQ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:38.975137+00:00
-- url     : https://prove2.me/submissions/35dfc845-c8c6-4951-b21c-d15de0ef0971

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_ac.hex_6b.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_cc_lev__1_7fd0b80f3ad5
import Theorems.hex_43.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Q_eq_q
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_56.hex_27.Thm_Formalism_MainNotions_WachCoordinates_Br_Eat_q
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW}
    {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.SatW
variable (C : CmpTie W E ιdR p1 tS zS)
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : RingA W) (i : ZMod n) (ζ : LL)
    (hζ : ζ = 1 ∨ IsPrimitiveRoot ζ PD.p) : W.lev i ζ W.Q ≠ 0 := by
  have hs : W.s = 1 := hA.2.1
  have hp := p_ne_zero_LL W
  obtain ⟨w, hw⟩ := hR.2.2.2.2.1
  rw [Eat_q] at hw
  have hQ : W.Q = (w : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W := by rw [Q_eq_q hs, hw]; rfl
  rw [hQ, map_mul]
  refine mul_ne_zero ((w.isUnit.map (W.lev i ζ)).ne_zero) ?_
  rcases hζ with rfl | hζ
  · intro h0
    have := congrArg PowerSeries.constantCoeff h0
    have e : Formalism.MainNotions.LiftingTheory.qp W = W.π₀ + ((PD.p : ℕ) : LetA O n) := rfl
    rw [e, map_add, map_natCast, map_add, cc_levπ₀1 hR PD.hp.two_le, map_natCast, map_zero, zero_add] at this
    exact hp this
  · obtain ⟨⟨u, hu, he⟩, -, -⟩ := expRing_of W hR hA i ζ hζ
    rw [he]
    exact mul_ne_zero hu.ne_zero PowerSeries.X_ne_zero
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
