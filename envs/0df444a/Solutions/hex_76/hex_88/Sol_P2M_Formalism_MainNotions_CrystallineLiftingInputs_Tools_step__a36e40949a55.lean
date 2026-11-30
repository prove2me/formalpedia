-- Prove2me | solution 1 for P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_step__a36e40949a55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:32.494504+00:00
-- url     : https://prove2.me/submissions/cb6e4fd2-4e80-44db-9929-395abfb490d3

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_b2.hex_e2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_LB_PhiSeq
import Theorems.hex_46.hex_b2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_PhiSeq_smulS
import Theorems.hex_62.hex_b4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_rescale_ne_zero
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul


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
theorem _root_.solution {T : LocLat G Qp LL O} (hT : IsCrys PD T.ρ) (i' : ZMod n) (ζ : LL) (hζ1 : ζ ^ PD.p = 1)
    (hζr : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) (hQ : W.lev (i' + 1) ζ W.Q ≠ 0)
    (hp : (PD.p : LL) ≠ 0) (y : W.DD T) (b : LetA O n) (hy : b • y ∈ W.N T) {m : ℤ}
    (d : ℤ → T.V ⊗[Qp] B) (hd : LB m d)
    (hE : C.levB T i' 1 ⟨b • y, hy⟩ = smulS (W.lev i' 1 b) d) (hb : W.lev i' 1 b ≠ 0) :
    ∃ (b' : LetA O n) (hb' : b' • W.φD T y ∈ W.N T), W.lev (i' + 1) ζ b' ≠ 0 ∧
      C.levB T (i' + 1) ζ ⟨_, hb'⟩ = smulS (W.lev (i' + 1) ζ b') (PhiSeq PD T d) := by
  obtain ⟨mq, hmq⟩ := W.N_φ T (b • y) hy
  have hmq' : W.Q ^ mq • W.φD T (b • y) ∈ W.N T := hmq
  have e1 : W.Q ^ mq • W.φD T (b • y) = (W.Q ^ mq * W.φA b) • W.φD T y := by
    rw [φD_smulA, mul_smul]
  have hb' : (W.Q ^ mq * W.φA b) • W.φD T y ∈ W.N T := e1 ▸ hmq'
  have hlevφ : W.lev (i' + 1) ζ (W.φA b) = PowerSeries.rescale (PD.p : LL) (W.lev i' 1 b) := by
    have := C.lev_φ (i' + 1) ζ hζr b
    rwa [add_sub_cancel_right, hζ1] at this
  refine ⟨W.Q ^ mq * W.φA b, hb', ?_, ?_⟩
  · rw [map_mul, hlevφ, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hQ) (rescale_ne_zero hp hb)
  · have hsub : (⟨(W.Q ^ mq * W.φA b) • W.φD T y, hb'⟩ : ↥(W.N T)) = ⟨_, hmq'⟩ := Subtype.ext e1.symm
    rw [hsub]
    funext k
    have := C.levB_φ T hT (i' + 1) ζ hζr ⟨b • y, hy⟩ mq hmq' k
    rw [add_sub_cancel_right, hζ1] at this
    rw [this, map_mul, hlevφ, smulS_mul (LB_PhiSeq hd), ← PhiSeq_smulS hp hd, ← hE, map_pow]
    rfl
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
