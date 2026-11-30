-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.qExpansion_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:40:16.156125+00:00
-- url     : https://prove2.me/submissions/c26075bd-506e-4f3e-b5e4-d0ac2d798cd2

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_60.hex_81.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_idempotent_mem_invariants_letter
import Theorems.hex_9c.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_idempotent_mul_self_letter
import Theorems.hex_2c.hex_cb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_aeval_mem_invariants
import Theorems.hex_f6.hex_82.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_qP_A__01e9dc1c5a58


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n} [IsDomain O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {a : ZMod n} {g g' : LetA O n}
    {F F' : PowerSeries O} (hF : QExpansionAlt W a g F) (hF' : QExpansionAlt W a g' F') :
    QExpansionAlt W a (g * g') (F * F') := by
  intro N
  obtain ⟨h, hm, e⟩ := hF N
  obtain ⟨h', hm', e'⟩ := hF' N
  have hdvd : (Polynomial.X : Polynomial O) ^ N ∣ trunc N F * trunc N F' - trunc N (F * F') := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h1 : (trunc N F * trunc N F').coeff d = (trunc N (F * F')).coeff d := by
      rw [← trunc_trunc_mul_trunc, coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe]
    rw [Polynomial.coeff_sub, h1, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hPP : Polynomial.aeval (qP W) (trunc N F) * Polynomial.aeval (qP W) (trunc N F') =
      Polynomial.aeval (qP W) (trunc N (F * F')) + qP W ^ N * Polynomial.aeval (qP W) Q := by
    have := congrArg (Polynomial.aeval (qP W)) hQ
    rw [map_sub, map_mul (Polynomial.aeval (qP W)), map_mul (Polynomial.aeval (qP W)), map_pow, Polynomial.aeval_X] at this
    linear_combination this
  set E := (letE a : LetA O n)
  set P := Polynomial.aeval (qP W) (trunc N F)
  set P' := Polynomial.aeval (qP W) (trunc N F')
  refine ⟨E * Polynomial.aeval (qP W) Q + E * P * h' + E * P' * h + qP W ^ N * (h * h'), ?_, ?_⟩
  · have hE := idempotent_mem_invariants_letter (W := W) a
    refine W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.mul_mem hE (aeval_mem_invariants hR Q))
      (W.AΔ.mul_mem (W.AΔ.mul_mem hE (aeval_mem_invariants hR _)) hm'))
      (W.AΔ.mul_mem (W.AΔ.mul_mem hE (aeval_mem_invariants hR _)) hm))
      (W.AΔ.mul_mem (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR) N) (W.AΔ.mul_mem hm hm'))
  · have hEE : E * E = E := idempotent_mul_self_letter a
    calc E * (g * g') = (E * g) * (E * g') := by rw [mul_mul_mul_comm, hEE]
      _ = (E * P + qP W ^ N * h) * (E * P' + qP W ^ N * h') := by rw [e, e']
      _ = (E * E) * (P * P') + qP W ^ N * (E * P * h' + E * P' * h + qP W ^ N * (h * h')) := by ring
      _ = _ := by rw [hEE, hPP]; ring
end Formalism.MainNotions.N.Pv.LocalLengthBound
