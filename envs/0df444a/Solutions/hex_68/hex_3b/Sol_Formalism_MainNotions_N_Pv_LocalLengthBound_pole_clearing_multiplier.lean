-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pole_clearing_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:53:40.885015+00:00
-- url     : https://prove2.me/submissions/39dc4931-94ef-4971-b3aa-b7f106c2b7ab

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
import Theorems.hex_d7.hex_db.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_smul_series
import Theorems.hex_ef.hex_4d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_shifts_idempotent
import Theorems.hex_10.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_mem_Nl_of
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add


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
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) [IsDomain O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (Mi hi : ZMod n → ℕ) (hp5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T Mi hi) (c : ZMod n) {x : W.DD T}
    (hx : x ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1 - 1) 2) :
    (W.Q ^ Mi c * W.φA W.Q ^ Mi (c - 1)) • x ∈ W.N T := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, ⟨hzN, hzD⟩, rfl⟩ := hy
    have hzl : z ∈ W.Nl T (c - 1 - 1) := MC.mem_Nl_of W hzN hzD.1
    have h1 := hp5.1 (c - 1) z hzl
    have hlet : (letE (c - 1) : LetA O n) • (W.Q ^ Mi (c - 1) • W.φD T z) =
        W.Q ^ Mi (c - 1) • W.φD T z := by
      rw [smul_comm, show c - 1 = c - 1 - 1 + 1 by ring, frobenius_shifts_idempotent W T hzD.1]
    have h2 := hp5.1 c _ (MC.mem_Nl_of W h1 hlet)
    rw [frobenius_smul_series, map_pow, smul_smul] at h2
    rw [pow_two, Module.End.mul_apply, mul_smul]
    rw [mul_smul] at h2
    exact h2
  | zero => rw [smul_zero]; exact (W.N T).zero_mem
  | add y y' _ _ h h' => rw [smul_add]; exact (W.N T).add_mem h h'
  | smul a y _ h => rw [smul_comm]; exact (W.N T).smul_mem _ h
end Formalism.MainNotions.N.Pv.LocalLengthBound
