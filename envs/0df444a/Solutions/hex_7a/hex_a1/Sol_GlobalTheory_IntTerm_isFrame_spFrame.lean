-- Prove2me | solution 1 for GlobalTheory.IntTerm.isFrame_spFrame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:20.113329+00:00
-- url     : https://prove2.me/submissions/98b72cc8-3340-4418-9820-eedf03bce5b9

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_IntTerm_pairM_coMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem solution (S : Spaces R F E) {c : E} (hc : c ≠ 0) :
    IsFrame (starRingEnd E) (S.Y 0).gram (c * star c * S.T) (spFrame S c) := by
  have hT : (S.T : E) ≠ 0 := Nat.cast_ne_zero.2 S.T_prime.ne_zero
  have sw {x y : (S.Y 0).V} {a : E} (h : (S.Y 0).hT x y = a) : (S.Y 0).hT y x = star a := by
    rw [← h]; exact ((S.Y 0).herm.eq x y).symm
  refine ⟨⟨cT (starRingEnd E) (coMat (S.Y 0) (Fin.snoc (α := fun _ => (S.Y 0).V) S.hypF
    ((-(star c * S.T)⁻¹) • S.zm))) * (S.Y 0).gram, ?_⟩, ?_⟩
  · ext a b
    refine (pairM_coMat _ _ _ a b).trans ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp [HSpace.hD, S.zm_norm, starRingEnd_apply]
      field_simp
    · simp [HSpace.hD, (S.hyp_orthz _).1, (Fin.castSucc_lt_last _).ne']
    · simp [HSpace.hD, sw (S.hyp_orthz _).2, (Fin.castSucc_lt_last _).ne]
    · simp [HSpace.hD, sw (S.hyp_ef _ _), Matrix.one_apply, eq_comm, apply_ite star]
  · ext a b
    refine (pairM_coMat _ _ _ a b).trans ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp [HSpace.hD, S.zm_norm, TF, starRingEnd_apply]
      ring
    · simp [HSpace.hD, (S.hyp_orthz _).1, TF, (Fin.castSucc_lt_last _).ne']
    · simp [HSpace.hD, sw (S.hyp_orthz _).1, TF, (Fin.castSucc_lt_last _).ne]
    · simp [HSpace.hD, S.hyp_ee, TF, Matrix.diagonal_apply, (Fin.castSucc_lt_last _).ne]
