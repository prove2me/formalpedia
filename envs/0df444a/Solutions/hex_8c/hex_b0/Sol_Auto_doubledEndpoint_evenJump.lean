-- Prove2me | solution 1 for Auto.doubledEndpoint_evenJump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:58:12.806989+00:00
-- url     : https://prove2.me/submissions/a1d600ab-3088-4b5a-abc6-8ffc7d052087

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J k : ℕ} (N : Fin (J + 1) → ℕ)
    (e : Fin k → Fin J) (hk : 0 < k) (i : Fin k) :
    doubledEndpoint N e (evenJumpStart hk i) = N (e i).castSucc ∧
      doubledEndpoint N e (evenJumpEnd hk i) = N (e i).succ := by
  constructor
  · simp [doubledEndpoint, evenJumpStart, evenJumpPos, Fin.divNat]
  · have hdiv : (evenJumpEnd hk i).divNat = i := by
      apply Fin.ext
      simp [evenJumpEnd, evenJumpPos, Fin.divNat]
      omega
    have hmod : (evenJumpEnd hk i).val % 2 ≠ 0 := by
      simp [evenJumpEnd, evenJumpPos]
    simp [doubledEndpoint, hdiv, hmod]
end Auto
