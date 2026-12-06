-- Prove2me | solution 1 for GlobalTheory.ColonPowCancel.colon_pow_mul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:59.450559+00:00
-- url     : https://prove2.me/submissions/580e5fd1-304c-49d4-91d9-3aeecfdc6fbb

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColonPowMulCancelFgFractional
import Theorems.hex_68.hex_db.Thm_GlobalTheory_ColonPowCancel_exists_inv
import Theorems.hex_40.hex_4a.Thm_GlobalTheory_ColonPowCancel_mem_colon_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_FamIntAt_exists_inv
import Theorems.hex_31.hex_1a.Thm_GlobalTheory_GeneratorLaw_exists_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_55.hex_30.Thm_GlobalTheory_ThetaAct_exists_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ColonPowCancel
namespace GlobalTheory.ColonPowCancel
theorem _root_.solution {K : Type} [Field K] [NumberField K] (𝔟 : Submodule (𝓞 K) K)
    (hfg : 𝔟.FG) (h0 : 𝔟 ≠ ⊥) (p : ℕ) (A N : Submodule (𝓞 K) K) :
    (𝔟 ^ p * N).colon ((𝔟 ^ p * A : Submodule (𝓞 K) K) : Set K) = N.colon (A : Set K) := by
  obtain ⟨𝔠, hc⟩ := exists_inv 𝔟 hfg h0
  have hp : 𝔠 ^ p * 𝔟 ^ p = 1 := by rw [← mul_pow, hc, one_pow]
  ext r
  rw [mem_colon_iff, mem_colon_iff, mul_left_comm]
  constructor
  · intro h
    have h' : 𝔠 ^ p * (𝔟 ^ p * (Submodule.span (𝓞 K) {algebraMap (𝓞 K) K r} * A))
        ≤ 𝔠 ^ p * (𝔟 ^ p * N) := by gcongr
    rwa [← mul_assoc, ← mul_assoc (𝔠 ^ p), hp, one_mul, one_mul] at h'
  · intro h
    gcongr
end GlobalTheory.ColonPowCancel
