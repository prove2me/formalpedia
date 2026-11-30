-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.pow_eq_of_rootC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:30.18708+00:00
-- url     : https://prove2.me/submissions/ee50f11e-c8af-4230-a627-e7f4d9710b2c

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_a1.hex_df.Thm_GlobalTheory_GoodCharsCompare_g_pow_sub_pos
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_GoodCharsCompare_rootC_prim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ^ (g ^ d - 1) = 1) {a b : ℕ}
    (h : rootC (g ^ d - 1) ^ a = rootC (g ^ d - 1) ^ b) : z ^ a = z ^ b := by
  haveI : NeZero (g ^ d - 1) := ⟨(g_pow_sub_pos hd).ne'⟩
  obtain ⟨m, -, rfl⟩ := (rootC_prim (g := g) hd).eq_pow_of_pow_eq_one hz
  rw [← pow_mul, mul_comm, pow_mul, h, ← pow_mul, ← pow_mul, mul_comm]
end GlobalTheory.GoodCharsCompare
