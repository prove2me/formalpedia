-- Prove2me | solution 1 for GlobalTheory.Shin.FreeHc.coset_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:51.066421+00:00
-- url     : https://prove2.me/submissions/b5f988d0-2d52-4b97-b7d9-230bf8dea514

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharacterCosetSumEqZeroOfSubgroupSum
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_14.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMemEq
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesHarishChandraInduction
import Theorems.hex_0d.hex_92.Thm_GlobalTheory_Shin_FreeHc_sub_sum
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_Shin_FreeHc_transfer
import Theorems.hex_64.hex_99.Thm_GlobalTheory_BI_char_coset_sum_eq_zero
import Theorems.hex_86.hex_8a.Thm_GlobalTheory_Shin_FreeHc_isChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FreeHc
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.FreeHc
theorem _root_.solution {m : ℕ} [Finite F] [Fintype (GL (Fin m) F)] (Y : GL (Fin m) F → ℂ) (hY : IsChar ℂ ℂ Y)
    (hfree : HFree Y) (f : Fin m → F) (hf : f ≠ 0) (c : GL (Fin m) F) :
    (∑ u, if u ∈ fixSet f then Y (c * u) else 0) = 0 := by
  have h0 := transfer Y (fun x y => isChar_conj hY x y) hfree f hf
  have h1 : ∑ᶠ u : fixSub f, Y u = 0 := by
    rw [sub_sum]; exact h0
  have h2 := char_coset_sum_eq_zero (GL (Fin m) F) Y hY (fixSub f) h1 c
  rw [sub_sum (fixSub f) (fun u => Y (c * u))] at h2
  exact h2
end GlobalTheory.Shin.FreeHc
