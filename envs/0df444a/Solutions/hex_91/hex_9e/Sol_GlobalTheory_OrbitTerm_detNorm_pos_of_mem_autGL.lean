-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.detNorm_pos_of_mem_autGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:41:22.865132+00:00
-- url     : https://prove2.me/submissions/8feec8a3-8abb-443f-a200-523b71e57e6e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_OrbitTerm_detNorm_mul
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_OrbitTerm_detNorm_oneInf
import Theorems.hex_58.hex_4a.Thm_GlobalTheory_OrbitTerm_detNorm_nonneg
import Theorems.hex_33.hex_f9.Thm_GlobalTheory_OrbitTerm_exists_inv_mem_autGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.OrbitTerm
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin j → E)} {x : MatInf E j} (hx : x ∈ autGL E j Λ) :
    0 < detNorm E j x := by
  obtain ⟨y, -, h, -⟩ := exists_inv_mem_autGL hx
  have h1 := detNorm_mul y x
  rw [h, detNorm_oneInf] at h1
  refine (detNorm_nonneg x).lt_of_ne' fun h0 => ?_
  rw [h0, mul_zero] at h1
  exact one_ne_zero h1
end GlobalTheory.OrbitTerm
