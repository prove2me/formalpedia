-- Prove2me | solution 1 for GlobalTheory.LatDom.eq_one_of_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:21.910961+00:00
-- url     : https://prove2.me/submissions/7bfeb109-d78d-4aaf-8ba6-56758e5a7ed9

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_be.hex_a9.Thm_GlobalTheory_LatDom_eq_of_emb_mul_eq
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_LatDom_key_inj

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
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin j → E)} {x : MatInf E j} {γ : autSub Λ} (hx : x ∈ dom Λ)
    (h : emb (γ : GL (Fin j) E) * x ∈ dom Λ) : γ = 1 := by
  have h1 := h.2 γ⁻¹
  rw [← matInf_mul_assoc, ← emb_mul, Subgroup.coe_inv, inv_mul_cancel, emb_one_mul] at h1
  have h2 := key_inj (le_antisymm h1 (hx.2 γ))
  exact Subtype.ext (eq_of_emb_mul_eq hx.1 (h2.trans (emb_one_mul x).symm))
end GlobalTheory.LatDom
