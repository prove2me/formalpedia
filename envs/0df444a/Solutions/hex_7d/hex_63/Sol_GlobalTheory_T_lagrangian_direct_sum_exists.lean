-- Prove2me | solution 1 for GlobalTheory.T.lagrangian_direct_sum_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:13.515158+00:00
-- url     : https://prove2.me/submissions/7b11e9e4-3791-4b8c-bc11-7039dd93b97c

import Mathlib
import Definitions.hex_81.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_54.hex_d8.Thm_GlobalTheory_lagrangian_doubling_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] {κ : Type} [Fintype κ] (L₀ : Submodule F ((κ → F) × (κ → F))),
    (∀ a ∈ L₀, ∀ b ∈ L₀, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) → Module.finrank F L₀ = Fintype.card κ →
    ∃ L : Submodule F ((κ ⊕ κ → F) × (κ ⊕ κ → F)), (∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) ∧
      Module.finrank F L = Fintype.card (κ ⊕ κ) ∧
      ∀ w ∈ L, ∃ a ∈ L₀, ∃ b ∈ L₀, w = (Sum.elim a.1 b.1, Sum.elim a.2 (-b.2)) := by
  first | exact @GlobalTheory.lagrangian_doubling_exists | exact GlobalTheory.lagrangian_doubling_exists | (intros; apply GlobalTheory.lagrangian_doubling_exists <;> assumption)
end _root_.GlobalTheory.T
