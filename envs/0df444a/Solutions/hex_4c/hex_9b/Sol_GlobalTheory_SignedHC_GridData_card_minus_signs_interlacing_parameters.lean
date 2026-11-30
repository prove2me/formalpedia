-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.card_minus_signs_interlacing_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:20.481167+00:00
-- url     : https://prove2.me/submissions/d47f1b45-cae6-4cae-88c7-39effa674c4f

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMinusSignsHalfOfEven
import Theorems.hex_e4.hex_5f.Thm_GlobalTheory_SignedHC_card_minus_of_isEnum
import Theorems.hex_b3.hex_27.Thm_GlobalTheory_SignedHC_GridData_nMinus_lam_of_even
import Theorems.hex_4c.hex_ca.Thm_GlobalTheory_SignedHC_GridData_minus_signs_of_D0_eq_half
import Theorems.hex_ff.hex_8d.Thm_GlobalTheory_SignedHC_GridData_parPi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC
open Finset
open GlobalTheory.SignedHC.GridData
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {G : GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool}
    {mu : Fin n → ℝ} {ε' : Fin n → Bool} (hm : Even G.m) (hg : 0 < G.ga) (h1 : IsEnum (G.parPi 0) lam ε)
    (h2 : IsEnum G.parD0 mu ε') :
    (Finset.univ.filter fun a => ε a = false).card = G.m / 2 ∧
      (Finset.univ.filter fun i => ε' i = false).card = G.m / 2 :=
  ⟨by rw [card_minus_of_isEnum h1, G.parPi_zero, G.nMinus_lam_of_even hm hg],
    by rw [card_minus_of_isEnum h2, G.minus_signs_of_D0_eq_half]⟩
end GlobalTheory.SignedHC.GridData
