-- Prove2me | solution 1 for UpperTheory.V.B5.card_Qc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:50.618041+00:00
-- url     : https://prove2.me/submissions/8a45cb74-2c58-4fbc-a85e-fe6899862665

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_10.hex_d7.Thm_UpperTheory_V_B5_sum_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution [Finite Γ] {c : Γ} (h2 : c * c = 1) (h1 : c ≠ 1) : Nat.card Γ = 2 * Fintype.card (Qc c) := by
  have := Fintype.ofFinite Γ
  have h := sum_rep h2 h1 (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [Nat.card_eq_fintype_card, h, mul_comm]
end UpperTheory.V.B5
