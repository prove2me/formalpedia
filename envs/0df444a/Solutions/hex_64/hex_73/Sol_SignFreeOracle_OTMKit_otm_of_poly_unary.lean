-- Prove2me | solution 1 for SignFreeOracle.OTMKit.otm_of_poly_unary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:43.062568+00:00
-- url     : https://prove2.me/submissions/2a998866-c6de-4b8a-99f3-772611edd974

import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Theorems.hex_b8.hex_4b.Thm_SignFreeOracle_OTMKit_otm_of_poly

set_option autoImplicit false

open QAlgorithms.Complexity QAdvFew.PoQOracle OAI.RationalHitting.StackLanguage in
theorem solution (f : ℕ → Str) (hf : OAI.RationalHitting.StackLanguage.Poly (fun n : Unary => (⟨f n.val⟩ : BitWord))) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (m : ℕ),
      M.result O (List.replicate m true) (p.eval m) ≠ none ∧
      M.output O (List.replicate m true) (p.eval m) = f m := by
  obtain ⟨P⟩ := hf
  have hL : OAI.RationalHitting.StackLanguage.Poly
      (fun w : BitWord => (⟨(fun x : Str => f x.length) w.val⟩ : BitWord)) :=
    ⟨P.comp (Procedure.wordLength.recode (code : BitWord → List Bool) (code : Unary → List Bool)
      (fun w : BitWord => (⟨w.val.length⟩ : Unary)) BitWord.val (fun _ => rfl) (fun _ => rfl))⟩
  obtain ⟨M, p, h⟩ := SignFreeOracle.OTMKit.otm_of_poly (fun x : Str => f x.length) hL
  refine ⟨M, p, fun O m => ?_⟩
  have := h O (List.replicate m true)
  simpa using this
