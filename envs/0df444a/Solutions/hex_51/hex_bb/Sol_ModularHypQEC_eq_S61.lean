-- Prove2me | solution 1 for ModularHypQEC.eq_S61
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:01:46.80775+00:00
-- url     : https://prove2.me/submissions/991ac076-ee7b-46b6-879e-207af0e15566

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

open ModularHypQEC

theorem solution (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (C : Fin 3) (x : T.F → ZMod 2) :
    (T.restricted C).chainWeight (T.res C x) ≤ T.hw x := by
  have hcol : ∀ f, T.ecol (T.fe f C) = C := fun f => hT.1.2.1 f C
  let g : T.F → (T.restricted C).E := fun f => ⟨T.fe f C, hcol f⟩
  unfold F2Complex.chainWeight ColourTriangulation.hw
  calc (Finset.univ.filter fun e => T.res C x e ≠ 0).card
      ≤ ((Finset.univ.filter fun f => x f ≠ 0).image g).card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        unfold ColourTriangulation.res at he
        obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        by_cases hfe : T.fe f C = e.1
        · rw [if_pos hfe] at hf
          rw [Finset.mem_image]
          refine ⟨f, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hf
          · exact Subtype.ext hfe
        · rw [if_neg hfe] at hf
          exact absurd rfl hf
    _ ≤ (Finset.univ.filter fun f => x f ≠ 0).card := Finset.card_image_le

