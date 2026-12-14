-- Prove2me | solution 1 for ModularHypQEC.s10b_cycle
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:48:26.180864+00:00
-- url     : https://prove2.me/submissions/43d8383a-897f-4d2e-9b26-52d22fa4f5ec

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

open ModularHypQEC

namespace P2M_84c7a565

lemma key (T : ColourTriangulation)
    (hv : ∀ (f : T.F) (c : Fin 3), T.vcol (T.fv f c) = c)
    (he : ∀ (f : T.F) (c : Fin 3), T.ecol (T.fe f c) = c)
    (hev : ∀ (f : T.F) (c c' : Fin 3), c' ≠ c → T.ev (T.fe f c) c' = T.fv f c')
    (x : T.F → ZMod 2) (C : Fin 3) (v : T.V) (hvC : T.vcol v ≠ C) :
    ∑ e : {e : T.E // T.ecol e = C},
        (∑ c : Fin 3, if c ≠ T.ecol e.1 ∧ T.ev e.1 c = v then (1 : ZMod 2) else 0) *
          (∑ f : T.F, if T.fe f C = e.1 then x f else 0)
      = T.Hmul x v := by
  have hterm : ∀ f : T.F,
      ∑ e : {e : T.E // T.ecol e = C},
        (∑ c : Fin 3, if c ≠ T.ecol e.1 ∧ T.ev e.1 c = v then (1 : ZMod 2) else 0) *
          (if T.fe f C = e.1 then x f else 0)
        = if f ∈ T.star v then x f else 0 := by
    intro f
    rw [Finset.sum_eq_single (⟨T.fe f C, he f C⟩ : {e : T.E // T.ecol e = C})]
    · rw [if_pos rfl]
      rw [Finset.sum_eq_single (T.vcol v)]
      · rw [he f C, hev f C (T.vcol v) hvC]
        by_cases h : T.fv f (T.vcol v) = v
        · rw [if_pos ⟨hvC, h⟩, if_pos (by simp [ColourTriangulation.star, h]), one_mul]
        · rw [if_neg (fun h' => h h'.2), if_neg (by simp [ColourTriangulation.star, h]), zero_mul]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨hbC, hb'⟩
        rw [he f C] at hbC
        rw [hev f C b hbC] at hb'
        apply hb
        rw [← hb', hv f b]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h; apply hb; exact Subtype.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

end P2M_84c7a565

theorem solution (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (x : T.F → ZMod 2) (hx : T.Hmul x = 0) (C : Fin 3) :
    (T.restricted C).IsCycle (T.res C x) := by
  obtain ⟨⟨hv, he, hev, -, -⟩, -, -, -⟩ := hT
  funext v
  exact (P2M_84c7a565.key T hv he hev x C v.1 v.2).trans (congrFun hx v.1)

