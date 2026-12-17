-- Prove2me | solution 2 for Sublemma.MO.mo_31315
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:26.235477+00:00
-- url     : https://prove2.me/submissions/cf455f55-10f1-405c-8fa6-7c536aabdf69

import Mathlib
import Definitions.hex_f0.hex_48.Def_Sublemma_Rem_mo_31315

set_option autoImplicit false

open Problem

open Problem Set

private theorem intervalFor {X : Type*} (s : Set X) (f : X → ℝ)
    (h : ∀ p ∈ s, ∀ q ∈ s, f p-f q ≤ 1) :
    ∃ a : ℝ, ∀ p ∈ s, a ≤ f p ∧ f p ≤ a+1 := by
  by_cases hn : s.Nonempty
  · obtain ⟨p,hp⟩ := hn
    have hb : BddBelow (f '' s) := by
      refine ⟨f p-1,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      linarith only [h p hp q hq]
    refine ⟨sInf (f '' s),fun q hq => ⟨csInf_le hb ⟨q,hq,rfl⟩,?_⟩⟩
    have hl : f q-1 ≤ sInf (f '' s) := by
      have hne : (f '' s).Nonempty := ⟨f p, p, hp, rfl⟩
      exact le_csInf hne (by
        rintro _ ⟨r,hr,rfl⟩
        linarith only [h q hq r hr])
    linarith
  · exact ⟨0,fun p hp => (hn ⟨p,hp⟩).elim⟩

private theorem leOne (r : ℝ) (h : r^2 ≤ 1) : r ≤ 1 := by
  by_contra! h'
  have hp := mul_pos (show 0 < r-1 by linarith) (show 0 < r+1 by linarith)
  nlinarith only [hp,h]

theorem solution :
    (∀ S : Set Point, (∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) →
      ∃ a b : ℝ, S ⊆ box a b) ∧
    (∀ a b : ℝ, ∀ x ∈ box a b, ∀ y ∈ box a b, sqDist x y ≤ 2) := by
  constructor
  · intro S h
    have h₁ (p : Point) (hp : p∈S) (q : Point) (hq : q∈S) : p.1-q.1≤1 := by
      apply leOne
      have e := h p hp q hq
      unfold sqDist at e
      linarith only [e,sq_nonneg (p.2-q.2)]
    have h₂ (p : Point) (hp : p∈S) (q : Point) (hq : q∈S) : p.2-q.2≤1 := by
      apply leOne
      have e := h p hp q hq
      unfold sqDist at e
      linarith only [e,sq_nonneg (p.1-q.1)]
    obtain ⟨a,ha⟩ := intervalFor S Prod.fst h₁
    obtain ⟨b,hb⟩ := intervalFor S Prod.snd h₂
    exact ⟨a,b,fun x hx => ⟨(ha x hx).1,(ha x hx).2,(hb x hx).1,(hb x hx).2⟩⟩
  · rintro a b x ⟨h₁,h₂,h₃,h₄⟩ y ⟨k₁,k₂,k₃,k₄⟩
    have hX : |x.1-y.1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hY : |x.2-y.2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hX' : (x.1-y.1)^2 ≤ 1 := by
      simpa using (pow_le_pow_left₀ (abs_nonneg (x.1-y.1)) hX 2)
    have hY' : (x.2-y.2)^2 ≤ 1 := by
      simpa using (pow_le_pow_left₀ (abs_nonneg (x.2-y.2)) hY 2)
    unfold sqDist
    linarith only [hX', hY']
