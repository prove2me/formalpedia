-- Prove2me | solution 1 for SPGT.S58.bip_cover2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:23.78924+00:00
-- url     : https://prove2.me/submissions/610ffe2c-e50a-4253-b58d-c3220ea8725b

import Mathlib
import Theorems.hex_cf.hex_d2.Thm_GraphMatching_konig

open GraphMatching

theorem solution {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (Y : Set (Sym2 U)) (hY : Y ⊆ H.edgeSet)
    (h3 : ¬ ∃ e₁ e₂ e₃ : Sym2 U, e₁ ∈ Y ∧ e₂ ∈ Y ∧ e₃ ∈ Y ∧
      (∀ z, z ∈ e₁ → z ∉ e₂) ∧ (∀ z, z ∈ e₁ → z ∉ e₃) ∧ (∀ z, z ∈ e₂ → z ∉ e₃)) :
    ∃ C : Finset U, C.card ≤ 2 ∧ ∀ e ∈ Y, ∃ c ∈ C, c ∈ e := by
  classical
  let side : U → Bool := fun u => decide (col u = 0)
  let H' : SimpleGraph (Bool × U) :=
    { Adj := fun p q => s(p.2, q.2) ∈ Y ∧ p.1 = side p.2 ∧ q.1 = side q.2
      symm := ⟨fun p q h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun p h => (hY h.1 : H.Adj p.2 p.2).ne rfl⟩ }
  have hside : ∀ u v, H.Adj u v → side u ≠ side v := by
    intro u v h e
    have hc := hcol u v h
    simp only [side] at e
    revert hc e; generalize col u = a; generalize col v = b; revert a b; decide
  have hbip : ∀ a u b v, H'.Adj (a, u) (b, v) → a ≠ b := by
    rintro a u b v ⟨h, ha, hb⟩
    simp only at ha hb; subst ha; subst hb
    exact hside u v (hY h)
  have hk := konig H' hbip
  -- matching number at most two
  have hm : matchingNumber H' ≤ 2 := by
    unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨-, hMe, hMd⟩ := hM
    by_contra hc
    push Not at hc
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hc
    -- project the three edges
    have proj : ∀ f ∈ M, ∃ u v, f = s((side u, u), (side v, v)) ∧ s(u, v) ∈ Y := by
      intro f hf
      have := hMe f hf
      induction f using Sym2.ind with
      | _ p q =>
      obtain ⟨hy, hp, hq⟩ := this
      refine ⟨p.2, q.2, ?_, hy⟩
      rw [← hp, ← hq]
    obtain ⟨u₁, v₁, rfl, hy₁⟩ := proj f₁ hf₁
    obtain ⟨u₂, v₂, rfl, hy₂⟩ := proj f₂ hf₂
    obtain ⟨u₃, v₃, rfl, hy₃⟩ := proj f₃ hf₃
    have disj : ∀ a b c d, s((side a, a), (side b, b)) ∈ M → s((side c, c), (side d, d)) ∈ M →
        s((side a, a), (side b, b)) ≠ s((side c, c), (side d, d)) → ∀ z, z ∈ s(a, b) → z ∉ s(c, d) := by
      intro a b c d h1 h2 hne z hz hz'
      apply hMd _ h1 _ h2 hne (side z, z)
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · rcases Sym2.mem_iff.mp hz' with rfl | rfl <;> simp
    exact h3 ⟨_, _, _, hy₁, hy₂, hy₃, disj _ _ _ _ hf₁ hf₂ h12, disj _ _ _ _ hf₁ hf₃ h13,
      disj _ _ _ _ hf₂ hf₃ h23⟩
  have hv : vcNumber H' ≤ 2 := hk ▸ hm
  unfold vcNumber at hv
  obtain ⟨C', hC'vc, hC'card⟩ := Nat.find_spec
    (⟨_, Finset.univ, isVC_univ H', rfl⟩ : ∃ n, ∃ C : Finset (Bool × U), IsVC H' C ∧ C.card = n)
  refine ⟨C'.image Prod.snd, (Finset.card_image_le).trans (hC'card ▸ hv), fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
  have hadj : H'.Adj (side u, u) (side v, v) := ⟨he, rfl, rfl⟩
  rcases hC'vc _ _ hadj with h | h
  · exact ⟨u, Finset.mem_image.mpr ⟨_, h, rfl⟩, Sym2.mem_mk_left _ _⟩
  · exact ⟨v, Finset.mem_image.mpr ⟨_, h, rfl⟩, Sym2.mem_mk_right _ _⟩
