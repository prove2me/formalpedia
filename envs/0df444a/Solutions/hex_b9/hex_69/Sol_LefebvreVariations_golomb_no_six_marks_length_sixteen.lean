-- Prove2me | solution 1 for LefebvreVariations.golomb_no_six_marks_length_sixteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:05:44.782318+00:00
-- url     : https://prove2.me/submissions/d43cb268-0054-405e-b944-4ca91ae70607

import Mathlib

/-- Necessary condition for appending a mark `x` above all marks of `l`. -/
def golombNewOk (x : ℕ) (l : List ℕ) : Bool :=
  l.all fun y => l.all fun c => l.all fun d => c == d || x + d != c + y

/-- Can `k` more marks in `[s, 16]` extend `l`, passing `golombNewOk` each time? -/
def golombExt : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, l, s => (List.range' s (17 - s)).any fun x =>
      golombNewOk x l && golombExt k (x :: l) (x + 1)

theorem golombExt_six : golombExt 6 [] 0 = false := by decide +kernel

def GolombP (P : ℕ → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d → a ≠ b → c ≠ d → a + d = c + b → a = c ∧ b = d

theorem golombExt_complete : ∀ (k : ℕ) (l : List ℕ) (s : ℕ) (T : Finset ℕ),
    T.card = k → (∀ t ∈ T, s ≤ t ∧ t ≤ 16) → (∀ y ∈ l, y < s) →
    GolombP (fun z => z ∈ T ∨ z ∈ l) → golombExt k l s = true := by
  intro k
  induction k with
  | zero => intro l s T _ _ _ _; rfl
  | succ k ih =>
    intro l s T hc hT hl hG
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    set x := T.min' hne with hx
    have hxT : x ∈ T := T.min'_mem hne
    have hxs := hT x hxT
    simp only [golombExt, List.any_eq_true, List.mem_range', Bool.and_eq_true]
    refine ⟨x, ⟨x - s, by omega, by omega⟩, ?_, ?_⟩
    · simp only [golombNewOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      intro y hy c hc' d hd
      by_cases hcd : c = d
      · exact Or.inl hcd
      right
      intro h
      have hys := hl y hy
      have hcs := hl c hc'
      have := hG x y c d (Or.inl hxT) (Or.inr hy) (Or.inr hc') (Or.inr hd) (by omega) hcd h
      omega
    · apply ih (x :: l) (x + 1) (T.erase x)
      · rw [Finset.card_erase_of_mem hxT, hc]; rfl
      · intro t ht
        have htT := Finset.mem_of_mem_erase ht
        have htx := Finset.ne_of_mem_erase ht
        have hle : x ≤ t := T.min'_le t htT
        exact ⟨by omega, (hT t htT).2⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hl y hy; omega
      · have hsub : ∀ z, (z ∈ T.erase x ∨ z ∈ x :: l) → (z ∈ T ∨ z ∈ l) := by
          intro z hz
          rcases hz with hz | hz
          · exact Or.inl (Finset.mem_of_mem_erase hz)
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl hxT
            · exact Or.inr hz
        intro a b c d ha hb hc hd
        exact hG a b c d (hsub a ha) (hsub b hb) (hsub c hc) (hsub d hd)

theorem solution :
    ¬ ∃ (ruler : Finset ℕ),
      ruler.card = 6 ∧ (∀ m ∈ ruler, m ≤ 16) ∧
    ∀ a b c d : ℕ, a ∈ ruler → b ∈ ruler → c ∈ ruler → d ∈ ruler →
        a ≠ b → c ≠ d → (a - b : ℤ) = (c - d : ℤ) → a = c ∧ b = d := by
  rintro ⟨R, hc, hR, hG⟩
  have h := golombExt_complete 6 [] 0 R hc (fun t ht => ⟨Nat.zero_le _, hR t ht⟩)
    (by simp) (by
      intro a b c d ha hb hc hd hab hcd h
      simp only [List.not_mem_nil, or_false] at ha hb hc hd
      exact hG a b c d ha hb hc hd hab hcd (by omega))
  rw [golombExt_six] at h
  exact Bool.false_ne_true h
