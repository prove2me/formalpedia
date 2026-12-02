-- Prove2me | solution 1 for MultiIssueMediation.adjacent_individuallyRational_efficient
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-01T10:20:04.439043+00:00
-- url     : https://prove2.me/submissions/d2b4ef20-a38c-496e-9cfc-19257b8c518b

import Mathlib
import Definitions.hex_c0.hex_e2.Def_MultiIssueMediation_AdjacentRule

open MultiIssueMediation

namespace MIMAdjacentIRE

/-! ### Shape of an adjacent rule on and below the diagonal -/

/-- On and below the diagonal an adjacent rule selects a logrolling bundle `b_k` with
`j ≤ k ≤ ℓ` (induction on `ℓ - j`, using clauses (ii) and (iii)). -/
lemma below_diag {m : ℕ} (f : MediationRule m)
    (prec : logrollBundles m → logrollBundles m → Prop)
    (hdiag : ∀ ℓ : Fin m, f ℓ ℓ = logrollBundle ℓ) (hadj : AdjacencyClause f prec) :
    ∀ d : ℕ, ∀ j ℓ : Fin m, ℓ.val = j.val + d →
      ∃ k : Fin m, j ≤ k ∧ k ≤ ℓ ∧ f ℓ j = logrollBundle k := by
  intro d
  induction d with
  | zero =>
    intro j ℓ h
    have hjl : ℓ = j := Fin.ext (by simpa using h)
    subst hjl
    exact ⟨_, le_rfl, le_rfl, hdiag _⟩
  | succ d ih =>
    intro j ℓ h
    have hℓm := ℓ.isLt
    let p : Fin m := ⟨ℓ.val - 1, by omega⟩
    let q : Fin m := ⟨j.val + 1, by omega⟩
    have hjl : j < ℓ := by rw [Fin.lt_def]; omega
    have hp : p.val + 1 = ℓ.val := show ℓ.val - 1 + 1 = ℓ.val by omega
    have hq : q.val = j.val + 1 := rfl
    obtain ⟨k1, hk1j, hk1p, hf1⟩ := ih j p (show ℓ.val - 1 = j.val + d by omega)
    obtain ⟨k2, hk2q, hk2l, hf2⟩ := ih q ℓ (show ℓ.val = j.val + 1 + d by omega)
    obtain ⟨a, b, ha, hb, hab, -, -⟩ := hadj ℓ j p q hjl hp hq
    rw [Fin.le_def] at hk1j hk1p hk2q hk2l
    rcases hab with h' | h'
    · exact ⟨k1, Fin.le_def.2 hk1j, Fin.le_def.2 (by omega), h'.trans (ha.symm.trans hf1)⟩
    · exact ⟨k2, Fin.le_def.2 (by omega), Fin.le_def.2 hk2l, h'.trans (hb.symm.trans hf2)⟩

/-! ### An explicit consistent ordering for every type -/

/-- Category of an issue-`X` alternative for type `t` of negotiator `i`: acceptable `2`, the
outside option `1`, unacceptable `0`. -/
def xcat {m : ℕ} (i : Negotiator) (t : Fin m) : Option (Fin m) → ℕ
  | none => 1
  | some a => match i with
    | .one => if a.val ≤ t.val then 2 else 0
    | .two => if t.val ≤ a.val then 2 else 0

/-- Public score of an alternative for negotiator `i` (larger is better); outside option `0`. -/
def pscore {m : ℕ} (i : Negotiator) : Option (Fin m) → ℕ
  | none => 0
  | some a => match i with
    | .one => m - a.val
    | .two => a.val + 1

/-- Lexicographic comparison `(c, u, v) ≥ (c', u', v')`. -/
def lexGE (c u v c' u' v' : ℕ) : Prop :=
  c' < c ∨ (c' = c ∧ (u' < u ∨ (u' = u ∧ v' ≤ v)))

/-- The standard ordering of type `t` of negotiator `i`: compare the category of `x`, then the
public score of `y`, then the public score of `x`. -/
def stdOrd {m : ℕ} (i : Negotiator) (t : Fin m) (b b' : Bundle m) : Prop :=
  lexGE (xcat i t b.1) (pscore i b.2) (pscore i b.1) (xcat i t b'.1) (pscore i b'.2)
    (pscore i b'.1)

lemma xcat_le_two {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    xcat i t x ≤ 2 := by
  rcases x with _ | a
  · show 1 ≤ 2
    omega
  · cases i <;> simp only [xcat] <;> split_ifs <;> omega

lemma xcat_some_ne_one {m : ℕ} (i : Negotiator) (t : Fin m) (a : Fin m) :
    xcat i t (some a) ≠ 1 := by
  cases i <;> simp only [xcat] <;> split_ifs <;> omega

/-- The two possible categories of an alternative for negotiator 1, in `omega`-ready form. -/
lemma xcat_one {m : ℕ} (t a : Fin m) :
    (a.val ≤ t.val ∧ xcat .one t (some a) = 2) ∨ (t.val < a.val ∧ xcat .one t (some a) = 0) := by
  by_cases h : a.val ≤ t.val
  · refine Or.inl ⟨h, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 0
    rw [if_neg h]

/-- The two possible categories of an alternative for negotiator 2, in `omega`-ready form. -/
lemma xcat_two {m : ℕ} (t a : Fin m) :
    (t.val ≤ a.val ∧ xcat .two t (some a) = 2) ∨ (a.val < t.val ∧ xcat .two t (some a) = 0) := by
  by_cases h : t.val ≤ a.val
  · refine Or.inl ⟨h, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 0
    rw [if_neg h]

lemma acc_iff {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    x ∈ acceptable i t ↔ xcat i t x = 2 := by
  rcases x with _ | a
  · exact ⟨fun h => (h : False).elim, fun h => by simp [xcat] at h⟩
  · cases i
    · change a ≤ t ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]
    · change t ≤ a ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]

/-- A strict improvement on issue `X` raises the category, or keeps it and raises the score. -/
lemma x_mono {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (h : issueXPrefers i t x x') :
    xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧ pscore i x' < pscore i x) := by
  rcases x with _ | a <;> rcases x' with _ | b
  · exact (h : False).elim
  · have hb := b.isLt
    cases i
    · have h' : ¬ b.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : ¬ t.val ≤ b.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    cases i
    · have h' : a.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : t.val ≤ a.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega
    · have h' : b.val < a.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega

/-- A strict improvement on issue `Y` raises the score. -/
lemma y_mono {m : ℕ} (i : Negotiator) (y y' : Option (Fin m)) (h : issueYPrefers i y y') :
    pscore i y' < pscore i y := by
  rcases y with _ | a <;> rcases y' with _ | b
  · exact (h : False).elim
  · exact (h : False).elim
  · have ha := a.isLt
    cases i <;> simp only [pscore] <;> omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [pscore]
      omega
    · have h' : b.val < a.val := h
      simp only [pscore]
      omega

/-- The deal-breaker comparison is decided by the category alone. -/
lemma xcat_lt_of_db {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (hx : x ∈ acceptable i t ∨ x = none) (hx' : x' ∉ acceptable i t) (hne : x ≠ x') :
    xcat i t x' < xcat i t x := by
  have h2 : xcat i t x' ≠ 2 := fun h => hx' ((acc_iff i t x').2 h)
  have hle := xcat_le_two i t x'
  rcases hx with hx | rfl
  · have := (acc_iff i t x).1 hx
    omega
  · rcases x' with _ | b
    · exact absurd rfl hne
    · have h1 := xcat_some_ne_one i t b
      show xcat i t (some b) < 1
      omega

/-- The standard ordering is a consistent ordering (Definition 1). -/
lemma stdOrd_consistent {m : ℕ} (i : Negotiator) (t : Fin m) :
    IsConsistentOrdering i t (stdOrd i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b b'
    simp only [stdOrd, lexGE]
    omega
  · intro b b' b'' h1 h2
    simp only [stdOrd, lexGE] at h1 h2 ⊢
    omega
  · intro x x' y y' hne hx hy
    have hX := hx.imp (x_mono i t x x') id
    have hY := hy.imp (y_mono i y y') id
    simp only [StrictlyPrefers, stdOrd, lexGE]
    rcases hX with hX | rfl <;> rcases hY with hY | rfl
    · omega
    · omega
    · omega
    · exact absurd rfl hne
  · intro x x' y y' _ _ hx hx' hne
    simp only [stdOrd, lexGE]
    exact Or.inl (xcat_lt_of_db i t x x' hx hx' hne)
  · intro x x' hx hx' hpref
    rcases x with _ | a
    · exact absurd hx (fun h => h)
    rcases x' with _ | b
    · exact absurd hx' (fun h => h)
    have hca := (acc_iff i t (some a)).1 hx
    have hcb := (acc_iff i t (some b)).1 hx'
    have ha := a.isLt
    have hb := b.isLt
    have hlog : ∀ c : Fin m, logroll (some c) = some c.rev := fun _ => rfl
    -- `xcat` and `pscore` stay opaque for `omega`; their values are supplied as equations.
    simp only [stdOrd, lexGE, hlog]
    cases i
    · have h' : a.val < b.val := hpref
      have e1 : pscore Negotiator.one (some a.rev) = m - (m - (a.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.one (some b.rev) = m - (m - (b.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      omega
    · have h' : b.val < a.val := hpref
      have e1 : pscore Negotiator.two (some a.rev) = m - (a.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.two (some b.rev) = m - (b.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      omega

/-! ### Only the outcome itself is weakly preferred by both standard orderings -/

lemma eq_of_both_prefer_none {m : ℕ} {ℓ j : Fin m} (hlj : ℓ < j) {a : Fin m}
    {c : Bundle m} (h1 : stdOrd .one ℓ c (none, some a))
    (h2 : stdOrd .two j c (none, some a)) : c = (none, some a) := by
  obtain ⟨x', y'⟩ := c
  have ha := a.isLt
  rw [Fin.lt_def] at hlj
  rcases x' with _ | k'
  · rcases y' with _ | b
    · simp only [stdOrd, lexGE, xcat, pscore] at h1 <;> omega
    · have hb := b.isLt
      simp only [stdOrd, lexGE, xcat, pscore] at h1 h2
      have : b = a := Fin.ext (by omega)
      rw [this]
  · -- `x' = x_k'` would have to be acceptable to both types, but `ℓ < j`.
    simp only [stdOrd, lexGE] at h1 h2
    have n1 : xcat Negotiator.one ℓ (none : Option (Fin m)) = 1 := rfl
    have n2 : xcat Negotiator.two j (none : Option (Fin m)) = 1 := rfl
    exfalso
    rcases xcat_one ℓ k' with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
      rcases xcat_two j k' with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;> omega

lemma eq_of_both_prefer_lb {m : ℕ} {ℓ j k : Fin m} (hjk : j ≤ k) (hkl : k ≤ ℓ)
    {c : Bundle m} (h1 : stdOrd .one ℓ c (logrollBundle k))
    (h2 : stdOrd .two j c (logrollBundle k)) : c = logrollBundle k := by
  obtain ⟨x', y'⟩ := c
  have hk := k.isLt
  rw [Fin.le_def] at hjk hkl
  rcases x' with _ | k'
  · simp only [stdOrd, lexGE, logrollBundle, xcat, hkl, ↓reduceIte] at h1
    omega
  · have hk' := k'.isLt
    rcases y' with _ | b
    · simp only [stdOrd, lexGE, logrollBundle, xcat, pscore, hkl, ↓reduceIte] at h1
      split_ifs at h1 <;> omega
    · have hb := b.isLt
      simp only [stdOrd, lexGE, logrollBundle, xcat, pscore, Fin.val_rev, hjk, hkl,
        ↓reduceIte] at h1 h2
      have key : k'.val = k.val ∧ b.val = m - (k.val + 1) := by
        split_ifs at h1 h2 <;> omega
      simp only [logrollBundle, Prod.mk.injEq, Option.some.injEq]
      exact ⟨Fin.ext key.1, Fin.ext (by rw [Fin.val_rev]; exact key.2)⟩

end MIMAdjacentIRE

open MIMAdjacentIRE in
theorem solution {m : ℕ} (hm : 2 ≤ m) (f : MediationRule m)
    (hf : IsAdjacentRule f) : IndividuallyRational f ∧ Efficient f := by
  obtain ⟨y, hy, prec, -, habove, hdiag, hadj⟩ := hf
  rcases y with _ | a
  · exact absurd rfl hy
  have hbelow : ∀ j ℓ : Fin m, j ≤ ℓ →
      ∃ k : Fin m, j ≤ k ∧ k ≤ ℓ ∧ f ℓ j = logrollBundle k := by
    intro j ℓ hjl
    rw [Fin.le_def] at hjl
    exact below_diag f prec hdiag hadj (ℓ.val - j.val) j ℓ (by omega)
  refine ⟨?_, ?_⟩
  · -- Individual rationality: monotonicity against `(o_X, o_Y)`.
    intro i ℓ j R hR
    have hR' : IsConsistentOrdering i (typeAt i ℓ j) R := hR
    rcases lt_or_ge ℓ j with hlj | hjl
    · rw [habove ℓ j hlj]
      exact (hR'.monotonicity none none (some a) none (by simp) (Or.inr rfl)
        (Or.inl trivial)).1
    · obtain ⟨k, hjk, hkl, hf⟩ := hbelow j ℓ hjl
      rw [hf]
      refine (hR'.monotonicity (some k) none (some k.rev) none (by simp) (Or.inl ?_)
        (Or.inl trivial)).1
      cases i
      · exact (hkl : k ≤ ℓ)
      · exact (hjk : j ≤ k)
  · -- Efficiency: test a dominating bundle against both standard orderings.
    rintro ⟨ℓ, j, c, hall, i, R, hR, hstrict⟩
    have h1 : stdOrd .one ℓ c (f ℓ j) := hall .one (stdOrd .one ℓ) (stdOrd_consistent .one ℓ)
    have h2 : stdOrd .two j c (f ℓ j) := hall .two (stdOrd .two j) (stdOrd_consistent .two j)
    have hc : c = f ℓ j := by
      rcases lt_or_ge ℓ j with hlj | hjl
      · rw [habove ℓ j hlj] at h1 h2 ⊢
        exact eq_of_both_prefer_none hlj h1 h2
      · obtain ⟨k, hjk, hkl, hf⟩ := hbelow j ℓ hjl
        rw [hf] at h1 h2 ⊢
        exact eq_of_both_prefer_lb hjk hkl h1 h2
    subst hc
    exact hstrict.2 hstrict.1
