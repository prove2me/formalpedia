-- Prove2me | solution 1 for MultiIssueMediation.part_i
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-01T11:10:20.133466+00:00
-- url     : https://prove2.me/submissions/24cae1fe-6912-49e0-8a51-2fd954422faf

import Mathlib
import Definitions.hex_d7.hex_22.Def_MultiIssueMediation_MediationRule

open MultiIssueMediation

namespace MIMPartI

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


/-- `stdOrd` between two explicit pairs, unfolded without any simplification. -/
lemma stdOrd_mk {m : ℕ} (i : Negotiator) (t : Fin m) (x y x' y' : Option (Fin m)) :
    stdOrd i t (x, y) (x', y') ↔ (xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧
      (pscore i y' < pscore i y ∨ (pscore i y' = pscore i y ∧ pscore i x' ≤ pscore i x)))) :=
  Iff.rfl

lemma xcat_one_of_le {m : ℕ} {t a : Fin m} (h : a.val ≤ t.val) :
    xcat Negotiator.one t (some a) = 2 := by
  show (if a.val ≤ t.val then 2 else 0) = 2
  rw [if_pos h]

lemma xcat_two_of_le {m : ℕ} {t a : Fin m} (h : t.val ≤ a.val) :
    xcat Negotiator.two t (some a) = 2 := by
  show (if t.val ≤ a.val then 2 else 0) = 2
  rw [if_pos h]

/-! ### Individual rationality and efficiency -/

/-- A bundle that differs from `f_{ℓ,j}` and weakly improves both issues for both negotiators is
strictly preferred by every consistent ordering (monotonicity), contradicting efficiency. -/
lemma improve_contra {m : ℕ} {f : MediationRule m} (hE : Efficient f) {ℓ j : Fin m}
    {x0 y0 : Option (Fin m)} (hf : f ℓ j = (x0, y0)) (x y : Option (Fin m))
    (hne : (x, y) ≠ (x0, y0))
    (hx1 : issueXPrefers Negotiator.one ℓ x x0 ∨ x = x0)
    (hy1 : issueYPrefers Negotiator.one y y0 ∨ y = y0)
    (hx2 : issueXPrefers Negotiator.two j x x0 ∨ x = x0)
    (hy2 : issueYPrefers Negotiator.two y y0 ∨ y = y0) : False := by
  apply hE
  refine ⟨ℓ, j, (x, y), ?_, Negotiator.one, stdOrd Negotiator.one ℓ,
    stdOrd_consistent Negotiator.one ℓ, ?_⟩
  · intro i R hR
    have hR' : IsConsistentOrdering i (typeAt i ℓ j) R := hR
    rw [hf]
    cases i
    · exact (hR'.monotonicity x x0 y y0 hne hx1 hy1).1
    · exact (hR'.monotonicity x x0 y y0 hne hx2 hy2).1
  · rw [hf]
    exact (stdOrd_consistent Negotiator.one ℓ).monotonicity x x0 y y0 hne hx1 hy1



/-! ### Above the diagonal -/

/-- Above the diagonal (`ℓ < j`): `f_{ℓ,j} = (o_X, y)` with `y ≠ o_Y`. No alternative is
acceptable to both types, so IR with the standard orderings forces `o_X`, and efficiency
excludes `o_Y`. -/
lemma above_shape {m : ℕ} {f : MediationRule m} (hE : Efficient f)
    (hIR : IndividuallyRational f) {ℓ j : Fin m} (hlj : ℓ < j) :
    ∃ c : Fin m, f ℓ j = (none, some c) := by
  have h1 : stdOrd Negotiator.one ℓ (f ℓ j) (none, none) :=
    hIR Negotiator.one ℓ j (stdOrd Negotiator.one ℓ) (stdOrd_consistent Negotiator.one ℓ)
  have h2 : stdOrd Negotiator.two j (f ℓ j) (none, none) :=
    hIR Negotiator.two ℓ j (stdOrd Negotiator.two j) (stdOrd_consistent Negotiator.two j)
  obtain ⟨x, y, hfx⟩ : ∃ x y : Option (Fin m), f ℓ j = (x, y) := ⟨(f ℓ j).1, (f ℓ j).2, rfl⟩
  rw [hfx, stdOrd_mk] at h1 h2
  rw [Fin.lt_def] at hlj
  rcases x with _ | a
  · rcases y with _ | c
    · exfalso
      exact improve_contra hE hfx none (some ℓ) (by simp) (Or.inr rfl) (Or.inl trivial)
        (Or.inr rfl) (Or.inl trivial)
    · exact ⟨c, hfx⟩
  · exfalso
    have n1 : xcat Negotiator.one ℓ (none : Option (Fin m)) = 1 := rfl
    have n2 : xcat Negotiator.two j (none : Option (Fin m)) = 1 := rfl
    have c1 := xcat_one ℓ a
    have c2 := xcat_two j a
    omega

lemma none_le_one {m : ℕ} {t c c' : Fin m}
    (h : stdOrd Negotiator.one t (none, some c) (none, some c')) : c.val ≤ c'.val := by
  rw [stdOrd_mk] at h
  have pc : pscore Negotiator.one (some c) = m - c.val := rfl
  have pc' : pscore Negotiator.one (some c') = m - c'.val := rfl
  have hc := c.isLt
  have hc' := c'.isLt
  omega

lemma none_le_two {m : ℕ} {t c c' : Fin m}
    (h : stdOrd Negotiator.two t (none, some c) (none, some c')) : c'.val ≤ c.val := by
  rw [stdOrd_mk] at h
  have pc : pscore Negotiator.two (some c) = c.val + 1 := rfl
  have pc' : pscore Negotiator.two (some c') = c'.val + 1 := rfl
  omega

end MIMPartI

open MIMPartI in
theorem solution {m : ℕ} (hm : 2 ≤ m) (f : MediationRule m) (hE : Efficient f)
    (hIR : IndividuallyRational f) (hSP : StrategyProof f) :
    ∃ y : Option (Fin m), y ≠ none ∧ ∀ ℓ j : Fin m, ℓ < j → f ℓ j = (none, y) := by
  have hshape : ∀ ℓ j : Fin m, ℓ < j → ∃ c : Fin m, f ℓ j = (none, some c) :=
    fun ℓ j h => above_shape hE hIR h
  -- Negotiator 1's strategy-proofness: constant down each column above the diagonal.
  have hcol : ∀ ℓ ℓ' j : Fin m, ℓ < j → ℓ' < j → f ℓ j = f ℓ' j := by
    intro ℓ ℓ' j h h'
    obtain ⟨c, hc⟩ := hshape ℓ j h
    obtain ⟨c', hc'⟩ := hshape ℓ' j h'
    have e1 : stdOrd Negotiator.one ℓ (f ℓ j) (f ℓ' j) :=
      hSP.1 ℓ ℓ' j (stdOrd Negotiator.one ℓ) (stdOrd_consistent Negotiator.one ℓ)
    have e2 : stdOrd Negotiator.one ℓ' (f ℓ' j) (f ℓ j) :=
      hSP.1 ℓ' ℓ j (stdOrd Negotiator.one ℓ') (stdOrd_consistent Negotiator.one ℓ')
    rw [hc, hc'] at e1 e2
    have i1 := none_le_one e1
    have i2 := none_le_one e2
    rw [hc, hc', Fin.ext (show c.val = c'.val by omega)]
  -- Negotiator 2's strategy-proofness: constant along each row above the diagonal.
  have hrow : ∀ ℓ j j' : Fin m, ℓ < j → ℓ < j' → f ℓ j = f ℓ j' := by
    intro ℓ j j' h h'
    obtain ⟨c, hc⟩ := hshape ℓ j h
    obtain ⟨c', hc'⟩ := hshape ℓ j' h'
    have e1 : stdOrd Negotiator.two j (f ℓ j) (f ℓ j') :=
      hSP.2 ℓ j j' (stdOrd Negotiator.two j) (stdOrd_consistent Negotiator.two j)
    have e2 : stdOrd Negotiator.two j' (f ℓ j') (f ℓ j) :=
      hSP.2 ℓ j' j (stdOrd Negotiator.two j') (stdOrd_consistent Negotiator.two j')
    rw [hc, hc'] at e1 e2
    have i1 := none_le_two e1
    have i2 := none_le_two e2
    rw [hc, hc', Fin.ext (show c.val = c'.val by omega)]
  -- Every cell above the diagonal connects to the cell `(0, 1)` through row `0`.
  obtain ⟨z, hz⟩ : ∃ z : Fin m, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin m, o.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hzo : z < o := by
    rw [Fin.lt_def]
    omega
  obtain ⟨c0, hc0⟩ := hshape z o hzo
  refine ⟨some c0, by simp, ?_⟩
  intro ℓ j hlj
  have hzj : z < j := by
    rw [Fin.lt_def] at hlj ⊢
    omega
  rw [hcol ℓ z j hlj hzj, hrow z j o hzj hzo, hc0]
