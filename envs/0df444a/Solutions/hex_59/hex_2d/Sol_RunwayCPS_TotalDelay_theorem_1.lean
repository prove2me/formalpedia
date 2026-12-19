-- Prove2me | solution 1 for RunwayCPS.TotalDelay.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:43:33.774433+00:00
-- url     : https://prove2.me/submissions/3899857d-5174-4333-9a82-46d44c1f16a9

import Mathlib
import Definitions.hex_c4.hex_b0.Def_RunwayCPS_TotalDelay_Network

open RunwayCPS.TotalDelay

namespace P4RWT

variable {n : ℕ}

def fin' (w : List (Fin n)) (d : Fin n) : Fin n := w.getLastD d

theorem last_eq (w : List (Fin n)) (d : Fin n) (h : 0 < w.length) :
    w[w.length - 1]? = some (w.getLastD d) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem shift (I : Instance n) (v : ℕ → List (Fin n)) (hv : IsPathIn I v) (s : ℕ) (d : Fin n) :
    ∀ t, s + t < n → t < min (2 * I.k + 1) (s + t + 1) →
      (v (s + t))[(v (s + t)).length - 1 - t]? = some ((v s).getLastD d) := by
  intro t
  induction t with
  | zero =>
    intro h1 h2
    have hlen := (hv s (by omega)).1.1.1
    simpa using last_eq (v s) d (by rw [hlen]; omega)
  | succ t ih =>
    intro h1 h2
    have hlen := (hv (s + t) (by omega)).1.1.1
    have hlen' := (hv (s + t + 1) (by omega)).1.1.1
    have harc := (hv (s + t) (by omega)).2 (by omega)
    unfold IsArc at harc
    have ih' := ih (by omega) (by omega)
    have e1 : s + (t + 1) = s + t + 1 := by omega
    rw [e1]
    have hidx : (v (s + t + 1)).length - 1 - (t + 1) < min (2 * I.k) (s + t + 1) := by
      rw [hlen']; omega
    have := congrArg (fun l => l[(v (s + t + 1)).length - 1 - (t + 1)]?) harc
    simp only [List.getElem?_take, hidx, if_true, List.getElem?_drop] at this
    rw [this]
    rw [← ih']
    congr 1
    rw [hlen, hlen']
    omega

theorem node_last (I : Instance n) (v : ℕ → List (Fin n)) (hv : IsPathIn I v) (q : Fin n) :
    |(((pathSeq v q : Fin n) : ℕ) : ℤ) - ((q : ℕ) : ℤ)| ≤ (I.k : ℤ) := by
  obtain ⟨⟨hlen, _, hent⟩, _⟩ := (hv q q.2).1
  have hpos : 0 < (v q).length := by rw [hlen]; omega
  have := hent ⟨(v q).length - 1, by omega⟩
  have hl := last_eq (v q) q hpos
  rw [List.getElem?_eq_getElem (by omega)] at hl
  simp only [Option.some.injEq] at hl
  simp only [List.get_eq_getElem, hl] at this
  unfold pathSeq
  have e : ((q : ℕ) : ℤ) + 1 - ((v q).length : ℤ) + (((v q).length - 1 : ℕ) : ℤ) = ((q : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ (v q).length)]
    ring
  rw [e] at this
  exact this

theorem path_bij (I : Instance n) (v : ℕ → List (Fin n)) (hv : IsPathIn I v) :
    Function.Bijective (pathSeq v) := by
  have aux : ∀ q1 q2 : Fin n, (q1 : ℕ) < q2 → pathSeq v q1 = pathSeq v q2 → False := by
    intro q1 q2 hlt heq
    have b1 := abs_le.1 (node_last I v hv q1)
    have b2 := abs_le.1 (node_last I v hv q2)
    rw [heq] at b1
    have hd : (q2 : ℕ) - q1 ≤ 2 * I.k := by omega
    have hsh := shift I v hv q1 q1 ((q2 : ℕ) - q1) (by omega) (by omega)
    have e : (q1 : ℕ) + ((q2 : ℕ) - q1) = (q2 : ℕ) := by omega
    rw [e] at hsh
    have hs := (hv q2 q2.2).1.1
    have hpos : 0 < (v q2).length := by rw [hs.1]; omega
    have hl := last_eq (v q2) q2 hpos
    have h1 : (v q1).getLastD q1 = (v q2).getLastD q2 := heq
    rw [h1, ← hl] at hsh
    have hidx := (List.getElem?_inj (by omega) hs.2.1).1 hsh
    have hL := hs.1
    rw [hL] at hidx
    omega
  rw [← Finite.injective_iff_bijective]
  intro q1 q2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux q1 q2 hlt heq
  · exact aux q2 q1 hlt heq.symm

def ext [NeZero n] (σ : Equiv.Perm (Fin n)) (q : ℕ) : Fin n :=
  if h : q < n then σ ⟨q, h⟩ else default

def win [NeZero n] (k : ℕ) (σ : Equiv.Perm (Fin n)) (s : ℕ) : List (Fin n) :=
  (List.range (min (2 * k + 1) (s + 1))).map
    (fun m => ext σ (s + 1 - min (2 * k + 1) (s + 1) + m))

theorem win_len [NeZero n] (k : ℕ) (σ : Equiv.Perm (Fin n)) (s : ℕ) :
    (win k σ s).length = min (2 * k + 1) (s + 1) := by simp [win]

theorem win_get [NeZero n] (k : ℕ) (σ : Equiv.Perm (Fin n)) (s m : ℕ)
    (hm : m < min (2 * k + 1) (s + 1)) :
    (win k σ s)[m]? = some (ext σ (s + 1 - min (2 * k + 1) (s + 1) + m)) := by
  unfold win
  rw [List.getElem?_map, List.getElem?_range hm]
  rfl

theorem win_get' [NeZero n] (k : ℕ) (σ : Equiv.Perm (Fin n)) (s : ℕ)
    (m : Fin (win k σ s).length) :
    (win k σ s).get m = ext σ (s + 1 - min (2 * k + 1) (s + 1) + m) := by
  have hm : (m : ℕ) < min (2 * k + 1) (s + 1) := lt_of_lt_of_eq m.2 (win_len k σ s)
  have hg := win_get k σ s m hm
  rw [List.getElem?_eq_getElem m.2] at hg
  simp only [Option.some.injEq] at hg
  rw [List.get_eq_getElem, hg]

theorem cps_to_path [NeZero n] (I : Instance n) (σ : Equiv.Perm (Fin n)) (hσ : IsCPS I.k σ)
    (hp : RespectsPrec I.prec σ) :
    IsPathIn I (win I.k σ) ∧ pathSeq (win I.k σ) = ⇑σ := by
  have hlen := win_len I.k σ
  -- position of aircraft x is within k of x
  have hpos : ∀ x : Fin n, |((x : ℕ) : ℤ) - ((σ.symm x : ℕ) : ℤ)| ≤ (I.k : ℤ) := by
    intro x
    have := hσ (σ.symm x)
    simpa using this
  refine ⟨?_, ?_⟩
  · intro s hs
    refine ⟨⟨⟨hlen s, ?_, ?_⟩, ?_⟩, ?_⟩
    · unfold win
      apply List.Nodup.map_on _ (List.nodup_range)
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      unfold ext at hxy
      rw [dif_pos (by omega), dif_pos (by omega)] at hxy
      have := σ.injective hxy
      simp only [Fin.mk.injEq] at this
      omega
    · intro m
      have hm : (m : ℕ) < min (2 * I.k + 1) (s + 1) := lt_of_lt_of_eq m.2 (hlen s)
      rw [win_get']
      unfold ext
      rw [dif_pos (by omega)]
      have := hσ ⟨s + 1 - min (2 * I.k + 1) (s + 1) + m, by omega⟩
      simp only at this
      have hl' : (((win I.k σ s).length : ℕ) : ℤ) = ((min (2 * I.k + 1) (s + 1) : ℕ) : ℤ) := by
        rw [hlen]
      rw [hl']
      have e : ((s : ℤ) + 1 - ((min (2 * I.k + 1) (s + 1) : ℕ) : ℤ) + ((m : ℕ) : ℤ)) =
          (((s + 1 - min (2 * I.k + 1) (s + 1) + m : ℕ)) : ℤ) := by
        push_cast [Nat.cast_sub (min_le_right _ _ : min (2 * I.k + 1) (s + 1) ≤ s + 1)]
        ring
      rw [e]
      exact this
    · intro x y hxy hviol
      have hxy' := hp x y hxy
      -- entries: get m = σ (position)
      have hentry : ∀ m : Fin (win I.k σ s).length,
          σ.symm ((win I.k σ s).get m) =
            ⟨s + 1 - min (2 * I.k + 1) (s + 1) + m, by
              have := lt_of_lt_of_eq m.2 (hlen s); omega⟩ := by
        intro m
        rw [win_get']
        unfold ext
        have := lt_of_lt_of_eq m.2 (hlen s)
        rw [dif_pos (by omega)]
        simp
      have hl' : (((win I.k σ s).length : ℕ) : ℤ) = ((min (2 * I.k + 1) (s + 1) : ℕ) : ℤ) := by
        rw [hlen]
      have hmin : min (2 * I.k + 1) (s + 1) ≤ s + 1 := min_le_right _ _
      rcases hviol with ⟨m1, m2, hm, h1, h2⟩ | ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · have e1 := hentry m1
        have e2 := hentry m2
        rw [h1] at e1
        rw [h2] at e2
        have : ((σ.symm x : Fin n) : ℕ) < (σ.symm y : Fin n) := hxy'
        rw [e1, e2] at this
        simp only at this
        have : (m1 : ℕ) < m2 := hm
        omega
      · have e1 := hentry m
        rw [h1] at e1
        have bx := abs_le.1 (hpos x)
        have : ((σ.symm x : Fin n) : ℕ) < (σ.symm y : Fin n) := hxy'
        rw [e1] at this
        simp only at this
        rw [hl'] at h2
        push_cast [Nat.cast_sub hmin] at h2 this bx
        omega
      · have e1 := hentry m
        rw [h1] at e1
        have bx := abs_le.1 (hpos y)
        have : ((σ.symm x : Fin n) : ℕ) < (σ.symm y : Fin n) := hxy'
        rw [e1] at this
        simp only at this
        rw [hl'] at h2
        push_cast [Nat.cast_sub hmin] at h2 this bx
        omega
    · intro hs1
      unfold IsArc
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_drop]
      split_ifs with hi
      · rw [win_get I.k σ (s + 1) i (by omega), win_get I.k σ s _ (by rw [hlen]; omega)]
        congr 2
        rw [hlen]
        omega
      · rw [List.getElem?_eq_none]
        rw [hlen]; omega
  · funext q
    unfold pathSeq
    have hpos' : 0 < (win I.k σ q).length := by rw [hlen]; omega
    have hl := last_eq (win I.k σ q) q hpos'
    rw [hlen, win_get I.k σ _ _ (by omega)] at hl
    simp only [Option.some.injEq] at hl
    rw [← hl]
    unfold ext
    rw [dif_pos (by omega)]
    congr 1
    ext
    simp only
    omega

theorem path_respects (I : Instance n) (v : ℕ → List (Fin n)) (hv : IsPathIn I v)
    (hprec : ∀ x y : Fin n, (x, y) ∈ I.prec → x ≠ y) :
    RespectsPrec I.prec (Equiv.ofBijective _ (path_bij I v hv)) := by
  intro x y hxy
  set σ := Equiv.ofBijective _ (path_bij I v hv) with hσ
  set a := σ.symm x
  set b := σ.symm y
  have hax : pathSeq v a = x := by
    show σ a = x
    simp [a]
  have hby : pathSeq v b = y := by
    show σ b = y
    simp [b]
  have hab : a ≠ b := by
    intro h
    apply hprec x y hxy
    rw [← hax, ← hby, h]
  by_contra hcon
  have hba : (b : ℕ) < a := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd h hcon
    · exact h
  have bxa := abs_le.1 (node_last I v hv a)
  rw [hax] at bxa
  by_cases hd : (a : ℕ) - b ≤ 2 * I.k
  · -- both in node at stage a, y before x
    have hsh := shift I v hv b b ((a : ℕ) - b) (by omega) (by omega)
    have e : (b : ℕ) + ((a : ℕ) - b) = (a : ℕ) := by omega
    rw [e] at hsh
    have hs := (hv a a.2).1
    have hlen := hs.1.1
    have hpos : 0 < (v a).length := by rw [hlen]; omega
    have hl := last_eq (v a) a hpos
    have hy : (v b).getLastD b = y := hby
    have hx : (v a).getLastD a = x := hax
    rw [hy] at hsh
    rw [hx] at hl
    apply hs.2 x y hxy
    left
    refine ⟨⟨(v a).length - 1 - ((a : ℕ) - b), by omega⟩, ⟨(v a).length - 1, by omega⟩, ?_, ?_, ?_⟩
    · show (v a).length - 1 - ((a : ℕ) - b) < (v a).length - 1
      omega
    · rw [List.get_eq_getElem]
      rw [List.getElem?_eq_getElem (by omega)] at hsh
      simpa using hsh
    · rw [List.get_eq_getElem]
      rw [List.getElem?_eq_getElem (by omega)] at hl
      simpa using hl
  · -- y at position b < x - k
    have hs := (hv b b.2).1
    have hlen := hs.1.1
    have hpos : 0 < (v b).length := by rw [hlen]; omega
    have hl := last_eq (v b) b hpos
    have hy : (v b).getLastD b = y := hby
    rw [hy] at hl
    apply hs.2 x y hxy
    right; left
    refine ⟨⟨(v b).length - 1, by omega⟩, ?_, ?_⟩
    · rw [List.get_eq_getElem]
      rw [List.getElem?_eq_getElem (by omega)] at hl
      simpa using hl
    · show ((b : ℕ) : ℤ) + 1 - ((v b).length : ℤ) + (((v b).length - 1 : ℕ) : ℤ) <
        ((x : ℕ) : ℤ) - (I.k : ℤ)
      push_cast [Nat.cast_sub (by omega : 1 ≤ (v b).length)]
      push_cast at bxa
      omega

end P4RWT

theorem solution {n : ℕ} (I : Instance n)
    (hprec : ∀ x y : Fin n, (x, y) ∈ I.prec → x ≠ y) :
    (∀ σ : Equiv.Perm (Fin n), IsCPS I.k σ → RespectsPrec I.prec σ →
        ∃ v : ℕ → List (Fin n), IsPathIn I v ∧ pathSeq v = ⇑σ) ∧
    (∀ v : ℕ → List (Fin n), IsPathIn I v →
        ∃ σ : Equiv.Perm (Fin n), IsCPS I.k σ ∧ RespectsPrec I.prec σ ∧ pathSeq v = ⇑σ) := by
  refine ⟨?_, ?_⟩
  · intro σ hσ hp
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨fun _ => [], fun s hs => absurd hs (Nat.not_lt_zero _), ?_⟩
      funext q; exact q.elim0
    · haveI : NeZero n := ⟨by omega⟩
      exact ⟨_, P4RWT.cps_to_path I σ hσ hp⟩
  · intro v hv
    refine ⟨Equiv.ofBijective _ (P4RWT.path_bij I v hv), ?_, P4RWT.path_respects I v hv hprec, rfl⟩
    intro p
    exact P4RWT.node_last I v hv p
