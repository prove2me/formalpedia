-- Prove2me | solution 1 for EvenCycleTuran.EvenGirth.claim_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:28:49.628318+00:00
-- url     : https://prove2.me/submissions/eb7ccd9b-bcec-40ff-b76d-98a06e0dd7cb

import Mathlib
import Definitions.hex_4e.hex_dd.Def_EvenCycleTuran_EvenGirth_Setting
open SimpleGraph Finset

namespace EvenGirthClaim13

/-- A closed walk `g 0, …, g (n+3) = g 0` on distinct vertices gives a copy of `C_{n+3}`. -/
theorem cyc_not_free {V : Type*} {G : SimpleGraph V} (n : ℕ) (g : ℕ → V)
    (hinj : ∀ a < n + 3, ∀ b < n + 3, g a = g b → a = b) (hc : g (n + 3) = g 0)
    (hadj : ∀ t < n + 3, G.Adj (g t) (g (t + 1))) : ¬ (cycleGraph (n + 3)).Free G := by
  intro h
  have key : ∀ i : Fin (n + 3), G.Adj (g i.val) (g (i + 1).val) := by
    intro i
    rw [Fin.val_add_one]
    split_ifs with hi
    · have : i.val = n + 2 := by rw [hi]; rfl
      rw [this] at *
      have := hadj (n + 2) (by omega)
      rwa [hc] at this
    · exact hadj _ i.2
  apply h
  refine ⟨⟨⟨fun i => g i.val, fun {i j} hij => ?_⟩, fun i j h => Fin.ext (hinj _ i.2 _ j.2 h)⟩⟩
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have : i = j + 1 := by rw [← hij]; abel
    subst this; exact (key j).symm
  · have : j = i + 1 := by rw [← hij]; abel
    subst this; exact key i

/-- `p 0, …, p m` is a path of `m` edges. -/
def IsP {V : Type*} (G : SimpleGraph V) (p : ℕ → V) (m : ℕ) : Prop :=
  (∀ a ≤ m, ∀ b ≤ m, p a = p b → a = b) ∧ ∀ i < m, G.Adj (p i) (p (i + 1))

/-- Two paths from a common start that differ at the second vertex and meet at their ends
close a cycle of length between 3 and the sum of their lengths. -/
theorem core {V : Type*} {G : SimpleGraph V} (p p' : ℕ → V) (m m' : ℕ)
    (hp : IsP G p m) (hp' : IsP G p' m') (h0 : p 0 = p' 0) (h1 : p 1 ≠ p' 1)
    (hm : 1 ≤ m) (hend : p m = p' m') :
    ∃ c, 3 ≤ c ∧ c ≤ m + m' ∧ ¬ (cycleGraph c).Free G := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ j ≤ m ∧ ∃ k ≤ m', p j = p' k := ⟨m, hm, le_rfl, m', le_rfl, hend⟩
  obtain ⟨hj1, hjm, k, hkm, hjk⟩ := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hmin : ∀ t, 1 ≤ t → t < j → ∀ s ≤ m', p t ≠ p' s := by
    intro t ht1 htj s hs he
    exact Nat.find_min hex htj ⟨ht1, by omega, s, hs, he⟩
  have hk1 : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, ← h0] at hjk
    have := hp.1 j hjm 0 (Nat.zero_le _) hjk
    omega
  have hc3 : 3 ≤ j + k := by
    by_contra hc
    have : j = 1 ∧ k = 1 := by omega
    obtain ⟨hj, hk⟩ := this
    rw [hj, hk] at hjk
    exact h1 hjk
  set g : ℕ → V := fun t => if t ≤ j then p t else p' (j + k - t) with hg
  obtain ⟨n, hn⟩ : ∃ n, j + k = n + 3 := ⟨j + k - 3, by omega⟩
  refine ⟨j + k, hc3, by omega, ?_⟩
  rw [hn]
  apply cyc_not_free n g
  · intro a ha b hb hab
    simp only [hg] at hab
    split_ifs at hab with h1a h1b h1b
    · exact hp.1 a (by omega) b (by omega) hab
    · -- p a = p' (j+k-b), with 1 ≤ j+k-b ≤ k-1
      exfalso
      rcases Nat.eq_zero_or_pos a with ha0 | ha0
      · subst ha0
        rw [h0] at hab
        have := hp'.1 0 (Nat.zero_le _) (j + k - b) (by omega) hab
        omega
      · rcases lt_or_eq_of_le h1a with hlt | heq
        · exact hmin a ha0 hlt (j + k - b) (by omega) hab
        · subst heq
          rw [hjk] at hab
          have := hp'.1 k hkm (j + k - b) (by omega) hab
          omega
    · exfalso
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · subst hb0
        rw [h0] at hab
        have := hp'.1 0 (Nat.zero_le _) (j + k - a) (by omega) hab.symm
        omega
      · rcases lt_or_eq_of_le h1b with hlt | heq
        · exact hmin b hb0 hlt (j + k - a) (by omega) hab.symm
        · subst heq
          rw [hjk] at hab
          have := hp'.1 k hkm (j + k - a) (by omega) hab.symm
          omega
    · have := hp'.1 _ (by omega) _ (by omega) hab
      omega
  · simp only [hg]
    rw [if_neg (by omega), if_pos (Nat.zero_le _), ← hn, Nat.sub_self, h0]
  · intro t ht
    simp only [hg]
    by_cases ht1 : t + 1 ≤ j
    · rw [if_pos (by omega), if_pos ht1]
      exact hp.2 t (by omega)
    · rw [if_neg ht1]
      by_cases htj : t = j
      · rw [htj, if_pos le_rfl, hjk]
        have := hp'.2 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at this
        rw [show j + k - (j + 1) = k - 1 by omega]
        exact this.symm
      · rw [if_neg (by omega)]
        have := hp'.2 (j + k - (t + 1)) (by omega)
        rw [show j + k - (t + 1) + 1 = j + k - t by omega] at this
        exact this.symm

/-- In a graph with no cycle of length `3, …, 2l-1`, paths of the same length `m < l` with the
same ends coincide. -/
theorem unique {V : Type*} {G : SimpleGraph V} (l : ℕ)
    (hG : EvenCycleTuran.C4Count.CycleFree (Set.Icc 3 (2 * l - 1)) G) :
    ∀ m, m < l → ∀ p p' : ℕ → V, IsP G p m → IsP G p' m → p 0 = p' 0 → p m = p' m →
      ∀ t ≤ m, p t = p' t := by
  intro m
  induction m with
  | zero => intro _ p p' _ _ h0 _ t ht; rw [Nat.le_zero.mp ht]; exact h0
  | succ m ih =>
    intro hml p p' hp hp' h0 hend t ht
    by_cases h1 : p 1 = p' 1
    · rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact h0
      · have hq : ∀ q : ℕ → V, IsP G q (m + 1) → IsP G (fun s => q (s + 1)) m := by
          intro q hq
          refine ⟨fun a ha b hb hab => ?_, fun i hi => hq.2 (i + 1) (by omega)⟩
          have := hq.1 (a + 1) (by omega) (b + 1) (by omega) hab
          omega
        have := ih (by omega) (fun s => p (s + 1)) (fun s => p' (s + 1)) (hq p hp) (hq p' hp')
          (by simpa using h1) (by simpa using hend) (t - 1) (by omega)
        simpa [show t - 1 + 1 = t by omega] using this
    · exfalso
      obtain ⟨c, hc3, hcle, hc⟩ := core p p' (m + 1) (m + 1) hp hp' h0 h1 (by omega) hend
      exact hc (hG c ⟨hc3, by omega⟩)

/-- Extend a path on `Fin (l+1)` to `ℕ`. -/
def ext {V : Type*} (l : ℕ) (q : Fin (l + 1) → V) (d : V) : ℕ → V :=
  fun t => if h : t ≤ l then q ⟨t, by omega⟩ else d

theorem ext_val {V : Type*} (l : ℕ) (q : Fin (l + 1) → V) (d : V) (i : Fin (l + 1)) :
    ext l q d i.val = q i := by
  simp [ext, Nat.lt_succ_iff.mp i.2]

/-- Two `u`–`v` paths of length `l` through the same vertex at the same inner position agree. -/
theorem eq_of_meet {V : Type*} {G : SimpleGraph V} (l : ℕ)
    (hG : EvenCycleTuran.C4Count.CycleFree (Set.Icc 3 (2 * l - 1)) G) (u v : V)
    (q q' : Fin (l + 1) → V) (hq : EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q)
    (hq' : EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q') (i : Fin (l + 1))
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last l) (hqi : q i = q' i) : q = q' := by
  have hi1 : 1 ≤ i.val := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact absurd (Fin.ext h) hi0
    · exact h
  have hil' : i.val < l := by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with h | h
    · exact h
    · exact absurd (Fin.ext h) hil
  set P := ext l q u
  set P' := ext l q' u
  have hP : ∀ (r : Fin (l + 1) → V), EvenCycleTuran.EvenGirth.IsPathOfLength G l u v r →
      ∀ a b : ℕ, a ≤ b → b ≤ l → IsP G (fun s => ext l r u (a + s)) (b - a) := by
    intro r hr a b hab hb
    refine ⟨fun x hx y hy hxy => ?_, fun s hs => ?_⟩
    · have := hr.1 (a₁ := ⟨a + x, by omega⟩) (a₂ := ⟨a + y, by omega⟩)
        (by simpa [ext, show a + x ≤ l by omega, show a + y ≤ l by omega] using hxy)
      simp [Fin.ext_iff] at this
      exact this
    · have := hr.2.2.2 ⟨a + s, by omega⟩
      simpa [ext, show a + s ≤ l by omega, show a + (s + 1) ≤ l by omega, show a + s < l by omega, ← add_assoc] using this
  have pre := unique l hG i.val (by omega) (fun s => P (0 + s)) (fun s => P' (0 + s))
    (by simpa using hP q hq 0 i.val (Nat.zero_le _) (by omega))
    (by simpa using hP q' hq' 0 i.val (Nat.zero_le _) (by omega))
    (by simp [P, P', ext, hq.2.1, hq'.2.1])
    (by simpa [P, P'] using (show ext l q u i.val = ext l q' u i.val by
      rw [ext_val, ext_val, hqi]))
  have suf := unique l hG (l - i.val) (by omega) (fun s => P (i.val + s)) (fun s => P' (i.val + s))
    (hP q hq i.val l (by omega) le_rfl) (hP q' hq' i.val l (by omega) le_rfl)
    (by simpa [P, P'] using (show ext l q u i.val = ext l q' u i.val by
      rw [ext_val, ext_val, hqi]))
    (by
      simp only [P, P', show i.val + (l - i.val) = l by omega]
      have h1 := ext_val l q u (Fin.last l)
      have h2 := ext_val l q' u (Fin.last l)
      simp only [Fin.val_last] at h1 h2
      rw [h1, h2, hq.2.2.1, hq'.2.2.1])
  funext t
  rw [← ext_val l q u t, ← ext_val l q' u t]
  by_cases ht : t.val ≤ i.val
  · simpa using pre t.val ht
  · have := suf (t.val - i.val) (by omega)
    simpa [show i.val + (t.val - i.val) = t.val by omega] using this

end EvenGirthClaim13

open EvenGirthClaim13 in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) (hl : 2 ≤ l)
    (hG : EvenCycleTuran.C4Count.CycleFree (Set.Icc 3 (2 * l - 1)) G)
    (u v : V) (huv : EvenCycleTuran.EvenGirth.IsFatPair G l u v) (X : Finset V) (hX : #X ≤ 4 * l) :
    ∃ q : Fin (l + 1) → V, EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q ∧
      ∀ i : Fin (l + 1), q i ∈ X → i = 0 ∨ i = Fin.last l := by
  classical
  by_contra hcon
  push Not at hcon
  -- every path has an inner vertex in X
  have hbad : ∀ q : {q : Fin (l + 1) → V // EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q},
      ∃ i : Fin (l + 1), q.1 i ∈ X ∧ i ≠ 0 ∧ i ≠ Fin.last l := fun q => hcon q.1 q.2
  choose f hf using hbad
  let F : {q : Fin (l + 1) → V // EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q} → V × ℕ :=
    fun q => (q.1 (f q), (f q).val - 1)
  have hmaps : ∀ q ∈ (univ : Finset {q : Fin (l + 1) → V //
      EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q}), F q ∈ X ×ˢ range (l - 1) := by
    intro q _
    obtain ⟨hX', h0, hL⟩ := hf q
    have h1 : 1 ≤ (f q).val := by
      rcases Nat.eq_zero_or_pos (f q).val with h | h
      · exact absurd (Fin.ext h) h0
      · exact h
    have h2 : (f q).val < l := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (f q).2) with h | h
      · exact h
      · exact absurd (Fin.ext h) hL
    simp only [F, mem_product, mem_range]
    exact ⟨hX', by omega⟩
  have hinj : Set.InjOn F (univ : Finset {q : Fin (l + 1) → V //
      EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q}) := by
    intro q _ q' _ hqq
    simp only [F, Prod.mk.injEq] at hqq
    obtain ⟨hv, hi⟩ := hqq
    obtain ⟨_, h0, hL⟩ := hf q
    obtain ⟨_, h0', hL'⟩ := hf q'
    have hpos : ∀ i : Fin (l + 1), i ≠ 0 → 1 ≤ i.val := fun i hi => by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · exact absurd (Fin.ext h) hi
      · exact h
    have hfi : f q = f q' := Fin.ext (by have := hpos _ h0; have := hpos _ h0'; omega)
    rw [← hfi] at hv
    exact Subtype.ext (eq_of_meet l hG u v q.1 q'.1 q.2 q'.2 (f q) h0 hL hv)
  have hcard := card_le_card_of_injOn F hmaps hinj
  rw [card_product, card_range, card_univ] at hcard
  have hfat : 4 * l ^ 2 ≤ Fintype.card
      {q : Fin (l + 1) → V // EvenCycleTuran.EvenGirth.IsPathOfLength G l u v q} := by
    have := huv
    unfold EvenCycleTuran.EvenGirth.IsFatPair EvenCycleTuran.EvenGirth.pathCount at this
    convert this
  have : #X * (l - 1) ≤ 4 * l * (l - 1) := Nat.mul_le_mul_right _ hX
  have : 4 * l * (l - 1) < 4 * l ^ 2 := by
    rcases l with _ | l
    · omega
    · simp only [Nat.add_sub_cancel]; nlinarith
  omega
