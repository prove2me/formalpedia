-- Prove2me | solution 1 for SimplifiedQWR.claim_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:55:19.605607+00:00
-- url     : https://prove2.me/submissions/b2498cd5-626b-41f0-916b-2135fc17ae25

import Mathlib
import Definitions.hex_fe.hex_e5.Def_SimplifiedQWR_Trees

open Matrix
open scoped Classical

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SimplifiedQWR
namespace C36

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- the contracting node combinator of `effAux` -/
def N : Option (PTree ι) → Option (PTree ι) → Option (PTree ι)
  | some a, some b => some (PTree.node a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

lemma eff_singleton (lab : ι → Fin ℓ → Bool) (f : ℕ) (i : ι) (d : ℕ) :
    effAux lab f {i} d = some (PTree.leaf i) := by
  have h : ∃ j, ({i} : Finset ι) = {j} := ⟨i, rfl⟩
  have hc : h.choose = i := (Finset.singleton_inj.mp h.choose_spec).symm
  cases f with
  | zero => rw [effAux, dif_pos h, hc]
  | succ f => rw [effAux, dif_pos h, hc]

lemma eff_empty (lab : ι → Fin ℓ → Bool) (f : ℕ) (d : ℕ) :
    effAux lab f (∅ : Finset ι) d = none := by
  have h : ¬ ∃ j, (∅ : Finset ι) = {j} := by
    rintro ⟨j, hj⟩
    exact (Finset.singleton_ne_empty j) hj.symm
  induction f generalizing d with
  | zero => rw [effAux, dif_neg h]
  | succ f ih =>
    rw [effAux, dif_neg h]
    simp only [Finset.filter_empty, ih]

lemma eff_unfold (lab : ι → Fin ℓ → Bool) (f : ℕ) (S : Finset ι) (d : ℕ) :
    effAux lab (f + 1) S d =
      N (effAux lab f (S.filter (fun i => bitAt (lab i) d = false)) (d + 1))
        (effAux lab f (S.filter (fun i => bitAt (lab i) d = true)) (d + 1)) := by
  by_cases h : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := h
    rw [eff_singleton]
    by_cases hb : bitAt (lab i) d = false
    · have h1 : ({i} : Finset ι).filter (fun j => bitAt (lab j) d = false) = {i} := by
        rw [Finset.filter_singleton, if_pos hb]
      have h2 : ({i} : Finset ι).filter (fun j => bitAt (lab j) d = true) = ∅ := by
        rw [Finset.filter_singleton, if_neg (by simp [hb])]
      rw [h1, h2, eff_singleton, eff_empty]
      rfl
    · have hb' : bitAt (lab i) d = true := by simpa using hb
      have h1 : ({i} : Finset ι).filter (fun j => bitAt (lab j) d = false) = ∅ := by
        rw [Finset.filter_singleton, if_neg hb]
      have h2 : ({i} : Finset ι).filter (fun j => bitAt (lab j) d = true) = {i} := by
        rw [Finset.filter_singleton, if_pos hb']
      rw [h1, h2, eff_singleton, eff_empty]
      rfl
  · rw [effAux, dif_neg h]
    dsimp only
    generalize effAux lab f (S.filter (fun i => bitAt (lab i) d = false)) (d + 1) = x
    generalize effAux lab f (S.filter (fun i => bitAt (lab i) d = true)) (d + 1) = y
    cases x <;> cases y <;> rfl

lemma eff_congr (lab lab' : ι → Fin ℓ → Bool) (f : ℕ) :
    ∀ (S : Finset ι) (d : ℕ), (∀ i ∈ S, ∀ j, d ≤ j → bitAt (lab i) j = bitAt (lab' i) j) →
      effAux lab f S d = effAux lab' f S d := by
  induction f with
  | zero =>
    intro S d _
    rw [effAux, effAux]
  | succ f ih =>
    intro S d h
    rw [eff_unfold, eff_unfold]
    have hL : S.filter (fun i => bitAt (lab i) d = false) =
        S.filter (fun i => bitAt (lab' i) d = false) :=
      Finset.filter_congr (fun i hi => by rw [h i hi d le_rfl])
    have hR : S.filter (fun i => bitAt (lab i) d = true) =
        S.filter (fun i => bitAt (lab' i) d = true) :=
      Finset.filter_congr (fun i hi => by rw [h i hi d le_rfl])
    rw [hL, hR]
    rw [ih _ (d + 1) (fun i hi j hj => h i (Finset.mem_of_mem_filter i hi) j (by omega)),
      ih _ (d + 1) (fun i hi j hj => h i (Finset.mem_of_mem_filter i hi) j (by omega))]

/-- the transposition of the coordinates `k`, `k + 1` -/
def sw (k j : ℕ) : ℕ := if j = k then k + 1 else if j = k + 1 then k else j

lemma ls_bit_mem (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) (i : ι)
    (hi : HasPrefix (lab i) s) (j : ℕ) :
    bitAt (localSwap lab s i) j = bitAt (lab i) (sw s.length j) := by
  unfold localSwap
  rw [if_pos hi]
  by_cases hj : j < ℓ
  · rw [bitAt, dif_pos hj]
    rfl
  · rw [bitAt, dif_neg hj]
    have h1 : sw s.length j = j := by
      unfold sw
      rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, bitAt, dif_neg hj]

lemma ls_nmem (lab : ι → Fin ℓ → Bool) (s : List Bool) (i : ι) (hi : ¬ HasPrefix (lab i) s) :
    localSwap lab s i = lab i := by
  unfold localSwap
  rw [if_neg hi]

lemma sw_lt {k j : ℕ} (hj : j < k) : sw k j = j := by
  unfold sw
  rw [if_neg (by omega), if_neg (by omega)]

lemma sw_ge {k j : ℕ} (hj : k + 2 ≤ j) : sw k j = j := by
  unfold sw
  rw [if_neg (by omega), if_neg (by omega)]

lemma sw_k (k : ℕ) : sw k k = k + 1 := by
  unfold sw
  rw [if_pos rfl]

lemma sw_k1 (k : ℕ) : sw k (k + 1) = k := by
  unfold sw
  rw [if_neg (by omega), if_pos rfl]

/-- bits below `|s|` are unchanged by the swap -/
lemma ls_bit_lt (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) (i : ι)
    (j : ℕ) (hj : j < s.length) : bitAt (localSwap lab s i) j = bitAt (lab i) j := by
  by_cases hi : HasPrefix (lab i) s
  · rw [ls_bit_mem lab s hs i hi, sw_lt hj]
  · rw [ls_nmem lab s i hi]

/-- bits from `|s| + 2` on are unchanged by the swap -/
lemma ls_bit_ge (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) (i : ι)
    (j : ℕ) (hj : s.length + 2 ≤ j) : bitAt (localSwap lab s i) j = bitAt (lab i) j := by
  by_cases hi : HasPrefix (lab i) s
  · rw [ls_bit_mem lab s hs i hi, sw_ge hj]
  · rw [ls_nmem lab s i hi]

lemma ls_prefix_iff (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) (i : ι) :
    HasPrefix (localSwap lab s i) s ↔ HasPrefix (lab i) s := by
  unfold HasPrefix
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by rw [← ls_bit_lt lab s hs i j hj]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by rw [ls_bit_lt lab s hs i j hj]; exact h2 j hj⟩

lemma descent (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ)
    (hsub : effSub (localSwap lab s) s = effSub lab s) :
    effTree (localSwap lab s) = effTree lab := by
  set lab' := localSwap lab s with hlab'
  set Ss := Finset.univ.filter (fun i => HasPrefix (lab i) s) with hSs
  have hSs' : Finset.univ.filter (fun i => HasPrefix (lab' i) s) = Ss :=
    Finset.filter_congr (fun i _ => ls_prefix_iff lab s hs i)
  have key : ∀ m d, d + m = s.length → ∀ S : Finset ι,
      (∀ i ∈ S, ∀ j (hj : j < s.length), j < d → bitAt (lab i) j = s[j]) → Ss ⊆ S →
      effAux lab' (ℓ - d) S d = effAux lab (ℓ - d) S d := by
    intro m
    induction m with
    | zero =>
      intro d hd S hS hsub'
      have hd' : d = s.length := by omega
      subst hd'
      have hSeq : S = Ss := by
        apply Finset.Subset.antisymm _ hsub'
        intro i hi
        rw [hSs, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by omega, fun j hj => hS i hi j hj hj⟩
      rw [hSeq]
      have h1 : effSub lab' s = effAux lab' (ℓ - s.length) Ss s.length := by
        unfold effSub
        rw [hSs']
      have h2 : effSub lab s = effAux lab (ℓ - s.length) Ss s.length := by
        unfold effSub
        rfl
      rw [← h1, ← h2, hsub]
    | succ m ih =>
      intro d hd S hS hsub'
      have hdk : d < s.length := by omega
      have hfuel : ℓ - d = (ℓ - (d + 1)) + 1 := by omega
      rw [hfuel, eff_unfold, eff_unfold]
      have hL : S.filter (fun i => bitAt (lab' i) d = false) =
          S.filter (fun i => bitAt (lab i) d = false) :=
        Finset.filter_congr (fun i _ => by rw [hlab', ls_bit_lt lab s hs i d hdk])
      have hR : S.filter (fun i => bitAt (lab' i) d = true) =
          S.filter (fun i => bitAt (lab i) d = true) :=
        Finset.filter_congr (fun i _ => by rw [hlab', ls_bit_lt lab s hs i d hdk])
      rw [hL, hR]
      -- the side containing `Ss` is handled by induction, the other side is untouched
      have hin : ∀ b : Bool, s[d] = b →
          effAux lab' (ℓ - (d + 1)) (S.filter (fun i => bitAt (lab i) d = b)) (d + 1) =
            effAux lab (ℓ - (d + 1)) (S.filter (fun i => bitAt (lab i) d = b)) (d + 1) := by
        intro b hb
        apply ih (d + 1) (by omega)
        · intro i hi j hj hjd
          rw [Finset.mem_filter] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjd with hjd' | hjd'
          · exact hS i hi.1 j hj hjd'
          · subst hjd'
            rw [hi.2, hb]
        · intro i hi
          rw [Finset.mem_filter]
          refine ⟨hsub' hi, ?_⟩
          rw [hSs, Finset.mem_filter] at hi
          rw [hi.2.2 d hdk, hb]
      have hout : ∀ b : Bool, s[d] ≠ b →
          effAux lab' (ℓ - (d + 1)) (S.filter (fun i => bitAt (lab i) d = b)) (d + 1) =
            effAux lab (ℓ - (d + 1)) (S.filter (fun i => bitAt (lab i) d = b)) (d + 1) := by
        intro b hb
        apply eff_congr
        intro i hi j _
        rw [Finset.mem_filter] at hi
        have hni : ¬ HasPrefix (lab i) s := by
          intro hp
          exact hb (by rw [← hp.2 d hdk, hi.2])
        rw [hlab', ls_nmem lab s i hni]
      cases hsd : s[d]
      · rw [hin false hsd, hout true (by rw [hsd]; decide)]
      · rw [hout false (by rw [hsd]; decide), hin true hsd]
  have huniv : Finset.univ.filter (fun i => HasPrefix (lab i) ([] : List Bool)) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ⟨Nat.zero_le _, fun j hj => absurd hj (by simp)⟩)
  have huniv' : Finset.univ.filter (fun i => HasPrefix (lab' i) ([] : List Bool)) =
      Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ⟨Nat.zero_le _, fun j hj => absurd hj (by simp)⟩)
  unfold effTree effSub
  rw [huniv, huniv']
  have := key s.length 0 (by omega) Finset.univ (fun i _ j _ hj => absurd hj (by omega))
    (Finset.subset_univ _)
  simpa using this

/-- the four grandchildren classes below the node `s` -/
noncomputable def part (lab : ι → Fin ℓ → Bool) (s : List Bool) (a b : Bool) : Finset ι :=
  ((Finset.univ.filter (fun i => HasPrefix (lab i) s)).filter
    (fun i => bitAt (lab i) s.length = a)).filter (fun i => bitAt (lab i) (s.length + 1) = b)

/-- their effective trees -/
noncomputable def E (lab : ι → Fin ℓ → Bool) (s : List Bool) (a b : Bool) : Option (PTree ι) :=
  effAux lab (ℓ - s.length - 2) (part lab s a b) (s.length + 2)

lemma sub_lab (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) :
    effSub lab s = N (N (E lab s false false) (E lab s false true))
      (N (E lab s true false) (E lab s true true)) := by
  unfold effSub
  rw [show ℓ - s.length = (ℓ - s.length - 2) + 1 + 1 by omega, eff_unfold, eff_unfold,
    eff_unfold]
  rfl

lemma sub_swap (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) :
    effSub (localSwap lab s) s = N (N (E lab s false false) (E lab s true false))
      (N (E lab s false true) (E lab s true true)) := by
  set lab' := localSwap lab s with hlab'
  have hSs' : Finset.univ.filter (fun i => HasPrefix (lab' i) s) =
      Finset.univ.filter (fun i => HasPrefix (lab i) s) :=
    Finset.filter_congr (fun i _ => ls_prefix_iff lab s hs i)
  have hk : ∀ i, HasPrefix (lab i) s → bitAt (lab' i) s.length = bitAt (lab i) (s.length + 1) :=
    fun i hi => by rw [hlab', ls_bit_mem lab s hs i hi, sw_k]
  have hk1 : ∀ i, HasPrefix (lab i) s → bitAt (lab' i) (s.length + 1) = bitAt (lab i) s.length :=
    fun i hi => by rw [hlab', ls_bit_mem lab s hs i hi, sw_k1]
  have hset : ∀ a b : Bool,
      ((Finset.univ.filter (fun i => HasPrefix (lab' i) s)).filter
        (fun i => bitAt (lab' i) s.length = a)).filter
          (fun i => bitAt (lab' i) (s.length + 1) = b) = part lab s b a := by
    intro a b
    rw [hSs']
    ext i
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, h1⟩, h2⟩
      rw [hk i hi] at h1
      rw [hk1 i hi] at h2
      exact ⟨⟨hi, h2⟩, h1⟩
    · rintro ⟨⟨hi, h1⟩, h2⟩
      refine ⟨⟨hi, ?_⟩, ?_⟩
      · rw [hk i hi]
        exact h2
      · rw [hk1 i hi]
        exact h1
  have hE : ∀ a b : Bool, effAux lab' (ℓ - s.length - 2) (part lab s a b) (s.length + 2) =
      E lab s a b := by
    intro a b
    unfold E
    apply eff_congr
    intro i _ j hj
    rw [hlab', ls_bit_ge lab s hs i j hj]
  unfold effSub
  rw [show ℓ - s.length = (ℓ - s.length - 2) + 1 + 1 by omega, eff_unfold, eff_unfold,
    eff_unfold]
  have e00 := hset false false
  have e01 := hset false true
  have e10 := hset true false
  have e11 := hset true true
  rw [show s.length + 1 + 1 = s.length + 2 by omega, e00, e01, e10, e11, hE, hE, hE, hE]

lemma cases_lemma (A B C D : Option (PTree ι))
    (h : N (N A C) (N B D) ≠ N (N A B) (N C D)) :
    (A ≠ none ∨ B ≠ none) ∧ (C ≠ none ∨ D ≠ none) ∧
      ∃ t t', N (N A B) (N C D) = some t ∧ N (N A C) (N B D) = some t' ∧
        (PTree.swapRoot t = some t' ∨ PTree.rotLeft t = some t' ∨ PTree.rotRight t = some t' ∨
          ∃ ops : List TreeOp, ops.length ≤ 6 ∧ TreeOp.applyList ops t = some t') := by
  rcases A with _ | a <;> rcases B with _ | b <;> rcases C with _ | c <;> rcases D with _ | e <;>
    simp only [N, ne_eq, not_true_eq_false] at h
  · -- A none, B, C some, D none
    refine ⟨Or.inr (by simp), Or.inl (by simp), _, _, rfl, rfl, Or.inl rfl⟩
  · -- A none, B C D some
    refine ⟨Or.inr (by simp), Or.inl (by simp), _, _, rfl, rfl, Or.inr (Or.inr (Or.inr ?_))⟩
    exact ⟨[TreeOp.rotL [], TreeOp.swap [false], TreeOp.rotR []], by simp, rfl⟩
  · -- A some, B none, C D some
    refine ⟨Or.inl (by simp), Or.inl (by simp), _, _, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · -- A B some, C none, D some
    refine ⟨Or.inl (by simp), Or.inr (by simp), _, _, rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · -- A B C some, D none
    refine ⟨Or.inl (by simp), Or.inl (by simp), _, _, rfl, rfl, Or.inr (Or.inr (Or.inr ?_))⟩
    exact ⟨[TreeOp.rotR [], TreeOp.swap [true], TreeOp.rotL []], by simp, rfl⟩
  · -- all four
    refine ⟨Or.inl (by simp), Or.inl (by simp), _, _, rfl, rfl, Or.inr (Or.inr (Or.inr ?_))⟩
    exact ⟨[TreeOp.rotR [], TreeOp.rotL [true], TreeOp.swap [true, false], TreeOp.rotR [true],
      TreeOp.rotL []], by simp, rfl⟩

lemma node_of (lab : ι → Fin ℓ → Bool) (s : List Bool) (hs : s.length + 2 ≤ ℓ) (a b : Bool)
    (hE : E lab s a b ≠ none) : IsNode lab (s ++ [a]) := by
  have hne : (part lab s a b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hE
    unfold E
    rw [h0, eff_empty]
  obtain ⟨i, hi⟩ := hne
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨⟨hp, ha⟩, _⟩ := hi
  refine ⟨i, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjk : j < s.length
    · rw [List.getElem_append_left hjk]
      exact hp.2 j hjk
    · have hjk' : j = s.length := by omega
      subst hjk'
      simp [ha]

theorem main (lab : ι → Fin ℓ → Bool) (hlab : Function.Injective lab) (s : List Bool)
    (hs : s.length + 2 ≤ ℓ) (heff : effTree (localSwap lab s) ≠ effTree lab) :
    (IsNode lab (s ++ [false]) ∧ IsNode lab (s ++ [true])) ∧
    ∃ t t' : PTree ι, effSub lab s = some t ∧ effSub (localSwap lab s) s = some t' ∧
      (PTree.swapRoot t = some t' ∨ PTree.rotLeft t = some t' ∨ PTree.rotRight t = some t' ∨
        ∃ ops : List TreeOp, ops.length ≤ 6 ∧ TreeOp.applyList ops t = some t') := by
  have hne : effSub (localSwap lab s) s ≠ effSub lab s := fun h => heff (descent lab s hs h)
  have h1 := sub_lab lab s hs
  have h2 := sub_swap lab s hs
  rw [h1, h2] at hne
  obtain ⟨hAB, hCD, t, t', ht, ht', hops⟩ := cases_lemma _ _ _ _ hne
  refine ⟨⟨?_, ?_⟩, t, t', h1.trans ht, h2.trans ht', hops⟩
  · rcases hAB with h | h
    · exact node_of lab s hs false false h
    · exact node_of lab s hs false true h
  · rcases hCD with h | h
    · exact node_of lab s hs true false h
    · exact node_of lab s hs true true h

end C36
end SimplifiedQWR

open SimplifiedQWR

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} (lab : ι → Fin ℓ → Bool)
    (hlab : Function.Injective lab) (s : List Bool) (hs : s.length + 2 ≤ ℓ)
    (heff : effTree (localSwap lab s) ≠ effTree lab) :
    (IsNode lab (s ++ [false]) ∧ IsNode lab (s ++ [true])) ∧
    ∃ t t' : PTree ι, effSub lab s = some t ∧ effSub (localSwap lab s) s = some t' ∧
      (PTree.swapRoot t = some t' ∨ PTree.rotLeft t = some t' ∨ PTree.rotRight t = some t' ∨
        ∃ ops : List TreeOp, ops.length ≤ 6 ∧ TreeOp.applyList ops t = some t') :=
  C36.main lab hlab s hs heff
