-- Prove2me | solution 1 for ChangingCache.UpperBound.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:19:46.601499+00:00
-- url     : https://prove2.me/submissions/cdfb5e71-1b7f-4256-a045-32652502fc97

import Mathlib
import Definitions.hex_d1.hex_4f.Def_ChangingCache_UpperBound_NormalForm
import Theorems.hex_48.hex_bc.Thm_ChangingCache_UpperBound_observation_3_1
import Theorems.hex_c0.hex_3d.Thm_ChangingCache_UpperBound_lemma_4_3_R1_R2
import Theorems.hex_24.hex_16.Thm_ChangingCache_UpperBound_lemma_4_7

open ChangingCache.UpperBound

namespace Cor42Aux

variable {α : Type*} [DecidableEq α]

theorem missB_iff (σ : List α) (T : ℕ → Finset α) {i : ℕ} (hi : i < σ.length) :
    missB σ T i = true ↔ σ[i] ∉ T i := by
  unfold missB
  rw [List.getElem?_eq_getElem hi]
  simp

theorem getElem_mem_take (σ : List α) {i' i : ℕ} (h : i' < i) (hi : i ≤ σ.length) :
    σ[i'] ∈ σ.take i := by
  have hlt : i' < (σ.take i).length := by rw [List.length_take]; omega
  have : (σ.take i)[i'] = σ[i'] := List.getElem_take
  rw [← this]
  exact List.getElem_mem _

theorem seen (m : ℕ → ℕ) (σ : List α) (T : ℕ → Finset α) (hT : IsLegal m σ T) :
    ∀ i ≤ σ.length, ∀ x ∈ T i, x ∈ σ.take i := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    rw [hT.1] at hx
    simp at hx
  | succ i ih =>
    intro hi x hx
    have hi' : i < σ.length := by omega
    have h1 := (hT.2 i hi').1 hx
    rw [Finset.mem_insert] at h1
    rw [List.take_add_one, List.getElem?_eq_getElem hi']
    simp only [List.mem_append, Option.toList_some, List.mem_singleton]
    rcases h1 with h | h
    · exact Or.inr h
    · exact Or.inl (ih (by omega) x h)

theorem mem_loadedIn (σ : List α) (S : ℕ → Finset α) (r' u : ℕ) (x : α) :
    x ∈ loadedIn σ S r' u ↔
      ∃ i, r' ≤ i ∧ i < u ∧ missB σ S i = true ∧ σ[i]? = some x := by
  unfold loadedIn
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_range] at hi
    split_ifs at h with hc
    exact ⟨i, hc.1, hi, hc.2, h⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, List.mem_range.2 h2, by rw [if_pos ⟨h1, h3⟩]; exact h4⟩

theorem policyMisses_congr (σ : List α) (S S' : ℕ → Finset α) (r : ℕ)
    (h : ∀ u < r, missB σ S' u = missB σ S u) : policyMisses σ S' r = policyMisses σ S r := by
  unfold policyMisses
  congr 1
  apply List.filter_congr
  intro x hx
  exact h x (List.mem_range.mp hx)

/-- For a legal policy with only cold misses, a request misses iff it is cold. -/
theorem miss_iff_cold (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S)
    (hc : AllMissesCold σ S) (i : ℕ) (hi : i < σ.length) :
    missB σ S i = true ↔ σ[i] ∉ σ.take i := by
  constructor
  · intro h; exact (hc i hi h).2
  · intro h
    rw [missB_iff σ S hi]
    intro hm
    exact h (seen m σ S hS i hi.le _ hm)

/-- The eager version of a cold-only legal policy. -/
def eager (σ : List α) (S : ℕ → Finset α) : ℕ → Finset α :=
  fun i => loadedIn σ S 0 i ∩ (σ.drop i).toFinset

theorem eager_miss (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S)
    (hc : AllMissesCold σ S) (i : ℕ) : missB σ (eager σ S) i = missB σ S i := by
  by_cases hi : i < σ.length
  · rw [Bool.eq_iff_iff, missB_iff σ _ hi, miss_iff_cold m σ S hS hc i hi]
    unfold eager
    have hdrop : σ[i] ∈ (σ.drop i).toFinset :=
      List.mem_toFinset.mpr (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
    rw [Finset.mem_inter, mem_loadedIn]
    constructor
    · intro hn hmem
      apply hn
      have h1 : σ[i] ∈ σ := List.getElem_mem hi
      have hidx : σ.idxOf σ[i] < i := (List.mem_take_iff_idxOf_lt h1).mp hmem
      have hlt : σ.idxOf σ[i] < σ.length := List.idxOf_lt_length_iff.mpr h1
      refine ⟨⟨σ.idxOf σ[i], Nat.zero_le _, hidx, ?_, ?_⟩, hdrop⟩
      · rw [miss_iff_cold m σ S hS hc _ hlt, List.getElem_idxOf hlt]
        intro hmem2
        have := (List.mem_take_iff_idxOf_lt h1).mp hmem2
        omega
      · rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    · rintro hcold ⟨⟨u, _, hu, _, hux⟩, _⟩
      apply hcold
      have hun : u < σ.length := by omega
      rw [List.getElem?_eq_getElem hun, Option.some.injEq] at hux
      rw [← hux]
      exact getElem_mem_take σ hu hi.le
  · unfold missB
    rw [List.getElem?_eq_none (by omega)]

theorem eager_loadedIn (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S)
    (hc : AllMissesCold σ S) (r u : ℕ) : loadedIn σ (eager σ S) r u = loadedIn σ S r u := by
  unfold loadedIn
  congr 1
  apply List.filterMap_congr
  intro x _
  rw [eager_miss m σ S hS hc x]

theorem eager_sub (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (hS : IsLegal m σ S)
    (hc : AllMissesCold σ S) (i : ℕ) (hi : i ≤ σ.length) : eager σ S i ⊆ S i := by
  intro x hx
  unfold eager at hx
  rw [Finset.mem_inter, mem_loadedIn, List.mem_toFinset] at hx
  obtain ⟨⟨u, _, hu, _, hux⟩, hxd⟩ := hx
  have hun : u < σ.length := by omega
  rw [List.getElem?_eq_getElem hun, Option.some.injEq] at hux
  obtain ⟨v', hv', hxv'⟩ := List.mem_iff_getElem.mp hxd
  rw [List.length_drop] at hv'
  set v := i + v' with hvdef
  have hv : v < σ.length := by omega
  have hxv : σ[v] = x := by rw [← hxv', List.getElem_drop]
  -- every request `w` with `u < w` to `x` is a hit of `S`
  have hhit : ∀ w (hw : w < σ.length), u < w → σ[w] = x → x ∈ S w := by
    intro w hw huw hwx
    have hnm : missB σ S w = false := by
      cases h : missB σ S w
      · rfl
      · exfalso
        have := (miss_iff_cold m σ S hS hc w hw).mp h
        apply this
        rw [hwx, ← hux]
        exact getElem_mem_take σ huw hw.le
    by_contra hxS
    rw [← hwx] at hxS
    rw [(missB_iff σ S hw).mpr hxS] at hnm
    exact Bool.noConfusion hnm
  have key : ∀ d ≤ v', x ∈ S (v - d) := by
    intro d
    induction d with
    | zero => intro _; exact hhit v hv (by omega) hxv
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hw : v - (d + 1) < σ.length := by omega
      have h2 := (hS.2 (v - (d + 1)) hw).1 (by rw [show v - (d + 1) + 1 = v - d by omega]; exact h1)
      rw [Finset.mem_insert] at h2
      rcases h2 with h | h
      · exact hhit _ hw (by omega) h.symm
      · exact h
  have := key v' le_rfl
  rwa [show v - v' = i by omega] at this

end Cor42Aux

open Cor42Aux in
theorem solution {α : Type*} [DecidableEq α] [Infinite α] (a : ℕ) (s : ℝ) (hs : 1 ≤ s)
    (m : ℕ → ℕ) (hm : IsMemoryProfile m) (σ : List α)
    (hce : s * (optMisses m σ : ℝ) < ((lruRun (augCap a s m) σ).misses : ℝ)) :
    ∃ (m' : ℕ → ℕ) (σ' : List α) (S' : ℕ → Finset α),
      IsReduced a s m' σ' S' ∧
      s * (policyMisses σ' S' σ'.length : ℝ) < (σ'.length : ℝ) := by
  -- an optimal policy exists
  have hne : {k | ∃ S : ℕ → Finset α, IsLegal m σ S ∧ policyMisses σ S σ.length = k}.Nonempty := by
    refine ⟨_, fun _ => ∅, ⟨rfl, fun i _ => ⟨by simp, fun _ => by simpa using hm.1 _⟩⟩, rfl⟩
  obtain ⟨S, hS, hSopt⟩ := Nat.sInf_mem hne
  -- normal form (R1), (R2)
  obtain ⟨σ', S', hL', hC', hR1, hpm, hlen⟩ := lemma_4_3_R1_R2 (augCap a s m) m σ S hS
  -- eager discarding
  set E := eager σ' S' with hE
  have hmissE : ∀ i, missB σ' E i = missB σ' S' i := eager_miss m σ' S' hL' hC'
  have hpmE : ∀ r, policyMisses σ' E r = policyMisses σ' S' r :=
    fun r => policyMisses_congr σ' S' E r (fun u _ => hmissE u)
  have hlegE : IsLegal m σ' E := by
    refine ⟨?_, ?_⟩
    · show loadedIn σ' S' 0 0 ∩ (σ'.drop 0).toFinset = ∅
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx
      rw [mem_loadedIn] at hx
      obtain ⟨u, _, hu, _⟩ := hx
      omega
    · intro i hi
      refine ⟨?_, ?_⟩
      · intro x hx
        show x ∈ insert σ'[i] (loadedIn σ' S' 0 i ∩ (σ'.drop i).toFinset)
        change x ∈ loadedIn σ' S' 0 (i + 1) ∩ (σ'.drop (i + 1)).toFinset at hx
        rw [Finset.mem_inter, mem_loadedIn] at hx
        obtain ⟨⟨u, _, hu, hum, hux⟩, hxd⟩ := hx
        rw [Finset.mem_insert, Finset.mem_inter, mem_loadedIn]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | h
        · right
          refine ⟨⟨u, Nat.zero_le _, h, hum, hux⟩, ?_⟩
          rw [List.mem_toFinset] at hxd ⊢
          rw [List.drop_eq_getElem_cons hi]
          exact List.mem_cons_of_mem _ hxd
        · left
          subst h
          rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hux
          exact hux.symm
      · intro hn
        have hmE : missB σ' E i = true := (missB_iff σ' E hi).mpr hn
        rw [hmissE i, missB_iff σ' S' hi] at hmE
        have h1 := (hL'.2 i hi).2 hmE
        have h2 : (E i).card ≤ (S' i).card :=
          Finset.card_le_card (eager_sub m σ' S' hL' hC' i hi.le)
        rw [hpmE i]
        omega
  have hcoldE : AllMissesCold σ' E := by
    intro i hi h
    rw [hmissE i] at h
    exact hC' i hi h
  have hoptE : IsOptimal m σ' E := by
    refine ⟨hlegE, ?_⟩
    have := observation_3_1 m σ' E hlegE hcoldE σ'.length le_rfl
    rwa [List.take_length] at this
  have heagerE : DiscardsEagerly σ' E := by
    intro i _
    show loadedIn σ' S' 0 i ∩ (σ'.drop i).toFinset = loadedIn σ' E 0 i ∩ (σ'.drop i).toFinset
    rw [eager_loadedIn m σ' S' hL' hC']
  obtain ⟨_, _, _, hred⟩ := lemma_4_7 a s hs m hm σ' E hoptE hR1 hcoldE heagerE
  refine ⟨tightProfile m σ' E, σ', E, hred, ?_⟩
  have hSopt' : policyMisses σ S σ.length = optMisses m σ := hSopt
  rw [hpmE, hpm, hSopt']
  have : ((lruRun (augCap a s m) σ).misses : ℝ) ≤ (σ'.length : ℝ) := by exact_mod_cast hlen
  linarith
