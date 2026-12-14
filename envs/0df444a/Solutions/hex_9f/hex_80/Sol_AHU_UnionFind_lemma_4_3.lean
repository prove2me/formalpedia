-- Prove2me | solution 1 for AHU.UnionFind.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:06:33.301269+00:00
-- url     : https://prove2.me/submissions/cc626e9c-7e83-45d7-a1da-b7e67e85b858

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank

open AHU.UnionFind

namespace Lemma43Helper

lemma anc_add {V : Type*} (f : V → Option V) (v : V) (d₁ d₂ : ℕ) :
    anc f v (d₁ + d₂) = (anc f v d₁).bind (fun u => anc f u d₂) := by
  induction d₂ with
  | zero => simp [anc]
  | succ d₂ ih =>
    rw [← Nat.add_assoc]
    change (anc f v (d₁ + d₂)).bind f = _
    rw [ih, Option.bind_assoc]
    rfl

lemma anc_succ_left {V : Type*} (f : V → Option V) (v : V) (d : ℕ) :
    anc f v (d + 1) = (f v).bind (fun u => anc f u d) := by
  rw [Nat.add_comm, anc_add]
  rfl

lemma anc_eq_some_of_add {V : Type*} {f : V → Option V} {v u w : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some u) (h₂ : anc f u d₂ = some w) :
    anc f v (d₁ + d₂) = some w := by
  rw [anc_add, h₁]
  exact h₂

lemma anc_none_of_root {V : Type*} {f : V → Option V} {r : V} (hr : f r = none)
    {d : ℕ} (hd : 0 < d) : anc f r d = none := by
  cases d with
  | zero => omega
  | succ d => rw [anc_succ_left, hr]; rfl

lemma anc_root_unique {V : Type*} {f : V → Option V} {v r₁ r₂ : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some r₁) (h₂ : anc f v d₂ = some r₂)
    (hr₁ : f r₁ = none) (hr₂ : f r₂ = none) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  by_cases hlt : d₁ < d₂
  · have hsub : d₁ + (d₂ - d₁) = d₂ := by omega
    rw [← hsub, anc_add, h₁] at h₂
    have hnone := anc_none_of_root hr₁ (d := d₂ - d₁) (by omega)
    simp [hnone] at h₂
  · by_cases hgt : d₂ < d₁
    · have hsub : d₂ + (d₁ - d₂) = d₁ := by omega
      rw [← hsub, anc_add, h₂] at h₁
      have hnone := anc_none_of_root hr₂ (d := d₁ - d₂) (by omega)
      simp [hnone] at h₁
    · have heq : d₁ = d₂ := by omega
      subst heq
      rw [h₁] at h₂
      exact ⟨rfl, Option.some.inj h₂⟩

lemma isDesc_refl {V : Type*} (f : V → Option V) (v : V) : IsDesc f v v := ⟨0, rfl⟩

lemma isDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h₁ : IsDesc f u v) (h₂ : IsDesc f v w) : IsDesc f u w := by
  rcases h₁ with ⟨d₁, hd₁⟩
  rcases h₂ with ⟨d₂, hd₂⟩
  exact ⟨d₁ + d₂, anc_eq_some_of_add hd₁ hd₂⟩

lemma isProperDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h₁ : IsProperDesc f u v) (h₂ : IsProperDesc f v w) : IsProperDesc f u w := by
  rcases h₁ with ⟨d₁, hd₁_pos, hd₁⟩
  rcases h₂ with ⟨d₂, hd₂_pos, hd₂⟩
  exact ⟨d₁ + d₂, by omega, anc_eq_some_of_add hd₁ hd₂⟩

def IsForest {n : ℕ} (f : Fin n → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ r : Fin n, f r = none ∧ IsDesc f v r

lemma anc_self_imp_zero {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v : Fin n} {d : ℕ} (h : anc f v d = some v) : d = 0 := by
  by_contra hd0
  rcases hf v with ⟨r, hr, k, hk⟩
  have hk2 : anc f v (d + k) = some r := anc_eq_some_of_add h hk
  have heq := (anc_root_unique hk hk2 hr hr).1
  omega

lemma anc_le_of_eq_some {V : Type*} {f : V → Option V} {v w : V} {d i : ℕ}
    (h : anc f v d = some w) (hi : i ≤ d) :
    ∃ u : V, anc f v i = some u ∧ anc f u (d - i) = some w := by
  have hsub : i + (d - i) = d := by omega
  rw [← hsub, anc_add] at h
  cases hanc : anc f v i with
  | none => rw [hanc] at h; simp at h
  | some u => rw [hanc] at h; exact ⟨u, rfl, h⟩

lemma anc_dist_lt_n {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f v d = some w) : d < n := by
  classical
  have hget : ∀ i : Fin (d + 1), ∃ u : Fin n, anc f v i.val = some u := by
    intro i
    rcases anc_le_of_eq_some h (Nat.le_of_lt_succ i.isLt) with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  choose g hg using hget
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · rcases anc_le_of_eq_some (hg j) (Nat.le_of_lt hlt) with ⟨u, hu, hdiff⟩
      rw [hg i] at hu
      have hu_eq : g i = u := Option.some.inj hu
      rw [← hu_eq, hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
    · exact hne (Fin.ext heq)
    · rcases anc_le_of_eq_some (hg i) (Nat.le_of_lt hgt) with ⟨u, hu, hdiff⟩
      rw [hg j] at hu
      have hu_eq : g j = u := Option.some.inj hu
      rw [← hu_eq, ← hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

lemma le_height_of_anc_gen {V : Type*} [Fintype V] {f : V → Option V} {v w : V} {d : ℕ}
    (hd : d ≤ Fintype.card V) (h : anc f w d = some v) : d ≤ height f v := by
  classical
  unfold height
  exact Nat.le_findGreatest hd ⟨w, h⟩

lemma exists_anc_height_gen {V : Type*} [Fintype V] (f : V → Option V) (v : V) :
    ∃ w : V, anc f w (height f v) = some v := by
  classical
  unfold height
  exact Nat.findGreatest_spec (P := fun d => ∃ w : V, anc f w d = some v) (m := 0) (Nat.zero_le _) ⟨v, rfl⟩

lemma le_height_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f w d = some v) : d ≤ height f v :=
  le_height_of_anc_gen (by simpa using Nat.le_of_lt (anc_dist_lt_n hf h)) h

lemma exists_anc_height {n : ℕ} {f : Fin n → Option (Fin n)} (v : Fin n) :
    ∃ w : Fin n, anc f w (height f v) = some v :=
  exists_anc_height_gen f v

lemma height_lt_of_properDesc {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {w v : Fin n} (hwv : IsProperDesc f w v) : height f w < height f v := by
  rcases hwv with ⟨k, hk, hwk⟩
  rcases exists_anc_height (f := f) w with ⟨x, hx⟩
  have hle := le_height_of_anc hf (anc_eq_some_of_add hx hwk)
  omega

lemma isRootPath_mem_desc {n : ℕ} {f : Fin n → Option (Fin n)} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) (hl : l.getLast? = some r) :
    f r = none ∧ (∀ w ∈ l, IsDesc f w r) ∧ (∀ w ∈ l, w ≠ r → f w ≠ none) := by
  induction hp with
  | @root v hv =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨hv, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw; subst hw; exact isDesc_refl f w
    · intro w hw hne
      simp only [List.mem_singleton] at hw; exact (hne hw).elim
  | @step v u l' hvu hp' ih =>
    have hne_nil : l' ≠ [] := by cases hp' <;> simp
    have hl' : l'.getLast? = some r := by
      cases l' with
      | nil => exact (hne_nil rfl).elim
      | cons a t => simpa using hl
    rcases ih hl' with ⟨hr, hdesc, hnonroot⟩
    refine ⟨hr, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hu_mem : u ∈ l' := by cases hp' <;> simp
        rcases hdesc u hu_mem with ⟨d, hd⟩
        exact ⟨d + 1, by rw [anc_succ_left, hvu]; exact hd⟩
      · exact hdesc w hw'
    · intro w hw hne
      rcases List.mem_cons.mp hw with rfl | hw'
      · simp [hvu]
      · exact hnonroot w hw' hne

lemma compress_father_none_iff {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r) (v : Fin n) :
    (s.compress l r).father v = none ↔ s.father v = none := by
  rcases isRootPath_mem_desc hp hl with ⟨_, _, hnonroot⟩
  simp only [State.compress]
  by_cases h : v ∈ l ∧ v ≠ r
  · rw [if_pos h]
    constructor
    · intro hc; simp at hc
    · intro hv; exact (hnonroot v h.1 h.2 hv).elim
  · rw [if_neg h]

lemma compress_anc_le {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {v r' : Fin n} {d : ℕ} (hr' : s.father r' = none) (h : anc s.father v d = some r') :
    ∃ d' ≤ d, anc (s.compress l r).father v d' = some r' := by
  rcases isRootPath_mem_desc hp hl with ⟨hr, hdesc, _⟩
  induction d generalizing v with
  | zero =>
    simp only [anc, Option.some.injEq] at h; subst h; exact ⟨0, le_rfl, rfl⟩
  | succ d ih =>
    rw [anc_succ_left] at h
    cases hfv : s.father v with
    | none => rw [hfv] at h; simp at h
    | some u =>
      rw [hfv] at h; simp only [Option.bind_some] at h
      by_cases hmem : v ∈ l ∧ v ≠ r
      · rcases hdesc v hmem.1 with ⟨dv, hdv⟩
        have hv_r' : anc s.father v (d + 1) = some r' := by rw [anc_succ_left, hfv]; exact h
        have hrr' : r = r' := (anc_root_unique hdv hv_r' hr hr').2
        subst hrr'
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le d), ?_⟩
        rw [anc_succ_left]; simp [State.compress, hmem, anc]
      · rcases ih h with ⟨d', hd'le, hd'⟩
        refine ⟨d' + 1, Nat.succ_le_succ hd'le, ?_⟩
        have hfv' : (s.compress l r).father v = some u := by
          simp [State.compress, hmem, hfv]
        rw [anc_succ_left, hfv']; exact hd'

lemma compress_step_imp_properDesc {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {a b : Fin n} (h : (s.compress l r).father a = some b) :
    IsProperDesc s.father a b := by
  rcases isRootPath_mem_desc hp hl with ⟨_, hdesc, _⟩
  simp only [State.compress] at h
  by_cases hmem : a ∈ l ∧ a ≠ r
  · rw [if_pos hmem] at h
    have hbr : r = b := Option.some.inj h
    subst hbr
    rcases hdesc a hmem.1 with ⟨d, hd⟩
    cases d with
    | zero =>
      simp only [anc, Option.some.injEq] at hd
      exact (hmem.2 hd).elim
    | succ d' => exact ⟨d' + 1, Nat.succ_pos _, hd⟩
  · rw [if_neg hmem] at h
    exact ⟨1, Nat.one_pos, by rw [anc_succ_left, h]; rfl⟩

lemma compress_properDesc_imp {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {w v : Fin n} (hwv : IsProperDesc (s.compress l r).father w v) :
    IsProperDesc s.father w v := by
  rcases hwv with ⟨d, hd_pos, hd⟩
  cases d with
  | zero => omega
  | succ d =>
    clear hd_pos
    induction d generalizing w with
    | zero =>
      rw [anc_succ_left] at hd
      cases hfw : (s.compress l r).father w with
      | none => rw [hfw] at hd; simp at hd
      | some u =>
        rw [hfw] at hd; simp only [Option.bind_some, anc, Option.some.injEq] at hd
        subst hd
        exact compress_step_imp_properDesc hp hl hfw
    | succ d ih =>
      rw [anc_succ_left] at hd
      cases hfw : (s.compress l r).father w with
      | none => rw [hfw] at hd; simp at hd
      | some u =>
        rw [hfw] at hd; simp only [Option.bind_some] at hd
        exact isProperDesc_trans (compress_step_imp_properDesc hp hl hfw) (ih hd)

lemma compress_desc_imp {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {w v : Fin n} (hwv : IsDesc (s.compress l r).father w v) :
    IsDesc s.father w v := by
  rcases hwv with ⟨d, hd⟩
  cases d with
  | zero =>
    simp only [anc, Option.some.injEq] at hd; subst hd; exact isDesc_refl s.father w
  | succ d =>
    rcases compress_properDesc_imp hp hl ⟨d + 1, Nat.succ_pos _, hd⟩ with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

lemma link_anc_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} {small large : Fin n}
    (hsmall : f small = none) {w v : Fin n} {d : ℕ} (h : anc f w d = some v) :
    anc (Function.update f small (some large)) w d = some v := by
  induction d generalizing w with
  | zero => exact h
  | succ d ih =>
    rw [anc_succ_left] at h ⊢
    cases hfw : f w with
    | none => rw [hfw] at h; simp at h
    | some u =>
      rw [hfw] at h; simp only [Option.bind_some] at h
      have hne : w ≠ small := by
        intro heq; subst heq; rw [hsmall] at hfw; simp at hfw
      rw [Function.update_of_ne hne, hfw]
      exact ih h

lemma link_anc_cases {n : ℕ} {f : Fin n → Option (Fin n)} {small large : Fin n}
    (hsmall : f small = none) (hlarge : f large = none) (hne : small ≠ large)
    {w v : Fin n} {d : ℕ} (h : anc (Function.update f small (some large)) w d = some v) :
    anc f w d = some v ∨ (v = large ∧ ∃ d', d = d' + 1 ∧ anc f w d' = some small) := by
  induction d generalizing w with
  | zero => exact Or.inl h
  | succ d ih =>
    rw [anc_succ_left] at h
    by_cases hws : w = small
    · subst hws
      rw [Function.update_self] at h
      simp only [Option.bind_some] at h
      have hflarge : Function.update f w (some large) large = none := by
        rw [Function.update_of_ne (Ne.symm hne), hlarge]
      cases d with
      | zero =>
        simp only [anc, Option.some.injEq] at h
        exact Or.inr ⟨h.symm, 0, rfl, rfl⟩
      | succ d' =>
        rw [anc_none_of_root hflarge (Nat.succ_pos d')] at h
        simp at h
    · rw [Function.update_of_ne hws] at h
      cases hfw : f w with
      | none => rw [hfw] at h; simp at h
      | some u =>
        rw [hfw] at h; simp only [Option.bind_some] at h
        rcases ih h with h1 | ⟨hvl, d', hd', hu⟩
        · exact Or.inl (by rw [anc_succ_left, hfw]; exact h1)
        · exact Or.inr ⟨hvl, d' + 1, by omega, by rw [anc_succ_left, hfw]; exact hu⟩

structure SyncInv {n : ℕ} (s s' : State n) : Prop where
  isForest_s : IsForest s.father
  isForest_s' : IsForest s'.father
  root_iff : ∀ r : Fin n, s.father r = none ↔ s'.father r = none
  unique_name : ∀ r₁ r₂ : Fin n, s.father r₁ = none → s.father r₂ = none → s.name r₁ = s.name r₂ → r₁ = r₂
  name_eq : ∀ r : Fin n, s.father r = none → s.name r = s'.name r
  count_eq : ∀ r : Fin n, s.father r = none → s.count r = s'.count r
  desc_root_iff : ∀ x r : Fin n, s.father r = none → (IsDesc s.father x r ↔ IsDesc s'.father x r)
  properDesc_imp : ∀ w v : Fin n, IsProperDesc s.father w v → IsProperDesc s'.father w v

lemma syncInv_init (n : ℕ) : SyncInv (init n) (init n) where
  isForest_s := fun v => ⟨v, rfl, isDesc_refl _ v⟩
  isForest_s' := fun v => ⟨v, rfl, isDesc_refl _ v⟩
  root_iff := fun _ => Iff.rfl
  unique_name := fun _ _ _ _ h => h
  name_eq := fun _ _ => rfl
  count_eq := fun _ _ => rfl
  desc_root_iff := fun _ _ _ => Iff.rfl
  properDesc_imp := fun _ _ h => h

lemma syncInv_find {n : ℕ} {s s' : State n} {i r : Fin n} {l : List (Fin n)}
    (hinv : SyncInv s s') (hp : IsRootPath s.father i l) (hl : l.getLast? = some r) :
    SyncInv (s.compress l r) s' := by
  have hroot := compress_father_none_iff hp hl
  refine ⟨?_, hinv.isForest_s', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hinv.isForest_s v with ⟨r', hr', d, hd⟩
    rcases compress_anc_le hp hl hr' hd with ⟨d', _, hd'⟩
    exact ⟨r', (hroot r').mpr hr', d', hd'⟩
  · intro r'; rw [hroot]; exact hinv.root_iff r'
  · intro r₁ r₂ hr₁ hr₂ hnm
    exact hinv.unique_name r₁ r₂ ((hroot r₁).mp hr₁) ((hroot r₂).mp hr₂) hnm
  · intro r' hr'
    exact hinv.name_eq r' ((hroot r').mp hr')
  · intro r' hr'
    exact hinv.count_eq r' ((hroot r').mp hr')
  · intro x r' hr'
    have hr's : s.father r' = none := (hroot r').mp hr'
    rw [← hinv.desc_root_iff x r' hr's]
    constructor
    · exact compress_desc_imp hp hl
    · rintro ⟨d, hd⟩
      rcases compress_anc_le hp hl hr's hd with ⟨d', _, hd'⟩
      exact ⟨d', hd'⟩
  · intro w v hwv
    exact hinv.properDesc_imp w v (compress_properDesc_imp hp hl hwv)

lemma syncInv_union {n : ℕ} {tie : ℕ → Bool} {m : ℕ} {s s' : State n}
    {i j k ri rj ri' rj' : Fin n}
    (hinv : SyncInv s s')
    (hri : s.IsSetRoot i ri) (hrj : s.IsSetRoot j rj) (hne : ri ≠ rj)
    (huniq_k : ∀ r : Fin n, s.IsSetRoot k r → r = ri ∨ r = rj)
    (hri' : s'.IsSetRoot i ri') (hrj' : s'.IsSetRoot j rj') :
    SyncInv
      (s.link (s.smallLarge ri rj (tie m)).1 (s.smallLarge ri rj (tie m)).2 k)
      (s'.link (s'.smallLarge ri' rj' (tie m)).1 (s'.smallLarge ri' rj' (tie m)).2 k) := by
  have hri_eq : ri' = ri := by
    have hri'_s : s.father ri' = none := (hinv.root_iff ri').mpr hri'.1
    have hnm : s.name ri' = s.name ri := by
      rw [hinv.name_eq ri' hri'_s, hri'.2, hri.2]
    exact hinv.unique_name ri' ri hri'_s hri.1 hnm
  have hrj_eq : rj' = rj := by
    have hrj'_s : s.father rj' = none := (hinv.root_iff rj').mpr hrj'.1
    have hnm : s.name rj' = s.name rj := by
      rw [hinv.name_eq rj' hrj'_s, hrj'.2, hrj.2]
    exact hinv.unique_name rj' rj hrj'_s hrj.1 hnm
  subst ri'; subst rj'
  have hsl_eq : s'.smallLarge ri rj (tie m) = s.smallLarge ri rj (tie m) := by
    simp only [State.smallLarge, ← hinv.count_eq ri hri.1, ← hinv.count_eq rj hrj.1]
  rw [hsl_eq]
  set sl := s.smallLarge ri rj (tie m)
  set small := sl.1
  set large := sl.2
  have hsl : (small = ri ∧ large = rj) ∨ (small = rj ∧ large = ri) := by
    dsimp only [small, large, sl, State.smallLarge]
    split_ifs <;> simp
  have hsmall : s.father small = none := by
    rcases hsl with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> [exact hri.1; exact hrj.1]
  have hlarge : s.father large = none := by
    rcases hsl with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> [exact hrj.1; exact hri.1]
  have hsmall' : s'.father small = none := (hinv.root_iff small).mp hsmall
  have hlarge' : s'.father large = none := (hinv.root_iff large).mp hlarge
  have hsl_ne : small ≠ large := by
    rcases hsl with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;> rw [hs, hl] <;> [exact hne; exact Ne.symm hne]
  have hroot_s : ∀ r, (s.link small large k).father r = none ↔ s.father r = none ∧ r ≠ small := by
    intro r; simp only [State.link]
    by_cases h : r = small
    · subst h; simp [Function.update_self]
    · rw [Function.update_of_ne h]; simp [h]
  have hroot_s' : ∀ r, (s'.link small large k).father r = none ↔ s'.father r = none ∧ r ≠ small := by
    intro r; simp only [State.link]
    by_cases h : r = small
    · subst h; simp [Function.update_self]
    · rw [Function.update_of_ne h]; simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hinv.isForest_s v with ⟨r', hr', d, hd⟩
    have hd' : anc (s.link small large k).father v d = some r' :=
      link_anc_of_anc (large := large) hsmall hd
    by_cases h : r' = small
    · subst h
      refine ⟨large, (hroot_s large).mpr ⟨hlarge, Ne.symm hsl_ne⟩, d + 1, ?_⟩
      change (anc (s.link small large k).father v d).bind (s.link small large k).father = some large
      rw [hd']; simp [State.link, Function.update_self]
    · exact ⟨r', (hroot_s r').mpr ⟨hr', h⟩, d, hd'⟩
  · intro v
    rcases hinv.isForest_s' v with ⟨r', hr', d, hd⟩
    have hd' : anc (s'.link small large k).father v d = some r' :=
      link_anc_of_anc (large := large) hsmall' hd
    by_cases h : r' = small
    · subst h
      refine ⟨large, (hroot_s' large).mpr ⟨hlarge', Ne.symm hsl_ne⟩, d + 1, ?_⟩
      change (anc (s'.link small large k).father v d).bind (s'.link small large k).father = some large
      rw [hd']; simp [State.link, Function.update_self]
    · exact ⟨r', (hroot_s' r').mpr ⟨hr', h⟩, d, hd'⟩
  · intro r; rw [hroot_s, hroot_s', hinv.root_iff]
  · intro r₁ r₂ hr₁ hr₂ hnm
    rcases (hroot_s r₁).mp hr₁ with ⟨hr₁s, hne₁⟩
    rcases (hroot_s r₂).mp hr₂ with ⟨hr₂s, hne₂⟩
    simp only [State.link] at hnm
    by_cases h1 : r₁ = large <;> by_cases h2 : r₂ = large
    · rw [h1, h2]
    · subst h1
      rw [Function.update_self, Function.update_of_ne h2] at hnm
      have hmem := huniq_k r₂ ⟨hr₂s, hnm.symm⟩
      rcases hsl with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;> rcases hmem with h | h <;>
        (try exact (hne₂ (h.trans hs.symm)).elim) <;> (try exact (h2 (h.trans hl.symm)).elim)
    · subst h2
      rw [Function.update_self, Function.update_of_ne h1] at hnm
      have hmem := huniq_k r₁ ⟨hr₁s, hnm⟩
      rcases hsl with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;> rcases hmem with h | h <;>
        (try exact (hne₁ (h.trans hs.symm)).elim) <;> (try exact (h1 (h.trans hl.symm)).elim)
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hnm
      exact hinv.unique_name r₁ r₂ hr₁s hr₂s hnm
  · intro r hr
    rcases (hroot_s r).mp hr with ⟨hrs, _⟩
    simp only [State.link]
    by_cases h : r = large
    · subst h; simp [Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.name_eq r hrs
  · intro r hr
    rcases (hroot_s r).mp hr with ⟨hrs, _⟩
    simp only [State.link]
    by_cases h : r = large
    · subst h
      simp only [Function.update_self]
      rw [hinv.count_eq large hlarge, hinv.count_eq small hsmall]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.count_eq r hrs
  · intro x r hr
    rcases (hroot_s r).mp hr with ⟨hrs, hne_s⟩
    have hdesc_s : IsDesc (s.link small large k).father x r ↔
        IsDesc s.father x r ∨ (r = large ∧ IsDesc s.father x small) := by
      constructor
      · rintro ⟨d, hd⟩
        rcases link_anc_cases hsmall hlarge hsl_ne hd with h1 | ⟨rfl, d', _, h2⟩
        · exact Or.inl ⟨d, h1⟩
        · exact Or.inr ⟨rfl, d', h2⟩
      · rintro (⟨d, hd⟩ | ⟨rfl, d, hd⟩)
        · exact ⟨d, link_anc_of_anc hsmall hd⟩
        · refine ⟨d + 1, ?_⟩
          have hd' : anc (s.link small large k).father x d = some small :=
            link_anc_of_anc (large := large) hsmall hd
          change (anc (s.link small large k).father x d).bind (s.link small large k).father = some large
          rw [hd']
          simp [State.link, Function.update_self]
    have hdesc_s' : IsDesc (s'.link small large k).father x r ↔
        IsDesc s'.father x r ∨ (r = large ∧ IsDesc s'.father x small) := by
      constructor
      · rintro ⟨d, hd⟩
        rcases link_anc_cases hsmall' hlarge' hsl_ne hd with h1 | ⟨rfl, d', _, h2⟩
        · exact Or.inl ⟨d, h1⟩
        · exact Or.inr ⟨rfl, d', h2⟩
      · rintro (⟨d, hd⟩ | ⟨rfl, d, hd⟩)
        · exact ⟨d, link_anc_of_anc hsmall' hd⟩
        · refine ⟨d + 1, ?_⟩
          have hd' : anc (s'.link small large k).father x d = some small :=
            link_anc_of_anc (large := large) hsmall' hd
          change (anc (s'.link small large k).father x d).bind (s'.link small large k).father = some large
          rw [hd']
          simp [State.link, Function.update_self]
    rw [hdesc_s, hdesc_s', hinv.desc_root_iff x r hrs, hinv.desc_root_iff x small hsmall]
  · intro w v hwv
    rcases hwv with ⟨d, hd_pos, hd⟩
    rcases link_anc_cases hsmall hlarge hsl_ne hd with h1 | ⟨rfl, d', rfl, h2⟩
    · rcases hinv.properDesc_imp w v ⟨d, hd_pos, h1⟩ with ⟨k', hk'_pos, hk'⟩
      exact ⟨k', hk'_pos, link_anc_of_anc hsmall' hk'⟩
    · rcases (hinv.desc_root_iff w small hsmall).mp ⟨d', h2⟩ with ⟨k', hk'⟩
      refine ⟨k' + 1, Nat.succ_pos _, ?_⟩
      have hk'' : anc (s'.link small large k).father w k' = some small :=
        link_anc_of_anc (large := large) hsmall' hk'
      change (anc (s'.link small large k).father w k').bind (s'.link small large k).father = some large
      rw [hk'']
      simp [State.link, Function.update_self]

lemma run_append_split {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m : ℕ}
    {s s'' : State n} {σ₁ σ₂ : List (Instr n)} {cost : ℕ}
    (h : RunWith pc tie m s (σ₁ ++ σ₂) cost s'') :
    ∃ m' s' c₁ c₂, cost = c₁ + c₂ ∧ RunWith pc tie m s σ₁ c₁ s' ∧ RunWith pc tie m' s' σ₂ c₂ s'' := by
  induction σ₁ generalizing m s cost with
  | nil => exact ⟨m, s, 0, cost, (Nat.zero_add _).symm, RunWith.nil m s, h⟩
  | cons ins rest ih =>
    cases h with
    | @cons _ m₁ _ s₁ _ _ _ c c' hstep hrest =>
      rcases ih hrest with ⟨m', s', c₁, c₂, rfl, h1, h2⟩
      exact ⟨m', s', c + c₁, c₂, (Nat.add_assoc _ _ _).symm, RunWith.cons hstep h1, h2⟩

lemma sync_run {n : ℕ} {tie : ℕ → Bool} {m : ℕ} {s s_end s' s'_end : State n}
    {σ : List (Instr n)} {c c' : ℕ}
    (hinv : SyncInv s s')
    (hrun : Run tie m s σ c s_end)
    (hrun' : Run tie m s' (unionsOnly σ) c' s'_end) :
    SyncInv s_end s'_end := by
  induction hrun generalizing s' c' s'_end with
  | nil _ _ =>
    simp only [unionsOnly, List.filter_nil] at hrun'
    cases hrun'
    exact hinv
  | @cons m m₁ s s₁ s_end ins rest c₁ c₂ hstep hrest ih =>
    cases hstep with
    | @find i r l hp hl =>
      have hu : unionsOnly (.find i :: rest) = unionsOnly rest := by
        simp [unionsOnly, Instr.isUnion]
      rw [hu] at hrun'
      exact ih (syncInv_find hinv hp hl) hrun'
    | @union i j k ri rj hri hrj hne huniq_k =>
      have hu : unionsOnly (.union i j k :: rest) = .union i j k :: unionsOnly rest := rfl
      rw [hu] at hrun'
      cases hrun' with
      | cons hstep' hrest' =>
        cases hstep' with
        | union hri' hrj' _ _ =>
          exact ih (syncInv_union hinv hri hrj hne huniq_k hri' hrj') hrest'

lemma unions_mono_properDesc {n : ℕ} {tie : ℕ → Bool} {m : ℕ} {s s' : State n}
    {τ : List (Instr n)} {c : ℕ}
    (hunions : ∀ ins ∈ τ, ins.isUnion = true)
    (hf : IsForest s.father)
    (hrun : Run tie m s τ c s') :
    IsForest s'.father ∧ ∀ w v : Fin n, IsProperDesc s.father w v → IsProperDesc s'.father w v := by
  induction hrun with
  | nil _ _ => exact ⟨hf, fun _ _ h => h⟩
  | @cons m m₁ s s₁ s' ins rest c₁ c₂ hstep hrest ih =>
    have hins : ins.isUnion = true := hunions ins (List.mem_cons_self ..)
    have hrest_u : ∀ x ∈ rest, x.isUnion = true := fun x hx => hunions x (List.mem_cons_of_mem _ hx)
    cases hstep with
    | find => simp [Instr.isUnion] at hins
    | @union i j k ri rj hri hrj hne _ =>
      set sl := s.smallLarge ri rj (tie m)
      set small := sl.1
      set large := sl.2
      have hsl : (small = ri ∧ large = rj) ∨ (small = rj ∧ large = ri) := by
        dsimp only [small, large, sl, State.smallLarge]
        split_ifs <;> simp
      have hsmall : s.father small = none := by
        rcases hsl with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> [exact hri.1; exact hrj.1]
      have hlarge : s.father large = none := by
        rcases hsl with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> [exact hrj.1; exact hri.1]
      have hsl_ne : small ≠ large := by
        rcases hsl with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;> rw [hs, hl] <;> [exact hne; exact Ne.symm hne]
      have hf₁ : IsForest (s.link small large k).father := by
        intro v
        rcases hf v with ⟨r', hr', d, hd⟩
        have hd' : anc (s.link small large k).father v d = some r' :=
          link_anc_of_anc (large := large) hsmall hd
        by_cases h : r' = small
        · subst h
          refine ⟨large, ?_, d + 1, ?_⟩
          · simp [State.link, Function.update_of_ne (Ne.symm hsl_ne), hlarge]
          · change (anc (s.link small large k).father v d).bind (s.link small large k).father = some large
            rw [hd']; simp [State.link, Function.update_self]
        · exact ⟨r', by simp [State.link, Function.update_of_ne h, hr'], d, hd'⟩
      rcases ih hrest_u hf₁ with ⟨hf', hmono⟩
      refine ⟨hf', ?_⟩
      intro w v hwv
      apply hmono
      rcases hwv with ⟨d, hd_pos, hd⟩
      exact ⟨d, hd_pos, link_anc_of_anc hsmall hd⟩

end Lemma43Helper

theorem solution {n : ℕ} (tie : ℕ → Bool) (σ₁ σ₂ : List (Instr n)) (cost₁ : ℕ) (s s' : State n)
    (hrun : Run tie 0 (init n) σ₁ cost₁ s) (hs' : IsRankForest tie (σ₁ ++ σ₂) s')
    (w v : Fin n) (hwv : IsProperDesc s.father w v) :
    rank s' w < rank s' v := by
  rcases hs' with ⟨cost', hrun'⟩
  have hsplit_u : unionsOnly (σ₁ ++ σ₂) = unionsOnly σ₁ ++ unionsOnly σ₂ := by
    simp [unionsOnly, List.filter_append]
  rw [hsplit_u] at hrun'
  rcases Lemma43Helper.run_append_split hrun' with ⟨m₁, s₁', c₁', c₂', _, hrun₁', hrun₂'⟩
  have hsync := Lemma43Helper.sync_run (Lemma43Helper.syncInv_init n) hrun hrun₁'
  have hunions₂ : ∀ ins ∈ unionsOnly σ₂, ins.isUnion = true := fun ins hins =>
    (List.mem_filter.mp hins).2
  rcases Lemma43Helper.unions_mono_properDesc hunions₂ hsync.isForest_s' hrun₂' with ⟨hforest', hmono⟩
  have hwv₁ : IsProperDesc s₁'.father w v := hsync.properDesc_imp w v hwv
  have hwv' : IsProperDesc s'.father w v := hmono w v hwv₁
  exact Lemma43Helper.height_lt_of_properDesc hforest' hwv'
