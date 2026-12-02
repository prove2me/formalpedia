-- Prove2me | solution 1 for SkipListConc.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:46:39.943721+00:00
-- url     : https://prove2.me/submissions/9979e935-eaf3-4d0d-838a-5e2708f2e1f4

import Mathlib
import Definitions.hex_78.hex_5f.Def_SkipListConc_levelSteps
import Definitions.hex_41.hex_6f.Def_SkipListConc_horSteps
import Definitions.hex_7c.hex_4b.Def_SkipListConc_failuresBefore

section
namespace SkipListConc.Dev.L41A

open SkipListConc

/-- number of successes among the first `n` trials -/
noncomputable def sc (B : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun i => B i = true).card

lemma sc_succ (B : ℕ → Bool) (n : ℕ) : sc B (n + 1) = sc B n + (if B n = true then 1 else 0) := by
  unfold sc
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : B n = true
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]; simp

lemma sc_mono (B : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : sc B m ≤ sc B n := by
  unfold sc
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma sc_add (B : ℕ → Bool) (n k : ℕ) : sc B (n + k) ≤ sc B n + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, sc_succ]; split_ifs <;> omega

lemma sc_le_count (u : List Bool) (B : ℕ → Bool)
    (hB : ∀ k, k < u.length → B k = true → u.getD k false = true) :
    ∀ n, n ≤ u.length → sc B n ≤ (u.take n).count true := by
  intro n
  induction n with
  | zero => intro _; simp [sc]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    rw [sc_succ]
    have hk : (u.take (n + 1)) = u.take n ++ [u.getD n false] := by
      rw [List.take_add_one]
      have : u[n]? = some (u.getD n false) := by
        rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_getElem (show n < u.length by omega)]
      rw [this]; rfl
    rw [hk, List.count_append]
    by_cases hb : B n = true
    · have := hB n (by omega) hb
      have e : List.count true [u.getD n false] = 1 := by rw [this]; simp
      rw [if_pos hb, e]; omega
    · rw [if_neg hb]; omega

lemma count_add_len (u : List Bool) : u.count true + u.count false = u.length := by
  induction u with
  | nil => simp
  | cons a u ih => cases a <;> simp <;> omega

/-- pointwise comparison: the failures among the first `m` flips are failures of `B` before the
`r`-th success whenever the first `m` flips contain fewer than `r` successes. -/
lemma pw {Ω : Type*} (u : List Bool) (B : ℕ → Ω → Bool) (ω : Ω)
    (hB : ∀ k, k < u.length → B k ω = true → u.getD k false = true)
    (m : ℕ) (hm : m ≤ u.length) (r : ℕ) (hr : (u.take m).count true < r) :
    (((u.take m).count false : ℕ) : ℕ∞) ≤ failuresBefore B r ω := by
  unfold failuresBefore
  split_ifs with hex
  · have hsc := sc_le_count u (fun i => B i ω) hB m hm
    have hlen : (u.take m).length = m := by simp [List.length_take]; omega
    have hcf := count_add_len (u.take m)
    set s := Nat.find hex with hs
    have hrs : r ≤ sc (fun i => B i ω) s := Nat.find_spec hex
    have hms : m < s := by
      by_contra hcon
      have := sc_mono (fun i => B i ω) (not_lt.1 hcon)
      omega
    have hmin : sc (fun i => B i ω) (s - 1) < r := by
      have := Nat.find_min hex (show s - 1 < s by omega)
      simpa [sc] using this
    have hsr : sc (fun i => B i ω) s ≤ sc (fun i => B i ω) (s - 1) + 1 := by
      have := sc_add (fun i => B i ω) (s - 1) 1
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hb := sc_add (fun i => B i ω) m (s - m)
    rw [Nat.add_sub_cancel' hms.le] at hb
    exact_mod_cast (by omega : (u.take m).count false ≤ s - r)
  · exact le_top

set_option linter.unusedSectionVars false

section walk

variable {α : Type*} [LinearOrder α]

/-- the flips (up/left, threshold) made at one node of height `a`, entered at running max `M` -/
def blk (ρ : ℕ → ℝ) (M a : ℕ) : List (Bool × ℝ) :=
  if M < a then (true, ρ M) :: blk ρ (M + 1) a else [(false, 0)]
termination_by a - M

lemma blk_lt (ρ : ℕ → ℝ) (M a : ℕ) (h : M < a) : blk ρ M a = (true, ρ M) :: blk ρ (M + 1) a := by
  rw [blk]; simp [h]

lemma blk_ge (ρ : ℕ → ℝ) (M a : ℕ) (h : ¬ M < a) : blk ρ M a = [(false, 0)] := by
  rw [blk]; simp [h]

def walk (ρ : α → ℕ → ℝ) (v : α → ℕ) : ℕ → List α → List (Bool × ℝ)
  | _, [] => []
  | M, y :: L => if v y < M then walk ρ v M L else blk (ρ y) M (v y) ++ walk ρ v (v y) L

def recs (v : α → ℕ) : ℕ → List α → ℕ
  | _, [] => 0
  | M, y :: L => if v y < M then recs v M L else 1 + recs v (v y) L

def fm (v : α → ℕ) : ℕ → List α → ℕ
  | M, [] => M
  | M, y :: L => if v y < M then fm v M L else fm v (v y) L

def ph (v : α → ℕ) : ℕ → List α → ℕ
  | _, [] => 0
  | M, y :: L => if v y < M then ph v M L else if v y = M then 1 + ph v M L else 0

lemma blk_fst (ρ : ℕ → ℝ) (M a : ℕ) (h : M ≤ a) :
    (blk ρ M a).map Prod.fst = List.replicate (a - M) true ++ [false] := by
  induction hk : a - M generalizing M with
  | zero =>
    have : ¬ M < a := by omega
    rw [blk_ge _ _ _ this]; simp
  | succ k ih =>
    have : M < a := by omega
    rw [blk_lt _ _ _ this, List.map_cons, ih (M + 1) (by omega) (by omega),
      List.replicate_succ]
    rfl

lemma blk_snd_false (ρ : ℕ → ℝ) (M a : ℕ) :
    ∀ e ∈ blk ρ M a, e.1 = false → e.2 = 0 := by
  induction hk : a - M generalizing M with
  | zero =>
    have : ¬ M < a := by omega
    rw [blk_ge _ _ _ this]; intro e he h; simp at he; subst he; rfl
  | succ k ih =>
    have : M < a := by omega
    rw [blk_lt _ _ _ this]
    intro e he h
    rcases List.mem_cons.1 he with rfl | he
    · simp at h
    · exact ih (M + 1) (by omega) e he h

lemma walk_snd_false (ρ : α → ℕ → ℝ) (v : α → ℕ) :
    ∀ (L : List α) (M : ℕ), ∀ e ∈ walk ρ v M L, e.1 = false → e.2 = 0 := by
  intro L
  induction L with
  | nil => intro M e he; simp [walk] at he
  | cons y L ih =>
    intro M e he h
    unfold walk at he
    split_ifs at he with hlt
    · exact ih M e he h
    · rcases List.mem_append.1 he with he | he
      · exact blk_snd_false _ _ _ e he h
      · exact ih _ e he h

lemma blk_countF (ρ : ℕ → ℝ) (M a : ℕ) (h : M ≤ a) :
    ((blk ρ M a).map Prod.fst).count false = 1 ∧ ((blk ρ M a).map Prod.fst).count true = a - M := by
  rw [blk_fst _ _ _ h]
  simp [List.count_replicate]

lemma walk_count (ρ : α → ℕ → ℝ) (v : α → ℕ) :
    ∀ (L : List α) (M : ℕ),
      ((walk ρ v M L).map Prod.fst).count false = recs v M L ∧
      ((walk ρ v M L).map Prod.fst).count true = fm v M L - M ∧ M ≤ fm v M L := by
  intro L
  induction L with
  | nil => intro M; simp [walk, recs, fm]
  | cons y L ih =>
    intro M
    by_cases hlt : v y < M
    · simp only [walk, recs, fm, if_pos hlt]; exact ih M
    · simp only [walk, recs, fm, if_neg hlt]
      obtain ⟨h1, h2, h3⟩ := ih (v y)
      obtain ⟨b1, b2⟩ := blk_countF (ρ y) M (v y) (by omega)
      rw [List.map_append, List.count_append, List.count_append, b1, b2, h1, h2]
      refine ⟨by omega, by omega, by omega⟩

lemma fm_le (v : α → ℕ) (K : ℕ) : ∀ (L : List α) (M : ℕ), M ≤ K → (∀ y ∈ L, v y ≤ K) →
    fm v M L ≤ K := by
  intro L
  induction L with
  | nil => intro M h _; simpa [fm] using h
  | cons y L ih =>
    intro M hM hL
    unfold fm
    split_ifs with hlt
    · exact ih M hM (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    · exact ih _ (hL y List.mem_cons_self) (fun z hz => hL z (List.mem_cons_of_mem _ hz))

lemma walk_prefix (ρ : α → ℕ → ℝ) (v : α → ℕ) :
    ∀ (L : List α) (M : ℕ), ∃ rest : List Bool,
      (walk ρ v M L).map Prod.fst = List.replicate (ph v M L) false ++ rest := by
  intro L
  induction L with
  | nil => intro M; exact ⟨[], by simp [walk, ph]⟩
  | cons y L ih =>
    intro M
    by_cases hlt : v y < M
    · simp only [walk, ph, if_pos hlt]; exact ih M
    · by_cases heq : v y = M
      · subst heq
        obtain ⟨r, hr⟩ := ih (v y)
        refine ⟨r, ?_⟩
        simp only [walk, ph, if_neg hlt, if_true]
        rw [blk_ge _ _ _ (lt_irrefl _), List.map_append, hr]
        rw [add_comm 1, List.replicate_succ]; simp
      · simp only [walk, ph, if_neg hlt, if_neg heq]
        exact ⟨(blk (ρ y) M (v y)).map Prod.fst ++ (walk ρ v (v y) L).map Prod.fst,
          by rw [List.map_append]; simp⟩


lemma recs_card (v : α → ℕ) : ∀ (L : List α), L.Pairwise (fun a b => b < a) → ∀ M : ℕ,
    recs v M L = (L.toFinset.filter (fun y => M ≤ v y ∧ ∀ w ∈ L, y < w → v w ≤ v y)).card := by
  classical
  intro L
  induction L with
  | nil => intro _ M; simp [recs]
  | cons y L ih =>
    intro hP M
    rw [List.pairwise_cons] at hP
    obtain ⟨hy, hL⟩ := hP
    have hyL : y ∉ L := fun h => lt_irrefl _ (hy y h)
    have hset : (y :: L).toFinset = insert y L.toFinset := by simp
    by_cases hlt : v y < M
    · have e : (insert y L.toFinset).filter
          (fun z => M ≤ v z ∧ ∀ w ∈ y :: L, z < w → v w ≤ v z) =
          L.toFinset.filter (fun z => M ≤ v z ∧ ∀ w ∈ L, z < w → v w ≤ v z) := by
        rw [Finset.filter_insert, if_neg (by omega)]
        apply Finset.filter_congr
        intro z hz
        simp only [List.mem_toFinset] at hz
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          intro w hw hzw
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · exact h2 w hw hzw
      rw [hset, e, ← ih hL M]
      simp [recs, hlt]
    · have e : (insert y L.toFinset).filter
          (fun z => M ≤ v z ∧ ∀ w ∈ y :: L, z < w → v w ≤ v z) =
          insert y (L.toFinset.filter (fun z => v y ≤ v z ∧ ∀ w ∈ L, z < w → v w ≤ v z)) := by
        rw [Finset.filter_insert, if_pos]
        · congr 1
          apply Finset.filter_congr
          intro z hz
          simp only [List.mem_toFinset] at hz
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 y List.mem_cons_self (hy z hz), fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, ?_⟩
            intro w hw hzw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact h1
            · exact h2 w hw hzw
        · refine ⟨by omega, ?_⟩
          intro w hw hyw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact absurd hyw (lt_irrefl _)
          · exact absurd (hy w hw) (not_lt.2 hyw.le)
      rw [hset, e, Finset.card_insert_of_notMem, ← ih hL (v y)]
      · simp [recs, hlt]; omega
      · simp [hyL]

lemma ph_card (v : α → ℕ) : ∀ (L : List α), L.Pairwise (fun a b => b < a) → ∀ M : ℕ,
    ph v M L = (L.toFinset.filter (fun y => v y = M ∧ ∀ w ∈ L, y < w → v w ≤ M)).card := by
  classical
  intro L
  induction L with
  | nil => intro _ M; simp [ph]
  | cons y L ih =>
    intro hP M
    rw [List.pairwise_cons] at hP
    obtain ⟨hy, hL⟩ := hP
    have hyL : y ∉ L := fun h => lt_irrefl _ (hy y h)
    have hset : (y :: L).toFinset = insert y L.toFinset := by simp
    rw [hset]
    by_cases hlt : v y < M
    · have e : (insert y L.toFinset).filter
          (fun z => v z = M ∧ ∀ w ∈ y :: L, z < w → v w ≤ M) =
          L.toFinset.filter (fun z => v z = M ∧ ∀ w ∈ L, z < w → v w ≤ M) := by
        rw [Finset.filter_insert, if_neg (by omega)]
        apply Finset.filter_congr
        intro z hz
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          intro w hw hzw
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · exact h2 w hw hzw
      rw [e, ← ih hL M]
      simp [ph, hlt]
    · by_cases heq : v y = M
      · have e : (insert y L.toFinset).filter
            (fun z => v z = M ∧ ∀ w ∈ y :: L, z < w → v w ≤ M) =
            insert y (L.toFinset.filter (fun z => v z = M ∧ ∀ w ∈ L, z < w → v w ≤ M)) := by
          rw [Finset.filter_insert, if_pos]
          · congr 1
            apply Finset.filter_congr
            intro z hz
            simp only [List.mem_toFinset] at hz
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              intro w hw hzw
              rcases List.mem_cons.1 hw with rfl | hw
              · omega
              · exact h2 w hw hzw
          · refine ⟨heq, ?_⟩
            intro w hw hyw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact absurd hyw (lt_irrefl _)
            · exact absurd (hy w hw) (not_lt.2 hyw.le)
        rw [e, Finset.card_insert_of_notMem, ← ih hL M]
        · simp [ph, hlt, heq]; omega
        · simp [hyL]
      · have e : (insert y L.toFinset).filter
            (fun z => v z = M ∧ ∀ w ∈ y :: L, z < w → v w ≤ M) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro z hz ⟨h1, h2⟩
          simp only [Finset.mem_insert, List.mem_toFinset] at hz
          rcases hz with rfl | hz
          · exact heq h1
          · have := h2 y List.mem_cons_self (hy z hz)
            omega
        rw [e]; simp [ph, hlt, heq]

lemma hor_eq (S : Finset α) (v : α → ℕ) (x : α) (hx : x ∈ S) (L : List α)
    (hL : L.Pairwise (fun a b => b < a)) (hLS : L.toFinset = S.filter (· < x)) :
    horSteps S v x = 1 + recs v (v x) L := by
  classical
  have hmem : ∀ y, y ∈ L ↔ y ∈ S ∧ y < x := by
    intro y
    have := Finset.ext_iff.1 hLS y
    simpa using this
  set R := S.filter (fun y => y ≤ x ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v y) with hR
  have h1 : horSteps S v x = R.card := by
    unfold horSteps
    rw [Finset.card_eq_sum_card_fiberwise (f := v) (t := Finset.Icc (v x) (S.sup v)) (s := R)]
    · apply Finset.sum_congr rfl
      intro ℓ _
      unfold levelSteps
      congr 1
      ext y
      simp only [hR, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hyx, hℓ, hw⟩
        have := hw y hy le_rfl hyx
        exact ⟨⟨hy, hyx, fun w hw' h1 h2 => by have := hw w hw' h1 h2; omega⟩, by omega⟩
      · rintro ⟨⟨hy, hyx, hw⟩, rfl⟩
        exact ⟨hy, hyx, le_rfl, hw⟩
    · intro y hy
      obtain ⟨hyS, hyx, hw⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_Icc.2 ⟨hw x hx hyx le_rfl, Finset.le_sup (f := v) hyS⟩
  have h2 : R = insert x (L.toFinset.filter (fun y => v x ≤ v y ∧ ∀ w ∈ L, y < w → v w ≤ v y)) := by
    ext y
    simp only [hR, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨hy, hyx, hw⟩
      rcases hyx.eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · refine Or.inr ⟨(hmem y).2 ⟨hy, hlt⟩, hw x hx hyx le_rfl, ?_⟩
        intro w hwL hyw
        have := (hmem w).1 hwL
        exact hw w this.1 hyw.le this.2.le
    · rintro (rfl | ⟨hyL, h1, h2⟩)
      · exact ⟨hx, le_rfl, fun w hw h1 h2 => by rw [le_antisymm h2 h1]⟩
      · have := (hmem y).1 hyL
        refine ⟨this.1, this.2.le, ?_⟩
        intro w hw hyw hwx
        rcases hyw.eq_or_lt with rfl | hlt
        · exact le_rfl
        · rcases hwx.eq_or_lt with rfl | hlt2
          · exact h1
          · exact h2 w ((hmem w).2 ⟨hw, hlt2⟩) hlt
  have hxn : x ∉ L.toFinset.filter (fun y => v x ≤ v y ∧ ∀ w ∈ L, y < w → v w ≤ v y) := by
    simp only [Finset.mem_filter, List.mem_toFinset]
    intro ⟨h, _⟩
    exact lt_irrefl _ ((hmem x).1 h).2
  rw [h1, h2, Finset.card_insert_of_notMem hxn, ← recs_card v L hL]
  omega

lemma level_eq (S : Finset α) (v : α → ℕ) (x : α) (hx : x ∈ S) (L : List α)
    (hL : L.Pairwise (fun a b => b < a)) (hLS : L.toFinset = S.filter (· < x)) :
    levelSteps S v x (v x) = 1 + ph v (v x) L := by
  classical
  have hmem : ∀ y, y ∈ L ↔ y ∈ S ∧ y < x := by
    intro y
    have := Finset.ext_iff.1 hLS y
    simpa using this
  have h2 : S.filter (fun y => y ≤ x ∧ v x ≤ v y ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v x) =
      insert x (L.toFinset.filter (fun y => v y = v x ∧ ∀ w ∈ L, y < w → v w ≤ v x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨hy, hyx, hxy, hw⟩
      rcases hyx.eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · refine Or.inr ⟨(hmem y).2 ⟨hy, hlt⟩, ?_, ?_⟩
        · have := hw y hy le_rfl hyx; omega
        · intro w hwL hyw
          have := (hmem w).1 hwL
          exact hw w this.1 hyw.le this.2.le
    · rintro (rfl | ⟨hyL, h1, h2⟩)
      · exact ⟨hx, le_rfl, le_rfl, fun w hw h1 h2 => by rw [le_antisymm h2 h1]⟩
      · have := (hmem y).1 hyL
        refine ⟨this.1, this.2.le, by omega, ?_⟩
        intro w hw hyw hwx
        rcases hyw.eq_or_lt with rfl | hlt
        · omega
        · rcases hwx.eq_or_lt with rfl | hlt2
          · exact le_rfl
          · exact h2 w ((hmem w).2 ⟨hw, hlt2⟩) hlt
  have hxn : x ∉ L.toFinset.filter (fun y => v y = v x ∧ ∀ w ∈ L, y < w → v w ≤ v x) := by
    simp only [Finset.mem_filter, List.mem_toFinset]
    intro ⟨h, _⟩
    exact lt_irrefl _ ((hmem x).1 h).2
  unfold levelSteps
  have h3 : (S.filter fun y => y ≤ x ∧ v x ≤ v y ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v x) = 
      S.filter fun y => y ≤ x ∧ v x ≤ v y ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v x := rfl
  rw [show (S.filter fun y => y ≤ x ∧ v x ≤ v y ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v x) =
      S.filter (fun y => y ≤ x ∧ v x ≤ v y ∧ ∀ w ∈ S, y ≤ w → w ≤ x → v w ≤ v x) from rfl, h2,
    Finset.card_insert_of_notMem hxn, ← ph_card v L hL]
  omega

end walk

end SkipListConc.Dev.L41A
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SkipListConc.Dev.L41C

open SkipListConc.Dev.L41A

/-- probability that a coin with threshold `t` shows `c` -/
noncomputable def wtR (t : ℝ) (c : Bool) : ℝ≥0∞ := ENNReal.ofReal (if c then t else 1 - t)

/-- probability that coins with thresholds `ts` (padded with `p`) show the pattern `b` -/
noncomputable def wt (p : ℝ) : List ℝ → List Bool → ℝ≥0∞
  | _, [] => 1
  | ts, c :: b => wtR (ts.headD p) c * wt p ts.tail b

lemma wt_ne_top (p : ℝ) : ∀ (b : List Bool) (ts : List ℝ), wt p ts b ≠ ⊤ := by
  intro b
  induction b with
  | nil => intro ts; simp [wt]
  | cons c b ih =>
    intro ts
    simp only [wt]
    exact ENNReal.mul_ne_top (by unfold wtR; exact ENNReal.ofReal_ne_top) (ih _)

/-- the probability weight of the rest of a pattern after one node's block -/
noncomputable def wblock (ρ : ℕ → ℝ) (M a : ℕ) :
    List Bool → (List Bool → ℝ≥0∞) → ℝ≥0∞
  | [], _ => 1
  | c :: b, k => if M < a then wtR (ρ M) c * wblock ρ (M + 1) a b k else wtR 0 c * k b

lemma wt_blk (p : ℝ) (ρ : ℕ → ℝ) (a : ℕ) (T : List (Bool × ℝ)) :
    ∀ (b : List Bool) (M : ℕ), M ≤ a →
      wt p ((blk ρ M a ++ T).map Prod.snd) b = wblock ρ M a b (wt p (T.map Prod.snd)) := by
  intro b
  induction b with
  | nil => intro M _; simp [wt, wblock]
  | cons c b ih =>
    intro M hM
    by_cases h : M < a
    · rw [blk_lt _ _ _ h]
      simp only [List.cons_append, List.map_cons, wt, List.headD_cons, List.tail_cons, wblock,
        if_pos h]
      rw [ih (M + 1) (by omega)]
    · rw [blk_ge _ _ _ h]
      simp only [List.singleton_append, List.map_cons, wt, List.headD_cons, List.tail_cons,
        wblock, if_neg h]

lemma wblock_lintegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : ℕ → ℝ) (a : ℕ) (g : List Bool → Ω → ℝ≥0∞) :
    ∀ (b : List Bool) (M : ℕ),
      ∫⁻ ω, wblock ρ M a b (fun b' => g b' ω) ∂P = wblock ρ M a b (fun b' => ∫⁻ ω, g b' ω ∂P) := by
  intro b
  induction b with
  | nil => intro M; simp [wblock]
  | cons c b ih =>
    intro M
    by_cases h : M < a
    · simp only [wblock, if_pos h]
      rw [lintegral_const_mul' _ _ (by unfold wtR; exact ENNReal.ofReal_ne_top), ih]
    · simp only [wblock, if_neg h]
      rw [lintegral_const_mul' _ _ (by unfold wtR; exact ENNReal.ofReal_ne_top)]

/-- the one-node identity: with hazard thresholds `ρ`, the block coins of one node are
Bernoulli(`p`) in the averaged sense. -/
lemma scalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (X : Ω → ℕ) (hX : Measurable X) (ρ : ℕ → ℝ)
    (hρ : ∀ l, 1 ≤ l → 0 ≤ ρ l ∧ ρ l ≤ 1 ∧
      ENNReal.ofReal (ρ l) * P {ω | l + 1 ≤ X ω} = ENNReal.ofReal p * P {ω | l ≤ X ω}) :
    ∀ (b : List Bool) (M : ℕ), 1 ≤ M →
      ∫⁻ ω, (if X ω < M then wt p [] b else wblock ρ M (X ω) b (wt p [])) ∂P = wt p [] b := by
  intro b
  induction b with
  | nil => intro M _; simp [wblock, wt]
  | cons c b ih =>
    intro M hM
    obtain ⟨hρ0, hρ1, hρe⟩ := hρ M hM
    have ihM := ih (M + 1) (by omega)
    set W : ℝ≥0∞ := wt p [] b with hW
    have hWt : W ≠ ⊤ := wt_ne_top p b []
    have hWc : wt p [] (c :: b) = wtR p c * W := by simp [wt, hW]
    -- measurable pieces
    have mA : MeasurableSet {ω | X ω < M} := hX measurableSet_Iio
    have mE : MeasurableSet {ω | X ω = M} := hX (measurableSet_singleton M)
    have mG : MeasurableSet {ω | M < X ω} := hX measurableSet_Ioi
    set A := P {ω | X ω < M} with hA
    set E := P {ω | X ω = M} with hE
    set G := P {ω | M < X ω} with hG
    have hsum : A + E + G = 1 := by
      have h1 : {ω | X ω < M} ∪ {ω | X ω = M} ∪ {ω | M < X ω} = Set.univ := by
        ext ω; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rcases lt_trichotomy (X ω) M with h | h | h <;> simp [h]
      have h2 : Disjoint ({ω | X ω < M} ∪ {ω | X ω = M}) {ω | M < X ω} := by
        rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_union, Set.mem_setOf_eq] at h1 h2; omega
      have h3 : Disjoint {ω | X ω < M} {ω | X ω = M} := by
        rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_setOf_eq] at h1 h2; omega
      rw [← measure_union h3 mE, ← measure_union h2 mG, h1]; simp
    have hGe : P {ω | M + 1 ≤ X ω} = G := by congr 1
    have hEG : P {ω | M ≤ X ω} = E + G := by
      rw [← measure_union _ mG]
      · congr 1; ext ω; simp only [Set.mem_union, Set.mem_setOf_eq]; omega
      · rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_setOf_eq] at h1 h2; omega
    rw [hGe, hEG] at hρe
    -- pointwise decomposition
    have hpt : ∀ ω, (if X ω < M then wt p [] (c :: b) else wblock ρ M (X ω) (c :: b) (wt p [])) =
        {ω | X ω < M}.indicator (fun _ => wtR p c * W) ω +
        {ω | X ω = M}.indicator (fun _ => wtR 0 c * W) ω +
        {ω | M < X ω}.indicator
          (fun ω => wtR (ρ M) c *
            (if X ω < M + 1 then W else wblock ρ (M + 1) (X ω) b (wt p []))) ω := by
      intro ω
      rcases lt_trichotomy (X ω) M with h | h | h
      · simp [Set.indicator, h, hWc, not_lt.2 h.le, h.ne, not_lt.2 h.le]
      · simp [Set.indicator, h, wblock, wt, hW]
      · have h1 : ¬ X ω < M := by omega
        have h2 : ¬ X ω < M + 1 := by omega
        simp [Set.indicator, h, h1, h2, wblock, h.ne', not_lt.2 h.le]
    simp_rw [hpt]
    have mI : Measurable fun ω => (if X ω < M + 1 then W else wblock ρ (M + 1) (X ω) b (wt p [])) := by
      have : Measurable (fun a : ℕ => (if a < M + 1 then W else wblock ρ (M + 1) a b (wt p []))) :=
        measurable_of_countable _
      exact this.comp hX
    have mLE : MeasurableSet {ω | X ω ≤ M} := hX measurableSet_Iic
    have hP : G + P {ω | X ω ≤ M} = 1 := by
      have : P {ω | X ω ≤ M} = A + E := by
        rw [← measure_union _ mE]
        · congr 1; ext ω; simp only [Set.mem_union, Set.mem_setOf_eq]; omega
        · rw [Set.disjoint_left]; intro ω h1 h2
          simp only [Set.mem_setOf_eq] at h1 h2; omega
      rw [this, ← hsum]; ring
    have hsplit : ∫⁻ ω, (if X ω < M + 1 then W else wblock ρ (M + 1) (X ω) b (wt p [])) ∂P =
        ∫⁻ ω in {ω | M < X ω}, (if X ω < M + 1 then W else wblock ρ (M + 1) (X ω) b (wt p [])) ∂P
        + W * P {ω | X ω ≤ M} := by
      have hc : ({ω | M < X ω})ᶜ = {ω | X ω ≤ M} := by ext ω; simp
      rw [← lintegral_add_compl _ mG, hc]
      congr 1
      rw [setLIntegral_congr_fun mLE (g := fun _ => W)
        (fun ω hω => by
          have : X ω < M + 1 := by simp at hω; omega
          simp [this]), setLIntegral_const]
    have hT : ∫⁻ ω in {ω | M < X ω},
        (if X ω < M + 1 then W else wblock ρ (M + 1) (X ω) b (wt p [])) ∂P = W * G := by
      have h1 : W * G + W * P {ω | X ω ≤ M} = W := by rw [← mul_add, hP, mul_one]
      have hne : W * P {ω | X ω ≤ M} ≠ ⊤ :=
        ENNReal.mul_ne_top hWt (measure_ne_top _ _)
      rw [hsplit] at ihM
      exact (ENNReal.add_left_inj hne).1 (ihM.trans h1.symm)
    rw [lintegral_add_left, lintegral_add_left]
    · rw [lintegral_indicator mA, lintegral_indicator mE, lintegral_indicator mG]
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      rw [lintegral_const_mul' _ _ (by unfold wtR; exact ENNReal.ofReal_ne_top), hT, hWc]
      -- algebra
      have hpq : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
        rw [← ENNReal.ofReal_add hp0.le (by linarith)]; simp
      have hrr : ENNReal.ofReal (ρ M) + ENNReal.ofReal (1 - ρ M) = 1 := by
        rw [← ENNReal.ofReal_add hρ0 (by linarith)]; simp
      cases c
      · simp only [wtR, Bool.false_eq_true, if_false, sub_zero, ENNReal.ofReal_one]
        have key : ENNReal.ofReal (1 - p) * A + E + ENNReal.ofReal (1 - ρ M) * G =
            ENNReal.ofReal (1 - p) := by
          have hne : ENNReal.ofReal p * (E + G) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          apply (ENNReal.add_left_inj hne).1
          have e1 : ENNReal.ofReal (1 - p) * A + E + ENNReal.ofReal (1 - ρ M) * G +
              ENNReal.ofReal p * (E + G) =
              ENNReal.ofReal (1 - p) * A + (E + G) := by
            rw [← hρe]
            calc _ = ENNReal.ofReal (1 - p) * A + E + (ENNReal.ofReal (1 - ρ M) +
                  ENNReal.ofReal (ρ M)) * G := by ring
              _ = _ := by rw [add_comm (ENNReal.ofReal (1 - ρ M)), hrr]; ring
          rw [e1]
          calc ENNReal.ofReal (1 - p) * A + (E + G)
              = ENNReal.ofReal (1 - p) * A + (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) * (E + G) := by
                rw [hpq, one_mul]
            _ = ENNReal.ofReal (1 - p) * (A + E + G) + ENNReal.ofReal p * (E + G) := by ring
            _ = _ := by rw [hsum]; ring
        calc _ = W * (ENNReal.ofReal (1 - p) * A + E + ENNReal.ofReal (1 - ρ M) * G) := by ring
          _ = _ := by rw [key]; ring
      · simp only [wtR, if_true, ENNReal.ofReal_zero, zero_mul, add_zero]
        have key : ENNReal.ofReal p * A + ENNReal.ofReal (ρ M) * G = ENNReal.ofReal p := by
          calc _ = ENNReal.ofReal p * A + ENNReal.ofReal p * (E + G) := by rw [← hρe]
            _ = ENNReal.ofReal p * (A + E + G) := by ring
            _ = _ := by rw [hsum]; ring
        calc _ = W * (ENNReal.ofReal p * A + ENNReal.ofReal (ρ M) * G) := by ring
          _ = _ := by rw [key]; ring
    · exact (measurable_const.indicator mA)
    · exact ((measurable_const.indicator mA).add (measurable_const.indicator mE))

lemma indep_lintegral {Ω β : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (X : Ω → ℕ) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y P)
    (Φ : ℕ → β → ℝ≥0∞) :
    ∫⁻ ω, Φ (X ω) (Y ω) ∂P = ∫⁻ a, (∫⁻ ω, Φ a (Y ω) ∂P) ∂(P.map X) := by
  have hΦ : Measurable (Function.uncurry Φ) := measurable_of_countable _
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hI
  calc ∫⁻ ω, Φ (X ω) (Y ω) ∂P
      = ∫⁻ z, Function.uncurry Φ z ∂(P.map (fun ω => (X ω, Y ω))) :=
        (lintegral_map hΦ (hX.prodMk hY)).symm
    _ = ∫⁻ z, Function.uncurry Φ z ∂((P.map X).prod (P.map Y)) := by rw [h1]
    _ = ∫⁻ a, ∫⁻ b, Φ a b ∂(P.map Y) ∂(P.map X) := lintegral_prod _ hΦ.aemeasurable
    _ = _ := by
      congr 1; ext a
      exact lintegral_map (measurable_of_countable (Φ a)) hY

lemma walk_congr {α : Type*} (ρ : α → ℕ → ℝ) (v v' : α → ℕ) :
    ∀ (L : List α), (∀ z ∈ L, v z = v' z) → ∀ M, walk ρ v M L = walk ρ v' M L := by
  intro L
  induction L with
  | nil => intro _ M; simp [walk]
  | cons y L ih =>
    intro hv M
    have hy : v y = v' y := hv y List.mem_cons_self
    have hL : ∀ z ∈ L, v z = v' z := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    simp only [walk, hy]
    split_ifs
    · exact ih hL M
    · rw [ih hL (v' y)]

theorem expect {α : Type*} [LinearOrder α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S : Finset α) (x : α)
    (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y)) (ρ : α → ℕ → ℝ)
    (hρ : ∀ y ∈ S, y ≠ x → ∀ l, 1 ≤ l → 0 ≤ ρ y l ∧ ρ y l ≤ 1 ∧
      ENNReal.ofReal (ρ y l) * P {ω | l + 1 ≤ h y ω} = ENNReal.ofReal p * P {ω | l ≤ h y ω})
    (hI : ∀ y ∈ S, ∀ T : Finset α, (∀ z ∈ T, z ∈ S ∧ z ≠ y) →
      IndepFun (h y) (fun ω (z : T) => h z ω) P) :
    ∀ L : List α, (∀ y ∈ L, y ∈ S ∧ y ≠ x) → L.Nodup → ∀ M : ℕ, 1 ≤ M → ∀ b : List Bool,
      ∫⁻ ω, wt p ((walk ρ (fun z => h z ω) M L).map Prod.snd) b ∂P = wt p [] b := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _ M _ b
    simp [walk]
  | cons y L ih =>
    intro hLS hnd M hM b
    obtain ⟨hyS, hyx⟩ := hLS y List.mem_cons_self
    have hLS' : ∀ z ∈ L, z ∈ S ∧ z ≠ x := fun z hz => hLS z (List.mem_cons_of_mem _ hz)
    rw [List.nodup_cons] at hnd
    obtain ⟨hyL, hnd'⟩ := hnd
    set T : Finset α := L.toFinset with hT
    have hTy : ∀ z ∈ T, z ∈ S ∧ z ≠ y := by
      intro z hz
      rw [hT, List.mem_toFinset] at hz
      exact ⟨(hLS' z hz).1, fun h => hyL (h ▸ hz)⟩
    have hIy := hI y hyS T hTy
    set Y : Ω → (T → ℕ) := fun ω z => h z ω with hY
    have hYm : Measurable Y := measurable_pi_lambda _ (fun z => hmeas z)
    let ext : (T → ℕ) → α → ℕ := fun w z => if hz : z ∈ T then w ⟨z, hz⟩ else 0
    have hext : ∀ ω, ∀ z ∈ L, ext (Y ω) z = h z ω := by
      intro ω z hz
      have : z ∈ T := by rw [hT, List.mem_toFinset]; exact hz
      simp [ext, this, hY]
    let Φ : ℕ → (T → ℕ) → ℝ≥0∞ := fun a w =>
      if a < M then wt p ((walk ρ (ext w) M L).map Prod.snd) b
      else wblock (ρ y) M a b (fun b' => wt p ((walk ρ (ext w) a L).map Prod.snd) b')
    have hpt : ∀ ω, wt p ((walk ρ (fun z => h z ω) M (y :: L)).map Prod.snd) b = Φ (h y ω) (Y ω) := by
      intro ω
      have hc : ∀ M', walk ρ (ext (Y ω)) M' L = walk ρ (fun z => h z ω) M' L :=
        fun M' => walk_congr ρ _ _ L (hext ω) M'
      simp only [Φ, walk, hc]
      split_ifs with hlt
      · rfl
      · rw [List.map_append, ← List.map_append, wt_blk p (ρ y) (h y ω) _ b M (by omega)]
    simp_rw [hpt]
    rw [indep_lintegral P (h y) Y (hmeas y) hYm hIy Φ]
    have hq : ∀ a, ∫⁻ ω, Φ a (Y ω) ∂P = (if a < M then wt p [] b else wblock (ρ y) M a b (wt p [])) := by
      intro a
      by_cases ha : a < M
      · simp only [Φ, if_pos ha]
        have : ∀ ω, wt p ((walk ρ (ext (Y ω)) M L).map Prod.snd) b =
            wt p ((walk ρ (fun z => h z ω) M L).map Prod.snd) b := by
          intro ω; rw [walk_congr ρ _ _ L (hext ω) M]
        simp_rw [this]
        exact ih hLS' hnd' M hM b
      · simp only [Φ, if_neg ha]
        have : ∀ ω, wblock (ρ y) M a b (fun b' => wt p ((walk ρ (ext (Y ω)) a L).map Prod.snd) b') =
            wblock (ρ y) M a b (fun b' => wt p ((walk ρ (fun z => h z ω) a L).map Prod.snd) b') := by
          intro ω; simp_rw [walk_congr ρ _ _ L (hext ω) a]
        simp_rw [this]
        rw [wblock_lintegral P (ρ y) a (fun b' ω => wt p ((walk ρ (fun z => h z ω) a L).map Prod.snd) b') b M]
        congr 1; funext b'
        exact ih hLS' hnd' a (by omega) b'
    simp_rw [hq]
    rw [lintegral_map (measurable_of_countable _) (hmeas y)]
    exact scalar P p hp0 hp1 (h y) (hmeas y) (ρ y) (hρ y hyS hyx) b M hM

end SkipListConc.Dev.L41C
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SkipListConc.Dev.L41B

open SkipListConc SkipListConc.Dev.L41C

noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bern_single (p : ℝ) (b : Bool) : bern p {b} = wtR p b := by
  cases b <;> simp [bern, wtR, Measure.dirac_apply']

lemma bern_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  constructor
  have : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _), bern_single, bern_single]
  simp only [wtR, if_true, Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp

section
variable {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
  (p : ℝ) (B : ℕ → Ω' → Bool) (hBm : ∀ i, Measurable (B i))
include hBm

lemma law_prefix
    (hpat : ∀ (n : ℕ) (c : ℕ → Bool), P' {ω | ∀ k < n, B k ω = c k} =
      ∏ k ∈ Finset.range n, wtR p (c k)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    P'.map (fun ω (k : Fin n) => B k ω) = Measure.pi (fun _ : Fin n => bern p) := by
  haveI := bern_prob p hp0 hp1
  apply Measure.ext_of_singleton
  intro c
  have hVn : Measurable (fun ω (k : Fin n) => B k ω) := measurable_pi_lambda _ (fun k => hBm k)
  rw [Measure.map_apply hVn (measurableSet_singleton _), Measure.pi_singleton]
  simp_rw [bern_single]
  set c' : ℕ → Bool := fun k => if h : k < n then c ⟨k, h⟩ else false with hc'
  have : (fun ω (k : Fin n) => B k ω) ⁻¹' {c} = {ω | ∀ k < n, B k ω = c' k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h k hk
      simp [hc', hk, ← h]
    · intro h
      funext k
      have := h k k.2
      simpa [hc', k.2] using this
  rw [this, hpat, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro k _
  simp [hc']

lemma law_inf
    (hpat : ∀ (n : ℕ) (c : ℕ → Bool), P' {ω | ∀ k < n, B k ω = c k} =
      ∏ k ∈ Finset.range n, wtR p (c k)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    P'.map (fun ω k => B k ω) = Measure.infinitePi (fun _ : ℕ => bern p) := by
  haveI := bern_prob p hp0 hp1
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
  have hV : Measurable (fun ω k => B k ω) := measurable_pi_lambda _ (fun k => hBm k)
  have hVn : Measurable (fun ω (k : Fin n) => B k ω) := measurable_pi_lambda _ (fun k => hBm k)
  rw [Measure.map_apply hV (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  set t' : Fin n → Set Bool := fun k => if (k : ℕ) ∈ s then t k else Set.univ with ht'
  have h1 : (fun ω k => B k ω) ⁻¹' (Set.pi (↑s) t) =
      (fun ω (k : Fin n) => B k ω) ⁻¹' (Set.univ.pi t') := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_const, ht']
    constructor
    · intro h k
      by_cases hk : (k : ℕ) ∈ s
      · simp [hk, h _ hk]
      · simp [hk]
    · intro h i hi
      have := h ⟨i, Finset.mem_range.1 (hn hi)⟩
      simpa [hi] using this
  rw [h1, ← Measure.map_apply hVn
    (MeasurableSet.univ_pi (fun k => by simp only [ht']; split_ifs; exacts [ht _, MeasurableSet.univ])),
    law_prefix P' p B hBm hpat hp0 hp1 n, Measure.pi_pi]
  set g : ℕ → ℝ≥0∞ := fun i => if i ∈ s then bern p (t i) else 1 with hg
  have h2 : ∏ k : Fin n, bern p (t' k) = ∏ k ∈ Finset.range n, g k := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : (k : ℕ) ∈ s
    · simp [ht', hg, hk]
    · have : t' k = Set.univ := by simp only [ht', if_neg hk]
      rw [this, measure_univ]; simp [hg, hk]
  rw [h2, ← Finset.prod_subset hn (fun i _ hi => by simp [hg, hi])]
  apply Finset.prod_congr rfl
  intro i hi
  simp [hg, hi]

lemma iid_marg
    (hpat : ∀ (n : ℕ) (c : ℕ → Bool), P' {ω | ∀ k < n, B k ω = c k} =
      ∏ k ∈ Finset.range n, wtR p (c k)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun B P' ∧ ∀ i, P' {ω | B i ω = true} = ENNReal.ofReal p := by
  haveI := bern_prob p hp0 hp1
  have hlaw := law_inf P' p B hBm hpat hp0 hp1
  have hV : Measurable (fun ω k => B k ω) := measurable_pi_lambda _ (fun k => hBm k)
  have hmap : ∀ i, P'.map (B i) = bern p := by
    intro i
    have h1 := Measure.infinitePi_map_eval (fun _ : ℕ => bern p) i
    rw [← hlaw, Measure.map_map (measurable_pi_apply i) hV] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hBm, hlaw]
    simp_rw [hmap]
  · intro i
    have := congrArg (fun m => m {true}) (hmap i)
    rw [Measure.map_apply (hBm i) (measurableSet_singleton _), bern_single] at this
    simpa [wtR, Set.preimage, Set.mem_singleton_iff] using this

end

open SkipListConc.Dev.L41A in
lemma fb_eq_iff {Ω : Type*} (B : ℕ → Ω → Bool) (ω : Ω) (r k : ℕ) (hr : 1 ≤ r) :
    failuresBefore B r ω = (k : ℕ∞) ↔
      (sc (fun i => B i ω) (k + r) = r ∧ B (k + r - 1) ω = true) := by
  set C : ℕ → Bool := fun i => B i ω with hC
  have hscle : ∀ n, sc C n ≤ n := by
    intro n; unfold sc
    exact (Finset.card_filter_le _ _).trans (by simp)
  unfold failuresBefore
  by_cases hex : ∃ n, r ≤ ((Finset.range n).filter fun i => B i ω = true).card
  · rw [dif_pos hex]
    have hs1 : r ≤ sc C (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, sc C m < r := fun m hm => not_le.1 (Nat.find_min hex hm)
    have hfm : ∀ m, r ≤ sc C m → Nat.find hex ≤ m := fun m hm => Nat.find_min' hex hm
    generalize Nat.find hex = s at hs1 hmin hfm ⊢
    have hs0 : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      rw [this] at hs1
      have : sc C 0 = 0 := by simp [sc]
      omega
    have hsucc := sc_succ C (s - 1)
    rw [Nat.sub_add_cancel hs0] at hsucc
    have hmin1 := hmin (s - 1) (by omega)
    rw [Nat.cast_inj]
    constructor
    · intro h
      have := hscle s
      have hsk : s = k + r := by omega
      have hB : C (s - 1) = true := by
        by_contra hb
        rw [if_neg hb] at hsucc; omega
      rw [if_pos hB] at hsucc
      rw [← hsk]
      exact ⟨by omega, hB⟩
    · rintro ⟨h1, h2⟩
      have hle : s ≤ k + r := hfm _ (le_of_eq h1.symm)
      have hge : k + r ≤ s := by
        by_contra hlt
        have h3 := sc_succ C (k + r - 1)
        rw [Nat.sub_add_cancel (by omega), if_pos h2, h1] at h3
        have h4 := sc_mono C (show s ≤ k + r - 1 by omega)
        omega
      omega
  · rw [dif_neg hex]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨h1, _⟩
      exact absurd ⟨k + r, le_of_eq h1.symm⟩ hex

open SkipListConc.Dev.L41A in
lemma fb_mono {Ω : Type*} (B : ℕ → Ω → Bool) (ω : Ω) (r : ℕ) :
    failuresBefore B r ω ≤ failuresBefore B (r + 1) ω := by
  unfold failuresBefore
  by_cases hex : ∃ n, r + 1 ≤ ((Finset.range n).filter fun i => B i ω = true).card
  · have hex' : ∃ n, r ≤ ((Finset.range n).filter fun i => B i ω = true).card := by
      obtain ⟨n, hn⟩ := hex; exact ⟨n, by omega⟩
    rw [dif_pos hex, dif_pos hex']
    set C : ℕ → Bool := fun i => B i ω with hC
    have hs1 : r + 1 ≤ sc C (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, sc C m < r + 1 := fun m hm => not_le.1 (Nat.find_min hex hm)
    generalize Nat.find hex = s' at hs1 hmin ⊢
    have hs0 : 1 ≤ s' := by
      by_contra h0
      have : s' = 0 := by omega
      rw [this] at hs1
      have : sc C 0 = 0 := by simp [sc]
      omega
    have hsucc := sc_succ C (s' - 1)
    rw [Nat.sub_add_cancel hs0] at hsucc
    have hmin1 := hmin (s' - 1) (by omega)
    have : Nat.find hex' ≤ s' - 1 := Nat.find_min' hex' (by
      show r ≤ sc C (s' - 1)
      split_ifs at hsucc <;> omega)
    exact_mod_cast (by omega : Nat.find hex' - r ≤ s' - (r + 1))
  · rw [dif_neg hex]; exact le_top

lemma count_sets (m j : ℕ) :
    (((Finset.range (m + 1)).powersetCard (j + 1)).filter (fun t => m ∈ t)).card = m.choose j := by
  classical
  have hm : m ∉ Finset.range m := by simp
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert hm, Finset.filter_union]
  have h1 : ((Finset.range m).powersetCard (j + 1)).filter (fun t => m ∈ t) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro t ht hmt
    have := Finset.mem_powersetCard.1 ht
    exact hm (this.1 hmt)
  have h2 : (((Finset.range m).powersetCard j).image (insert m)).filter (fun t => m ∈ t) =
      ((Finset.range m).powersetCard j).image (insert m) := by
    apply Finset.filter_true_of_mem
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ht
    simp
  rw [h1, h2, Finset.empty_union, Finset.card_image_of_injOn, Finset.card_powersetCard,
    Finset.card_range]
  intro u hu v hv huv
  have hu' := Finset.mem_powersetCard.1 hu
  have hv' := Finset.mem_powersetCard.1 hv
  have hmu : m ∉ u := fun h => hm (hu'.1 h)
  have hmv : m ∉ v := fun h => hm (hv'.1 h)
  have := congrArg (fun t => Finset.erase t m) huv
  simpa [Finset.erase_insert hmu, Finset.erase_insert hmv] using this

lemma pat_prob (p : ℝ) (n : ℕ) (t : Finset ℕ) (ht : t ⊆ Finset.range n) :
    ∏ k ∈ Finset.range n, wtR p (decide (k ∈ t)) =
      ENNReal.ofReal p ^ t.card * ENNReal.ofReal (1 - p) ^ (n - t.card) := by
  classical
  have : ∀ k, wtR p (decide (k ∈ t)) = if k ∈ t then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
    intro k; by_cases h : k ∈ t <;> simp [wtR, h]
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨ht h, h⟩⟩
  · have : (Finset.range n).filter (fun k => k ∉ t) = Finset.range n \ t := by
      ext k; simp
    rw [this, Finset.card_sdiff_of_subset ht, Finset.card_range]

lemma nb_law {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (p : ℝ) (B : ℕ → Ω' → Bool) (hBm : ∀ i, Measurable (B i))
    (hpat : ∀ (n : ℕ) (c : ℕ → Bool), P' {ω | ∀ k < n, B k ω = c k} =
      ∏ k ∈ Finset.range n, wtR p (c k)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    P' {ω | failuresBefore B r ω = (k : ℕ∞)} =
      ENNReal.ofReal ((Nat.choose (k + r - 1) k : ℝ) * p ^ r * (1 - p) ^ k) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  set n := k + (j + 1) with hn
  have hnm : n = (k + j) + 1 := by omega
  set F : Finset (Finset ℕ) := ((Finset.range n).powersetCard (j + 1)).filter (fun t => (n - 1) ∈ t)
    with hF
  let A : Finset ℕ → Set Ω' := fun t => {ω | ∀ i < n, B i ω = decide (i ∈ t)}
  have hAm : ∀ t, MeasurableSet (A t) := by
    intro t
    have : A t = ⋂ i ∈ Finset.range n, B i ⁻¹' {decide (i ∈ t)} := by
      ext ω; simp [A]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => hBm i (measurableSet_singleton _))
  have hE : {ω | failuresBefore B (j + 1) ω = (k : ℕ∞)} = ⋃ t ∈ F, A t := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [fb_eq_iff B ω (j + 1) k (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(Finset.range n).filter (fun i => B i ω = true), ?_, ?_⟩
      · rw [hF, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.filter_subset _ _, h1⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa [hn] using h2⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, hi, true_and]
        cases hb : B i ω <;> simp
    · rintro ⟨t, ht, hA⟩
      rw [hF, Finset.mem_filter, Finset.mem_powersetCard] at ht
      obtain ⟨⟨hts, htc⟩, hnt⟩ := ht
      have hfil : (Finset.range n).filter (fun i => B i ω = true) = t := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, hb⟩
          have := hA i hi
          rw [hb] at this
          simpa using this.symm
        · intro hi
          have hi' : i < n := Finset.mem_range.1 (hts hi)
          exact ⟨hi', by simpa [hi] using hA i hi'⟩
      refine ⟨?_, ?_⟩
      · show ((Finset.range n).filter fun i => B i ω = true).card = j + 1
        rw [hfil, htc]
      · have := hA (n - 1) (by omega)
        rw [this]; simpa [hn] using hnt
  rw [hE, measure_biUnion_finset]
  · have hval : ∀ t ∈ F, P' (A t) = ENNReal.ofReal p ^ (j + 1) * ENNReal.ofReal (1 - p) ^ k := by
      intro t ht
      rw [hF, Finset.mem_filter, Finset.mem_powersetCard] at ht
      show P' {ω | ∀ i < n, B i ω = decide (i ∈ t)} = _
      rw [hpat n (fun i => decide (i ∈ t)), pat_prob p n t ht.1.1, ht.1.2]
      congr 2; omega
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : F.card = Nat.choose (k + j) j := by
      rw [hF, hnm]
      exact count_sets (k + j) j
    rw [hcard]
    have hch : Nat.choose (k + (j + 1) - 1) k = Nat.choose (k + j) j := by
      rw [show k + (j + 1) - 1 = k + j by omega, Nat.choose_symm_add, add_comm]
    rw [hch, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_natCast]
    ring
  · intro t ht u hu htu
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply htu
    ext i
    have hts : t ⊆ Finset.range n := by
      have := ht; simp only [hF, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at this
      exact this.1.1
    have hus : u ⊆ Finset.range n := by
      have := hu; simp only [hF, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at this
      exact this.1.1
    by_cases hi : i < n
    · have a1 := h1 i hi
      have a2 := h2 i hi
      rw [a1] at a2
      simpa using a2
    · constructor
      · intro h; exact absurd (Finset.mem_range.1 (hts h)) hi
      · intro h; exact absurd (Finset.mem_range.1 (hus h)) hi
  · intro t _; exact hAm t

end SkipListConc.Dev.L41B
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace SkipListConc.Dev.L41

open SkipListConc SkipListConc.Dev.L41A SkipListConc.Dev.L41B SkipListConc.Dev.L41C

lemma wt_eq_prod (p : ℝ) : ∀ (n : ℕ) (ts : List ℝ) (c : ℕ → Bool),
    wt p ts ((List.range n).map c) = ∏ k ∈ Finset.range n, wtR (ts.getD k p) (c k) := by
  intro n
  induction n with
  | zero => intro ts c; simp [wt]
  | succ n ih =>
    intro ts c
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, wt, ih, Finset.prod_range_succ']
    simp only [List.headD_eq_head?_getD, Function.comp]
    rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro k _
      cases ts <;> simp
    · cases ts <;> simp

lemma slice (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k ∧ τ k ≤ 1) (c : ℕ → Bool) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
      {z : ℕ → I | ∀ k < n, decide ((z k : ℝ) < τ k) = c k} =
      ∏ k ∈ Finset.range n, wtR (τ k) (c k) := by
  set t : ℕ → Set I := fun k => {s : I | decide ((s : ℝ) < τ k) = c k} with ht
  have hset : {z : ℕ → I | ∀ k < n, decide ((z k : ℝ) < τ k) = c k} =
      Set.pi (↑(Finset.range n)) t := by
    ext z; simp [ht]
  have hvol : ∀ k, (volume : Measure I) (t k) = wtR (τ k) (c k) := by
    intro k
    obtain ⟨h0, h1⟩ := hτ k
    set q : I := ⟨τ k, h0, h1⟩ with hq
    cases hc : c k
    · have : t k = Set.Ici q := by
        ext s; simp [ht, hc, hq, not_lt, Set.mem_Ici, ← Subtype.coe_le_coe]
      rw [this, unitInterval.volume_Ici]; simp [wtR, hq]
    · have : t k = Set.Iio q := by
        ext s; simp [ht, hc, hq, Set.mem_Iio, ← Subtype.coe_lt_coe]
      rw [this, unitInterval.volume_Iio]; simp [wtR, hq]
  have hmeas : ∀ k, MeasurableSet (t k) := by
    intro k
    have hm : MeasurableSet {s : I | (s : ℝ) < τ k} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    cases hc : c k
    · have : t k = {s : I | (s : ℝ) < τ k}ᶜ := by ext s; simp [ht, hc]
      rw [this]; exact hm.compl
    · have : t k = {s : I | (s : ℝ) < τ k} := by ext s; simp [ht, hc]
      rw [this]; exact hm
  rw [hset, Measure.infinitePi_pi _ (fun k _ => hmeas k)]
  exact Finset.prod_congr rfl (fun k _ => hvol k)

noncomputable def rho {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (h : α → Ω → ℕ)
    (y : α) (l : ℕ) : ℝ :=
  if P {ω | l + 1 ≤ h y ω} = 0 then 0
  else p * (P {ω | l ≤ h y ω}).toReal / (P {ω | l + 1 ≤ h y ω}).toReal

lemma rho_core (p : ℝ) (hp0 : 0 < p) (A B : ℝ≥0∞) (hAt : A ≠ ⊤) (hBt : B ≠ ⊤)
    (hhaz : ENNReal.ofReal p * A ≤ B) :
    0 ≤ (if B = 0 then 0 else p * A.toReal / B.toReal) ∧
    (if B = 0 then 0 else p * A.toReal / B.toReal) ≤ 1 ∧
    ENNReal.ofReal (if B = 0 then 0 else p * A.toReal / B.toReal) * B = ENNReal.ofReal p * A := by
  by_cases hB0 : B = 0
  · have hA0 : A = 0 := by
      rw [hB0, nonpos_iff_eq_zero, mul_eq_zero] at hhaz
      rcases hhaz with h | h
      · exact absurd h (by simpa using hp0)
      · exact h
    simp [hB0, hA0]
  · have hbpos : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
    have hle : p * A.toReal ≤ B.toReal := by
      have := ENNReal.toReal_mono hBt hhaz
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le] at this
    rw [if_neg hB0]
    refine ⟨by positivity, (div_le_one hbpos).2 hle, ?_⟩
    have e1 : p * A.toReal / B.toReal * B.toReal = p * A.toReal := div_mul_cancel₀ _ hbpos.ne'
    calc ENNReal.ofReal (p * A.toReal / B.toReal) * B
        = ENNReal.ofReal (p * A.toReal / B.toReal) * ENNReal.ofReal B.toReal := by
          rw [ENNReal.ofReal_toReal hBt]
      _ = ENNReal.ofReal (p * A.toReal / B.toReal * B.toReal) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (p * A.toReal) := by rw [e1]
      _ = ENNReal.ofReal p * A := by
          rw [ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_toReal hAt]

lemma rho_props {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ) (hp0 : 0 < p) (h : α → Ω → ℕ) (y : α) (l : ℕ)
    (hhaz : ENNReal.ofReal p * P {ω | l ≤ h y ω} ≤ P {ω | l + 1 ≤ h y ω}) :
    0 ≤ rho P p h y l ∧ rho P p h y l ≤ 1 ∧
      ENNReal.ofReal (rho P p h y l) * P {ω | l + 1 ≤ h y ω} =
        ENNReal.ofReal p * P {ω | l ≤ h y ω} :=
  rho_core p hp0 _ _ (measure_ne_top _ _) (measure_ne_top _ _) hhaz

lemma blk_range (ρ : ℕ → ℝ) (hρ : ∀ l, 1 ≤ l → 0 ≤ ρ l ∧ ρ l ≤ 1) (a : ℕ) :
    ∀ M, 1 ≤ M → ∀ e ∈ blk ρ M a, 0 ≤ e.2 ∧ e.2 ≤ 1 := by
  intro M
  induction hk : a - M generalizing M with
  | zero =>
    intro hM
    have : ¬ M < a := by omega
    rw [blk_ge _ _ _ this]; intro e he; simp at he; subst he; simp
  | succ k ih =>
    intro hM
    have : M < a := by omega
    rw [blk_lt _ _ _ this]
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hρ M hM
    · exact ih (M + 1) (by omega) (by omega) e he

lemma walk_range {α : Type*} (ρ : α → ℕ → ℝ) (v : α → ℕ) (L : List α)
    (hρ : ∀ y ∈ L, ∀ l, 1 ≤ l → 0 ≤ ρ y l ∧ ρ y l ≤ 1) :
    ∀ M, 1 ≤ M → ∀ e ∈ walk ρ v M L, 0 ≤ e.2 ∧ e.2 ≤ 1 := by
  induction L with
  | nil => intro M _ e he; simp [walk] at he
  | cons y L ih =>
    intro M hM e he
    have hL : ∀ z ∈ L, ∀ l, 1 ≤ l → 0 ≤ ρ z l ∧ ρ z l ≤ 1 :=
      fun z hz => hρ z (List.mem_cons_of_mem _ hz)
    unfold walk at he
    split_ifs at he with hlt
    · exact ih hL M hM e he
    · rcases List.mem_append.1 he with he | he
      · exact blk_range _ (hρ y List.mem_cons_self) _ M hM e he
      · exact ih hL (v y) (by omega) e he

theorem expect_rand {α : Type*} [LinearOrder α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S : Finset α) (x : α)
    (hx : x ∈ S) (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y)) (hpos : ∀ ω, 1 ≤ h x ω)
    (ρ : α → ℕ → ℝ)
    (hρ : ∀ y ∈ S, y ≠ x → ∀ l, 1 ≤ l → 0 ≤ ρ y l ∧ ρ y l ≤ 1 ∧
      ENNReal.ofReal (ρ y l) * P {ω | l + 1 ≤ h y ω} = ENNReal.ofReal p * P {ω | l ≤ h y ω})
    (hI : ∀ y ∈ S, ∀ T : Finset α, (∀ z ∈ T, z ∈ S ∧ z ≠ y) →
      IndepFun (h y) (fun ω (z : T) => h z ω) P)
    (L : List α) (hLS : ∀ y ∈ L, y ∈ S ∧ y ≠ x) (hnd : L.Nodup) (b : List Bool) :
    ∫⁻ ω, wt p ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd) b ∂P = wt p [] b := by
  classical
  set T : Finset α := L.toFinset with hT
  have hTx : ∀ z ∈ T, z ∈ S ∧ z ≠ x := by
    intro z hz
    rw [hT, List.mem_toFinset] at hz
    exact hLS z hz
  have hIx := hI x hx T hTx
  set Y : Ω → (T → ℕ) := fun ω z => h z ω with hY
  have hYm : Measurable Y := measurable_pi_lambda _ (fun z => hmeas z)
  let ext : (T → ℕ) → α → ℕ := fun w z => if hz : z ∈ T then w ⟨z, hz⟩ else 0
  have hext : ∀ ω, ∀ z ∈ L, ext (Y ω) z = h z ω := by
    intro ω z hz
    have : z ∈ T := by rw [hT, List.mem_toFinset]; exact hz
    simp [ext, this, hY]
  let Φ : ℕ → (T → ℕ) → ℝ≥0∞ := fun a w => wt p ((walk ρ (ext w) a L).map Prod.snd) b
  have hpt : ∀ ω, wt p ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd) b = Φ (h x ω) (Y ω) := by
    intro ω
    simp only [Φ]
    rw [walk_congr ρ _ _ L (hext ω)]
  simp_rw [hpt]
  rw [indep_lintegral P (h x) Y (hmeas x) hYm hIx Φ,
    lintegral_map (measurable_of_countable _) (hmeas x)]
  have : ∀ ω, ∫⁻ ω', Φ (h x ω) (Y ω') ∂P = wt p [] b := by
    intro ω
    have e : ∀ ω', Φ (h x ω) (Y ω') =
        wt p ((walk ρ (fun z => h z ω') (h x ω) L).map Prod.snd) b := by
      intro ω'; simp only [Φ]; rw [walk_congr ρ _ _ L (hext ω') (h x ω)]
    simp_rw [e]
    exact expect P p hp0 hp1 S x h hmeas ρ hρ hI L hLS hnd (h x ω) (hpos ω) b
  simp_rw [this]
  simp

lemma hI_of_iIndep {α : Type*} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Finset α) (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y))
    (hind : iIndepFun (fun y : S => h y) P) :
    ∀ y ∈ S, ∀ T : Finset α, (∀ z ∈ T, z ∈ S ∧ z ≠ y) →
      IndepFun (h y) (fun ω (z : T) => h z ω) P := by
  classical
  intro y hy T hT
  have hdis : Disjoint ({⟨y, hy⟩} : Finset S) (T.subtype (· ∈ S)) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rw [Finset.mem_subtype] at hmem
    exact (hT y hmem).2 rfl
  have h1 := hind.indepFun_finset _ _ hdis (fun i => hmeas i)
  let φ : (({⟨y, hy⟩} : Finset S) → ℕ) → ℕ := fun w => w ⟨⟨y, hy⟩, Finset.mem_singleton_self _⟩
  let ψ : ((T.subtype (· ∈ S) : Finset S) → ℕ) → (T → ℕ) := fun w z =>
    w ⟨⟨z.1, (hT z.1 z.2).1⟩, by simp [Finset.mem_subtype]⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_lambda _ (fun z => measurable_pi_apply _)
  exact h1.comp hφ hψ

lemma pointwise {α : Type*} [LinearOrder α] {Ω' : Type*} (S : Finset α) (x : α) (hx : x ∈ S)
    (v : α → ℕ) (L : List α) (hLp : L.Pairwise (fun a b => b < a))
    (hLS : L.toFinset = S.filter (· < x)) (ρ : α → ℕ → ℝ) (p : ℝ) (zz : ℕ → ℝ)
    (hz0 : ∀ k, 0 ≤ zz k) (B : ℕ → Ω' → Bool) (ω'' : Ω')
    (hB : ∀ k, B k ω'' = decide (zz k < ((walk ρ v (v x) L).map Prod.snd).getD k p)) :
    ((horSteps S v x : ℕ) : ℕ∞) ≤ 1 + failuresBefore B (S.sup v - v x + 1) ω'' ∧
    ((levelSteps S v x (v x) : ℕ) : ℕ∞) ≤ 1 + failuresBefore B 1 ω'' := by
  classical
  set F := walk ρ v (v x) L with hF
  set u := F.map Prod.fst with hu
  have hflag : ∀ k, k < u.length → B k ω'' = true → u.getD k false = true := by
    intro k hk hBk
    have hkF : k < F.length := by simpa [hu] using hk
    have e1 : u.getD k false = (F[k]'hkF).1 := by
      simp [hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF]
    have e2 : (F.map Prod.snd).getD k p = (F[k]'hkF).2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF]
    rw [e1]
    by_contra hne
    have hf : (F[k]'hkF).1 = false := by simpa using hne
    have h0 := walk_snd_false ρ v L (v x) _ (List.getElem_mem hkF) hf
    rw [hB k, e2, h0] at hBk
    have := hz0 k
    simp at hBk
    linarith
  obtain ⟨hc1, hc2, hc3⟩ := walk_count ρ v L (v x)
  have hlen : u.length = F.length := by simp [hu]
  refine ⟨?_, ?_⟩
  · have hcount := hc2
    have hfm : fm v (v x) L ≤ S.sup v := by
      apply fm_le v _ L _ (Finset.le_sup (f := v) hx)
      intro y hy
      have : y ∈ S.filter (· < x) := by rw [← hLS]; simpa using hy
      exact Finset.le_sup (f := v) (Finset.mem_filter.1 this).1
    have := pw u B ω'' hflag u.length le_rfl (S.sup v - v x + 1) (by
      rw [List.take_length]
      have hc2' : u.count true = fm v (v x) L - v x := hc2
      omega)
    rw [List.take_length] at this
    rw [hor_eq S v x hx L hLp hLS]
    have h2 : ((u.count false : ℕ) : ℕ∞) ≤ failuresBefore B (S.sup v - v x + 1) ω'' := this
    rw [hu, hc1] at h2
    push_cast
    exact add_le_add (le_refl _) h2
  · obtain ⟨rest, hrest⟩ := walk_prefix ρ v L (v x)
    have hpre : u = List.replicate (ph v (v x) L) false ++ rest := hrest
    have := pw u B ω'' hflag (ph v (v x) L) (by rw [hpre]; simp) 1 (by
      rw [hpre, List.take_left' (by simp)]; simp [List.count_replicate])
    rw [hpre, List.take_left' (by simp)] at this
    rw [level_eq S v x hx L hLp hLS]
    push_cast
    refine add_le_add (le_refl _) (le_trans (le_of_eq ?_) this)
    simp

lemma tau_measurable {α : Type*} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y)) (x : α) (ρ : α → ℕ → ℝ) (L : List α)
    (p : ℝ) (k : ℕ) :
    Measurable (fun ω => ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).getD k p) := by
  set T : Finset α := L.toFinset with hT
  set Y : Ω → (T → ℕ) := fun ω z => h z ω with hY
  have hYm : Measurable Y := measurable_pi_lambda _ (fun z => hmeas z)
  let ext : (T → ℕ) → α → ℕ := fun w z => if hz : z ∈ T then w ⟨z, hz⟩ else 0
  have hext : ∀ ω, ∀ z ∈ L, ext (Y ω) z = h z ω := by
    intro ω z hz
    have : z ∈ T := by rw [hT, List.mem_toFinset]; exact hz
    simp [ext, this, hY]
  let G : ℕ × (T → ℕ) → ℝ := fun q => ((walk ρ (ext q.2) q.1 L).map Prod.snd).getD k p
  have hG : Measurable G := measurable_of_countable _
  have hq : Measurable (fun ω => ((h x ω, Y ω) : ℕ × (T → ℕ))) := (hmeas x).prodMk hYm
  have : (fun ω => ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).getD k p) =
      fun ω => G (h x ω, Y ω) := by
    funext ω
    simp only [G]
    rw [walk_congr ρ _ _ L (hext ω)]
  rw [this]
  exact hG.comp hq

end SkipListConc.Dev.L41

namespace SkipListConc

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open Dev.L41A Dev.L41B Dev.L41C Dev.L41

theorem chk_lemma_4_1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {α : Type} [LinearOrder α]
    (S : Finset α) (x : α) (hx : x ∈ S) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : α → Ω → ℕ) (hmeas : ∀ y, Measurable (h y))
    (hpos : ∀ y ∈ S, ∀ ω, 1 ≤ h y ω) (hind : iIndepFun (fun y : S => h y) P)
    (hhaz : ∀ y ∈ S, y ≠ x → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ENNReal.ofReal p * P {ω | ℓ ≤ h y ω} ≤ P {ω | ℓ + 1 ≤ h y ω}) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (B : ℕ → Ω' → Bool),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
      (∀ i, Measurable (B i)) ∧ iIndepFun B P' ∧
      (∀ i, P' {ω' | B i ω' = true} = ENNReal.ofReal p) ∧
      (∀ ω' : Ω', ((horSteps S (fun y => h y (π ω')) x : ℕ) : ℕ∞) ≤
        1 + failuresBefore B (S.sup (fun y => h y (π ω')) - h x (π ω') + 1) ω') ∧
      (∀ ω' : Ω', ((levelSteps S (fun y => h y (π ω')) x (h x (π ω')) : ℕ) : ℕ∞) ≤
        1 + failuresBefore B 1 ω') ∧
      (∀ r : ℕ, 1 ≤ r → ∀ k : ℕ,
        P' {ω' | failuresBefore B r ω' = k} =
          ENNReal.ofReal ((Nat.choose (k + r - 1) k : ℝ) * p ^ r * (1 - p) ^ k)) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ ω' : Ω', failuresBefore B r ω' ≤ failuresBefore B (r + 1) ω') := by
  classical
  set ρ : α → ℕ → ℝ := rho P p h with hρdef
  have hρ : ∀ y ∈ S, y ≠ x → ∀ l, 1 ≤ l → 0 ≤ ρ y l ∧ ρ y l ≤ 1 ∧
      ENNReal.ofReal (ρ y l) * P {ω | l + 1 ≤ h y ω} = ENNReal.ofReal p * P {ω | l ≤ h y ω} :=
    fun y hy hyx l hl => rho_props P p hp0 h y l (hhaz y hy hyx l hl)
  have hI := hI_of_iIndep P S h hmeas hind
  set Tf : Finset α := S.filter (· < x) with hTf
  set L : List α := Tf.sort (· ≥ ·) with hL
  have hLp : L.Pairwise (fun a b => b < a) := (Finset.sortedGT_sort Tf).pairwise
  have hLfin : L.toFinset = Tf := Finset.sort_toFinset (s := Tf) (r := (· ≥ ·))
  have hLnd : L.Nodup := Finset.sort_nodup (s := Tf) (r := (· ≥ ·))
  have hLS : ∀ y ∈ L, y ∈ S ∧ y ≠ x := by
    intro y hy
    have : y ∈ Tf := by rw [← hLfin]; simpa using hy
    simp only [hTf, Finset.mem_filter] at this
    exact ⟨this.1, this.2.ne⟩
  have hτ : ∀ ω k, 0 ≤ ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).getD k p ∧
      ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).getD k p ≤ 1 := by
    intro ω k
    by_cases hk : k < ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).length
    · rw [List.getD_eq_getElem _ _ hk]
      obtain ⟨e, he, hee⟩ := List.mem_map.1 (List.getElem_mem hk)
      rw [← hee]
      exact walk_range ρ _ L (fun y hy l hl => by
        obtain ⟨a, b, _⟩ := hρ y (hLS y hy).1 (hLS y hy).2 l hl
        exact ⟨a, b⟩) (h x ω) (hpos x hx ω) e he
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨hp0.le, hp1.le⟩
  have hτm := fun k => tau_measurable h hmeas x ρ L p k
  set ν : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) with hν
  set B : ℕ → Ω × (ℕ → I) → Bool := fun k q =>
    decide ((q.2 k : ℝ) < ((walk ρ (fun z => h z q.1) (h x q.1) L).map Prod.snd).getD k p) with hB
  have hBm : ∀ k, Measurable (B k) := by
    intro k
    apply measurable_to_bool
    have : B k ⁻¹' {true} = {q : Ω × (ℕ → I) | (q.2 k : ℝ) <
        ((walk ρ (fun z => h z q.1) (h x q.1) L).map Prod.snd).getD k p} := by
      ext q; simp [hB]
    rw [this]
    exact measurableSet_lt ((measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)))
      ((hτm k).comp measurable_fst)
  have hpat : ∀ (n : ℕ) (c : ℕ → Bool), (P.prod ν) {q | ∀ k < n, B k q = c k} =
      ∏ k ∈ Finset.range n, wtR p (c k) := by
    intro n c
    have hmeasSet : MeasurableSet {q : Ω × (ℕ → I) | ∀ k < n, B k q = c k} := by
      have : {q : Ω × (ℕ → I) | ∀ k < n, B k q = c k} = ⋂ k ∈ Finset.range n, B k ⁻¹' {c k} := by
        ext q; simp
      rw [this]
      exact Finset.measurableSet_biInter _ (fun k _ => hBm k (measurableSet_singleton _))
    rw [Measure.prod_apply hmeasSet]
    have hsl : ∀ ω, ν (Prod.mk ω ⁻¹' {q : Ω × (ℕ → I) | ∀ k < n, B k q = c k}) =
        wt p ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd) ((List.range n).map c) := by
      intro ω
      rw [wt_eq_prod]
      exact slice (fun k => ((walk ρ (fun z => h z ω) (h x ω) L).map Prod.snd).getD k p)
        (hτ ω) c n
    simp_rw [hsl]
    rw [expect_rand P p hp0 hp1 S x hx h hmeas (hpos x hx) ρ hρ hI L hLS hLnd, wt_eq_prod]
    simp
  obtain ⟨hind', hmarg⟩ := iid_marg (P.prod ν) p B hBm hpat hp0.le hp1.le
  refine ⟨Ω × (ℕ → I), inferInstance, P.prod ν, Prod.fst, B, inferInstance, measurePreserving_fst,
    hBm, hind', hmarg, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ω, z⟩
    exact (pointwise S x hx (fun y => h y ω) L hLp hLfin ρ p (fun k => (z k : ℝ))
      (fun k => (z k).2.1) B (ω, z) (fun k => rfl)).1
  · rintro ⟨ω, z⟩
    exact (pointwise S x hx (fun y => h y ω) L hLp hLfin ρ p (fun k => (z k : ℝ))
      (fun k => (z k).2.1) B (ω, z) (fun k => rfl)).2
  · intro r hr k
    exact nb_law (P.prod ν) p B hBm hpat hp0.le hp1.le r hr k
  · intro r _ ω'
    exact fb_mono B ω' r

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_1 := @SkipListConc.chk_lemma_4_1
