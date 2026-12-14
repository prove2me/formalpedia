-- Prove2me | solution 1 for AHU.UnionFind.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:06:35.809748+00:00
-- url     : https://prove2.me/submissions/23b585ba-0a57-480b-9a31-4742aa987767

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_74.hex_f4.Def_AHU_UnionFind_TowerFG
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank
import Theorems.hex_e9.hex_66.Thm_AHU_UnionFind_lemma_4_2
import Theorems.hex_be.hex_bf.Thm_AHU_UnionFind_corollary_lemma_4_2
import Theorems.hex_9f.hex_80.Thm_AHU_UnionFind_lemma_4_3

open AHU.UnionFind

namespace Theorem44Helper

/-! ### Part 1: Existence of a rank forest for any valid run of Algorithm 4.3 -/

lemma isRootPath_nonroot {n : ℕ} {f : Fin n → Option (Fin n)} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) (hl : l.getLast? = some r) :
    ∀ w ∈ l, w ≠ r → f w ≠ none := by
  induction hp with
  | @root v _ =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    intro w hw hne
    simp only [List.mem_singleton] at hw
    exact (hne hw).elim
  | @step v u l' hvu hp' ih =>
    have hne_nil : l' ≠ [] := by cases hp' <;> simp
    have hl' : l'.getLast? = some r := by
      cases l' with
      | nil => exact (hne_nil rfl).elim
      | cons a t => simpa using hl
    intro w hw hne
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp [hvu]
    · exact ih hl' w hw' hne

lemma compress_father_none_iff {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r) (v : Fin n) :
    (s.compress l r).father v = none ↔ s.father v = none := by
  have hnonroot := isRootPath_nonroot hp hl
  simp only [State.compress]
  by_cases h : v ∈ l ∧ v ≠ r
  · rw [if_pos h]
    exact ⟨fun hc => by simp at hc, fun hv => (hnonroot v h.1 h.2 hv).elim⟩
  · rw [if_neg h]

structure SimInv {n : ℕ} (s s' : State n) : Prop where
  root_iff : ∀ r : Fin n, s.father r = none ↔ s'.father r = none
  name_eq : ∀ r : Fin n, s.father r = none → s.name r = s'.name r
  count_eq : ∀ r : Fin n, s.father r = none → s.count r = s'.count r

lemma simInv_init (n : ℕ) : SimInv (init n) (init n) where
  root_iff := fun _ => Iff.rfl
  name_eq := fun _ _ => rfl
  count_eq := fun _ _ => rfl

lemma simInv_find {n : ℕ} {s s' : State n} {i r : Fin n} {l : List (Fin n)}
    (hinv : SimInv s s') (hp : IsRootPath s.father i l) (hl : l.getLast? = some r) :
    SimInv (s.compress l r) s' := by
  have hroot := compress_father_none_iff hp hl
  refine ⟨fun r' => (hroot r').trans (hinv.root_iff r'),
          fun r' hr' => hinv.name_eq r' ((hroot r').mp hr'),
          fun r' hr' => hinv.count_eq r' ((hroot r').mp hr')⟩

lemma exists_unions_run {n : ℕ} {tie : ℕ → Bool} {m : ℕ} {s s_end s' : State n}
    {σ : List (Instr n)} {cost : ℕ}
    (hinv : SimInv s s') (hrun : Run tie m s σ cost s_end) :
    ∃ (c' : ℕ) (s'_end : State n), Run tie m s' (unionsOnly σ) c' s'_end := by
  induction hrun generalizing s' with
  | nil _ _ =>
    exact ⟨0, s', RunWith.nil _ _⟩
  | @cons m m₁ s s₁ s_end ins rest c₁ c₂ hstep hrest ih =>
    cases hstep with
    | @find i r l hp hl =>
      have hu : unionsOnly (.find i :: rest) = unionsOnly rest := rfl
      rw [hu]
      exact ih (simInv_find hinv hp hl)
    | @union i j k ri rj hri hrj hne huniq_k =>
      have hu : unionsOnly (.union i j k :: rest) = .union i j k :: unionsOnly rest := rfl
      rw [hu]
      have hri' : s'.IsSetRoot i ri := ⟨(hinv.root_iff ri).mp hri.1, (hinv.name_eq ri hri.1).symm.trans hri.2⟩
      have hrj' : s'.IsSetRoot j rj := ⟨(hinv.root_iff rj).mp hrj.1, (hinv.name_eq rj hrj.1).symm.trans hrj.2⟩
      have huniq_k' : ∀ r : Fin n, s'.IsSetRoot k r → r = ri ∨ r = rj := by
        intro r hr
        have hrs : s.father r = none := (hinv.root_iff r).mpr hr.1
        exact huniq_k r ⟨hrs, (hinv.name_eq r hrs).trans hr.2⟩
      have hstep' : Step true tie m s' (.union i j k) 1 (m + 1)
          (s'.link (s'.smallLarge ri rj (tie m)).1 (s'.smallLarge ri rj (tie m)).2 k) :=
        Step.union hri' hrj' hne huniq_k'
      have hsl_eq : s'.smallLarge ri rj (tie m) = s.smallLarge ri rj (tie m) := by
        simp only [State.smallLarge, ← hinv.count_eq ri hri.1, ← hinv.count_eq rj hrj.1]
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
      have hinv₁ : SimInv (s.link small large k) (s'.link small large k) := by
        refine ⟨?_, ?_, ?_⟩
        · intro r
          simp only [State.link]
          by_cases h : r = small
          · subst h; simp [Function.update_self]
          · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.root_iff r
        · intro r hr
          have hrs : s.father r = none := by
            simp only [State.link] at hr
            by_cases h : r = small
            · subst h; simp [Function.update_self] at hr
            · rwa [Function.update_of_ne h] at hr
          simp only [State.link]
          by_cases h : r = large
          · subst h; simp [Function.update_self]
          · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.name_eq r hrs
        · intro r hr
          have hrs : s.father r = none := by
            simp only [State.link] at hr
            by_cases h : r = small
            · subst h; simp [Function.update_self] at hr
            · rwa [Function.update_of_ne h] at hr
          simp only [State.link]
          by_cases h : r = large
          · subst h; simp only [Function.update_self]
            rw [hinv.count_eq large hlarge, hinv.count_eq small hsmall]
          · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.count_eq r hrs
      rw [hsl_eq] at hstep'
      rcases ih hinv₁ with ⟨c', s'_end, hrest'⟩
      exact ⟨1 + c', s'_end, RunWith.cons hstep' hrest'⟩

lemma exists_rankForest {n : ℕ} {tie : ℕ → Bool} {σ : List (Instr n)} {cost : ℕ} {s : State n}
    (hrun : Run tie 0 (init n) σ cost s) :
    ∃ s' : State n, IsRankForest tie σ s' := by
  rcases exists_unions_run (simInv_init n) hrun with ⟨c', s', hrun'⟩
  exact ⟨s', c', hrun'⟩

/-! ### Part 2: Properties of `F` and `G`, and initial potential bound -/

lemma F_pos (k : ℕ) : 0 < F k := by
  induction k with
  | zero => simp [F]
  | succ k _ => exact Nat.two_pow_pos (F k)

lemma F_strictMono : StrictMono F := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  show F k < 2 ^ F k
  exact Nat.lt_two_pow_self

lemma le_F_G (x : ℕ) : x ≤ F (G x) :=
  Nat.find_spec (⟨x, le_F x⟩ : ∃ k, x ≤ F k)

lemma G_le_iff (x k : ℕ) : G x ≤ k ↔ x ≤ F k := by
  constructor
  · intro h
    exact le_trans (le_F_G x) (F_strictMono.monotone h)
  · intro h
    exact Nat.find_min' (⟨x, le_F x⟩ : ∃ k, x ≤ F k) h

lemma G_mono : Monotone G := by
  intro x y hxy
  rw [G_le_iff]
  exact le_trans hxy (le_F_G y)

lemma G_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ G n := by
  by_contra h
  have h0 : G n = 0 := by omega
  have hle := le_F_G n
  rw [h0, F] at hle
  omega

lemma F_lt_of_G_eq_succ {x j : ℕ} (h : G x = j + 1) : F j < x := by
  by_contra hle
  push Not at hle
  have hG := (G_le_iff x j).mpr hle
  omega

lemma rank_le_F_pred_G {n : ℕ} (hn : 2 ≤ n) (tie : ℕ → Bool) (σ : List (Instr n))
    (s' : State n) (hs' : IsRankForest tie σ s') (v : Fin n) :
    rank s' v ≤ F (G n - 1) := by
  have hcor := AHU.UnionFind.corollary_lemma_4_2 tie σ s' hs' v
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_le_real : (2 : ℝ) ^ (rank s' v) ≤ (n : ℝ) := by
    calc (2 : ℝ) ^ (rank s' v)
        = (2 : ℝ) ^ ((rank s' v : ℝ)) := (Real.rpow_natCast 2 (rank s' v)).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcor
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hpow_le : 2 ^ rank s' v ≤ n := by exact_mod_cast hpow_le_real
  have hGpos : 1 ≤ G n := G_pos_of_two_le hn
  have hFn : n ≤ 2 ^ F (G n - 1) := by
    have h1 := le_F_G n
    have h2 : G n = (G n - 1) + 1 := by omega
    rw [h2, F] at h1
    exact h1
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hpow_le hFn)

lemma sum_Ioc_half_pow_add {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ioc a b, (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : b + 1 ∉ Finset.Ioc a b := by simp
    rw [hIoc, Finset.sum_insert hnotmem]
    have hhalf : (1 / 2 : ℝ) ^ (b + 1) + (1 / 2 : ℝ) ^ (b + 1) = (1 / 2 : ℝ) ^ b := by
      rw [pow_succ]; ring
    linarith

lemma sum_Ioc_half_pow_le {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ioc a b, (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ a := by
  have h := sum_Ioc_half_pow_add hab
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
  linarith

noncomputable def potV {n : ℕ} (s' : State n) (s : State n) (v : Fin n) : ℕ :=
  match s.father v with
  | none => F (G (rank s' v))
  | some p => (F (G (rank s' v)) + 1) - rank s' p

noncomputable def pot {n : ℕ} (s' : State n) (s : State n) : ℕ :=
  ∑ v : Fin n, potV s' s v

lemma group_cost_le_n {n : ℕ} (tie : ℕ → Bool) (σ : List (Instr n))
    (s' : State n) (hs' : IsRankForest tie σ s') (i : ℕ) :
    (((Finset.univ.filter (fun v : Fin n => G (rank s' v) = i)).card * F i : ℕ) : ℝ) ≤ (n : ℝ) := by
  classical
  cases i with
  | zero =>
    simp only [F, mul_one]
    have hle : (Finset.univ.filter (fun v : Fin n => G (rank s' v) = 0)).card ≤ n := by
      calc (Finset.univ.filter (fun v : Fin n => G (rank s' v) = 0)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact_mod_cast hle
  | succ j =>
    set S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => G (rank s' v) = j + 1)
    have hsub : S ⊆ (Finset.Ioc (F j) (F (j + 1))).biUnion
        (fun r => Finset.univ.filter (fun v : Fin n => rank s' v = r)) := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_biUnion]
      refine ⟨rank s' v, ?_, by simp⟩
      rw [Finset.mem_Ioc]
      exact ⟨F_lt_of_G_eq_succ hv, (G_le_iff _ _).mp (le_of_eq hv)⟩
    have hcard_le_sum : S.card ≤ ∑ r ∈ Finset.Ioc (F j) (F (j + 1)),
        (Finset.univ.filter (fun v : Fin n => rank s' v = r)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcard_real : (S.card : ℝ) ≤ (n : ℝ) / (F (j + 1) : ℝ) := by
      have h1 : (S.card : ℝ) ≤ ∑ r ∈ Finset.Ioc (F j) (F (j + 1)),
          ((Finset.univ.filter (fun v : Fin n => rank s' v = r)).card : ℝ) := by
        exact_mod_cast hcard_le_sum
      have h2 : ∑ r ∈ Finset.Ioc (F j) (F (j + 1)),
            ((Finset.univ.filter (fun v : Fin n => rank s' v = r)).card : ℝ)
          ≤ ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (n : ℝ) / (2 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro r _
        exact AHU.UnionFind.lemma_4_2 tie σ s' hs' r
      have h3 : ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (n : ℝ) / (2 : ℝ) ^ r
          = (n : ℝ) * ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [one_div, inv_pow, div_eq_mul_inv]
      have h4 : ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ F j :=
        sum_Ioc_half_pow_le (Nat.le_of_lt (F_strictMono (Nat.lt_succ_self j)))
      have h5 : (n : ℝ) * (1 / 2 : ℝ) ^ F j = (n : ℝ) / (F (j + 1) : ℝ) := by
        rw [F, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]
      calc (S.card : ℝ)
          ≤ ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (n : ℝ) / (2 : ℝ) ^ r := le_trans h1 h2
        _ = (n : ℝ) * ∑ r ∈ Finset.Ioc (F j) (F (j + 1)), (1 / 2 : ℝ) ^ r := h3
        _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ F j := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (n : ℝ) / (F (j + 1) : ℝ) := h5
    have hFpos : (0 : ℝ) < (F (j + 1) : ℝ) := by exact_mod_cast F_pos (j + 1)
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hFpos).mp hcard_real

lemma pot_init_le {n : ℕ} (hn : 2 ≤ n) (tie : ℕ → Bool) (σ : List (Instr n))
    (s' : State n) (hs' : IsRankForest tie σ s') :
    pot s' (init n) ≤ n * G n := by
  classical
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin n)), G (rank s' v) ∈ Finset.range (G n) := by
    intro v _
    rw [Finset.mem_range]
    have hle : G (rank s' v) ≤ G n - 1 :=
      (G_le_iff _ _).mpr (rank_le_F_pred_G hn tie σ s' hs' v)
    have hGpos := G_pos_of_two_le hn
    omega
  have hpot_eq : pot s' (init n) =
      ∑ i ∈ Finset.range (G n),
        (Finset.univ.filter (fun v : Fin n => G (rank s' v) = i)).card * F i := by
    unfold pot potV
    simp only [init]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro i _
    calc ∑ v ∈ Finset.univ.filter (fun v : Fin n => G (rank s' v) = i), F (G (rank s' v))
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin n => G (rank s' v) = i), F i := by
            apply Finset.sum_congr rfl
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rw [hv]
      _ = (Finset.univ.filter (fun v : Fin n => G (rank s' v) = i)).card * F i := by simp
  have hreal : (pot s' (init n) : ℝ) ≤ ((n * G n : ℕ) : ℝ) := by
    rw [hpot_eq, Nat.cast_sum]
    calc ∑ i ∈ Finset.range (G n),
            (((Finset.univ.filter (fun v : Fin n => G (rank s' v) = i)).card * F i : ℕ) : ℝ)
        ≤ ∑ _i ∈ Finset.range (G n), (n : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            exact group_cost_le_n tie σ s' hs' i
      _ = (G n : ℝ) * (n : ℝ) := by simp
      _ = ((n * G n : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast hreal

/-! ### Part 3: Path indexing and amortized one-step bound -/

lemma isRootPath_nonempty {n : ℕ} {f : Fin n → Option (Fin n)} {i : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) : 0 < l.length := by
  cases hp <;> simp

lemma isRootPath_getLast {n : ℕ} {f : Fin n → Option (Fin n)} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) (hl : l.getLast? = some r) :
    l[l.length - 1]'(Nat.sub_lt (isRootPath_nonempty hp) Nat.one_pos) = r := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (isRootPath_nonempty hp)
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  rw [← hl, List.getLast_eq_getElem]

lemma isRootPath_adj {n : ℕ} {f : Fin n → Option (Fin n)} {i : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) :
    ∀ (j : ℕ) (hj : j + 1 < l.length), f (l[j]'(Nat.lt_of_succ_lt hj)) = some (l[j + 1]'hj) := by
  induction hp with
  | root _ =>
    intro j hj; simp at hj
  | @step v u l' hvu hp' ih =>
    intro j hj
    cases j with
    | zero =>
      cases hp' with
      | root _ => simpa using hvu
      | step _ _ => simpa using hvu
    | succ j' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      exact ih j' hj

lemma isRootPath_properDesc {n : ℕ} {f : Fin n → Option (Fin n)} {i : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) {a b : ℕ} (hab : a < b) (hb : b < l.length) :
    IsProperDesc f (l[a]'(lt_trans hab hb)) (l[b]'hb) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  induction k with
  | zero =>
    have hstep := isRootPath_adj hp a hb
    change (anc f _ 0).bind f = some _
    simpa [anc] using hstep
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := isRootPath_adj hp (a + (k + 1)) (by omega)
    change (anc f _ (k + 1)).bind f = some _
    rw [hprev]
    exact hstep

lemma strict_increases_card_le (g : ℕ → ℕ) (m : ℕ)
    (hmono : ∀ j < m, g j ≤ g (j + 1)) :
    ((Finset.range m).filter (fun j => g j ≠ g (j + 1))).card ≤ g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmono' : ∀ j < m, g j ≤ g (j + 1) := fun j hj => hmono j (Nat.lt_succ_of_lt hj)
    have hih := ih hmono'
    have h0m : g 0 ≤ g m := by
      have aux : ∀ k ≤ m, g 0 ≤ g k := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ihk =>
          intro hk
          exact le_trans (ihk (Nat.le_of_succ_le hk)) (hmono' k (by omega))
      exact aux m le_rfl
    have hms : g m ≤ g (m + 1) := hmono m (Nat.lt_succ_self m)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hne : g m ≠ g (m + 1)
    · rw [if_pos hne, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg hne]
      omega

lemma run_append {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m₁ m₂ : ℕ}
    {s₁ s₂ s₃ : State n} {σ₁ σ₂ : List (Instr n)} {c₁ c₂ : ℕ}
    (h₁ : RunWith pc tie m₁ s₁ σ₁ c₁ s₂) (h₂ : RunWith pc tie m₂ s₂ σ₂ c₂ s₃)
    (hm : m₂ = m₁ + countUnions σ₁) :
    RunWith pc tie m₁ s₁ (σ₁ ++ σ₂) (c₁ + c₂) s₃ := by
  induction h₁ generalizing σ₂ c₂ s₃ m₂ with
  | nil m s =>
    simp only [countUnions, List.filter_nil, List.length_nil, Nat.add_zero] at hm
    subst hm
    simpa using h₂
  | @cons m m' s s' s'' ins rest ca cb hstep _ ih =>
    have hm_step : m' = m + (if ins.isUnion then 1 else 0) := by
      cases hstep <;> simp [Instr.isUnion]
    have hcu : countUnions (ins :: rest) = (if ins.isUnion then 1 else 0) + countUnions rest := by
      cases ins with
      | union i j k =>
        change (Instr.union i j k :: rest.filter Instr.isUnion).length = 1 + (rest.filter Instr.isUnion).length
        simp [Nat.add_comm]
      | find i =>
        change (rest.filter Instr.isUnion).length = 0 + (rest.filter Instr.isUnion).length
        simp
    have hm' : m₂ = m' + countUnions rest := by omega
    rw [List.cons_append, Nat.add_assoc]
    exact RunWith.cons hstep (ih h₂ hm')

lemma run_unions_count {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m : ℕ}
    {s₁ s₂ : State n} {σ : List (Instr n)} {c : ℕ}
    (h : RunWith pc tie m s₁ σ c s₂) {ins : Instr n} {c_step m' : ℕ} {s₃ : State n}
    (hstep : Step pc tie (m + countUnions σ) s₂ ins c_step m' s₃) :
    RunWith pc tie m s₁ (σ ++ [ins]) (c + c_step) s₃ :=
  run_append h (by simpa using RunWith.cons hstep (RunWith.nil _ _)) rfl

lemma step_amortized {n : ℕ} (hn : 2 ≤ n) (tie : ℕ → Bool)
    (σ₁ σ₂ : List (Instr n)) (c₁ c_step m' : ℕ) (s₁ s₂ s' : State n) (ins : Instr n)
    (hrun₁ : Run tie 0 (init n) σ₁ c₁ s₁)
    (hstep : Step true tie (countUnions σ₁) s₁ ins c_step m' s₂)
    (hs' : IsRankForest tie (σ₁ ++ ins :: σ₂) s') :
    c_step + pot s' s₂ ≤ (G n + 1) + pot s' s₁ := by
  classical
  cases hstep with
  | @union i j k ri rj hri hrj hne huniq_k =>
    set sl := s₁.smallLarge ri rj (tie (countUnions σ₁))
    set small := sl.1
    set large := sl.2
    have hsl : (small = ri ∧ large = rj) ∨ (small = rj ∧ large = ri) := by
      dsimp only [small, large, sl, State.smallLarge]
      split_ifs <;> simp
    have hsmall : s₁.father small = none := by
      rcases hsl with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> [exact hri.1; exact hrj.1]
    have hrun₂ : Run tie 0 (init n) (σ₁ ++ [.union i j k]) (c₁ + 1) (s₁.link small large k) :=
      run_unions_count hrun₁ (by simpa using Step.union hri hrj hne huniq_k)
    have hs'_assoc : IsRankForest tie ((σ₁ ++ [.union i j k]) ++ σ₂) s' := by
      simpa [List.append_assoc] using hs'
    have hpd : IsProperDesc (s₁.link small large k).father small large := by
      refine ⟨1, Nat.one_pos, ?_⟩
      change (anc _ small 0).bind (s₁.link small large k).father = some large
      simp [anc, State.link, Function.update_self]
    have hrank_lt : rank s' small < rank s' large :=
      AHU.UnionFind.lemma_4_3 tie (σ₁ ++ [.union i j k]) σ₂ (c₁ + 1)
        (s₁.link small large k) s' hrun₂ hs'_assoc small large hpd
    have hpot_le : pot s' (s₁.link small large k) ≤ pot s' s₁ := by
      unfold pot
      apply Finset.sum_le_sum
      intro v _
      unfold potV
      by_cases hv : v = small
      · rw [hv]
        have hf2 : (s₁.link small large k).father small = some large := by
          simp [State.link, Function.update_self]
        rw [hsmall, hf2]
        dsimp only
        omega
      · have hf2 : (s₁.link small large k).father v = s₁.father v := by
          simp [State.link, Function.update_of_ne hv]
        rw [hf2]
    omega
  | @find i r l hp hl =>
    simp only [ite_true]
    have hlen_pos : 0 < l.length := isRootPath_nonempty hp
    have hlast : l[l.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = r := isRootPath_getLast hp hl
    have hrank_inc : ∀ (a b : ℕ) (hab : a < b) (hb : b < l.length),
        rank s' (l[a]'(lt_trans hab hb)) < rank s' (l[b]'hb) := fun a b hab hb =>
      AHU.UnionFind.lemma_4_3 tie σ₁ (.find i :: σ₂) c₁ s₁ s' hrun₁ hs'
        (l[a]'(lt_trans hab hb)) (l[b]'hb) (isRootPath_properDesc hp hab hb)
    by_cases hlen1 : l.length = 1
    · have hcomp_eq : (s₁.compress l r).father = s₁.father := by
        funext v
        simp only [State.compress]
        by_cases hmem : v ∈ l ∧ v ≠ r
        · exfalso
          rcases List.getElem_of_mem hmem.1 with ⟨idx, hidx, rfl⟩
          have hidx0 : idx = 0 := by omega
          subst hidx0
          have h0 : l[0] = r := by simpa [hlen1] using hlast
          exact hmem.2 h0
        · rw [if_neg hmem]
      have hpot_eq : pot s' (s₁.compress l r) = pot s' s₁ := by
        unfold pot potV; rw [hcomp_eq]
      rw [hlen1, hpot_eq]
      omega
    · set m_idx := l.length - 2
      have hlen_eq : l.length = m_idx + 2 := by omega
      -- Every vertex in l with index < l.length - 1 has father l[j+1] in s₁ and r in s₂
      have hne_r : ∀ (j : ℕ) (hj : j + 1 < l.length), l[j]'(Nat.lt_of_succ_lt hj) ≠ r := by
        intro j hj heq
        have hlt := hrank_inc j (l.length - 1) (by omega) (by omega)
        rw [heq, hlast] at hlt
        omega
      have hpotV_le : ∀ v : Fin n, potV s' (s₁.compress l r) v ≤ potV s' s₁ v := by
        intro v
        unfold potV
        by_cases hmem : v ∈ l ∧ v ≠ r
        · have hf2 : (s₁.compress l r).father v = some r := by simp [State.compress, hmem]
          rcases List.getElem_of_mem hmem.1 with ⟨j, hj, rfl⟩
          have hj_lt : j + 1 < l.length := by
            by_contra hge
            have hjeq : j = l.length - 1 := by omega
            subst hjeq
            exact hmem.2 hlast
          have hf1 : s₁.father (l[j]'hj) = some (l[j + 1]'hj_lt) := isRootPath_adj hp j hj_lt
          rw [hf1, hf2]
          by_cases hlast_prev : j + 1 = l.length - 1
          · have heqr : l[j + 1]'hj_lt = r := by
              have : l[j + 1]'hj_lt = l[l.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) := by
                congr 1
              rw [this, hlast]
            rw [heqr]
          · have hlt := hrank_inc (j + 1) (l.length - 1) (by omega) (by omega)
            rw [hlast] at hlt
            dsimp only
            omega
        · have hf2 : (s₁.compress l r).father v = s₁.father v := by simp [State.compress, hmem]
          rw [hf2]
      -- Define same-group indices A and group-jump indices B in range m_idx
      set g : ℕ → ℕ := fun j => if hj : j < l.length then G (rank s' (l[j]'hj)) else 0
      set A : Finset ℕ := (Finset.range m_idx).filter (fun j => g j = g (j + 1))
      set B : Finset ℕ := (Finset.range m_idx).filter (fun j => g j ≠ g (j + 1))
      have hAB_card : A.card + B.card = m_idx := by
        have h := Finset.card_filter_add_card_filter_not (s := Finset.range m_idx)
          (p := fun j => g j = g (j + 1))
        simpa [A, B] using h
      have hB_le : B.card ≤ G n - 1 := by
        have hmono_g : ∀ j < m_idx, g j ≤ g (j + 1) := by
          intro j hj
          have h1 : j < l.length := by omega
          have h2 : j + 1 < l.length := by omega
          simp only [g, dif_pos h1, dif_pos h2]
          exact G_mono (Nat.le_of_lt (hrank_inc j (j + 1) (Nat.lt_succ_self j) h2))
        have hle1 : B.card ≤ g m_idx - g 0 := strict_increases_card_le g m_idx hmono_g
        have hgm : g m_idx ≤ G n - 1 := by
          have hm_lt : m_idx < l.length := by omega
          simp only [g, dif_pos hm_lt]
          exact (G_le_iff _ _).mpr (rank_le_F_pred_G hn tie (σ₁ ++ .find i :: σ₂) s' hs' (l[m_idx]'hm_lt))
        omega
      -- Map A injectively into Fin n via j ↦ l[j]
      set mapA : ℕ → Fin n := fun j => if hj : j < l.length then l[j]'hj else r
      have hinjA : Set.InjOn mapA (A : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        have h1 : j₁ < l.length := by omega
        have h2 : j₂ < l.length := by omega
        simp only [mapA, dif_pos h1, dif_pos h2] at heq
        by_contra hne
        rcases lt_trichotomy j₁ j₂ with hlt | hEq | hgt
        · have hlt_r := hrank_inc j₁ j₂ hlt h2
          rw [heq] at hlt_r; omega
        · exact hne hEq
        · have hlt_r := hrank_inc j₂ j₁ hgt h1
          rw [heq] at hlt_r; omega
      set A' : Finset (Fin n) := A.image mapA
      have hA'_card : A'.card = A.card := Finset.card_image_of_injOn hinjA
      have hA'_drop : ∀ v ∈ A', potV s' (s₁.compress l r) v + 1 ≤ potV s' s₁ v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_range] at hj
        have h1 : j < l.length := by omega
        have h2 : j + 1 < l.length := by omega
        simp only [mapA, dif_pos h1]
        have hmem_l : l[j]'h1 ∈ l := List.getElem_mem h1
        have hne_jr : l[j]'h1 ≠ r := hne_r j h2
        have hf1 : s₁.father (l[j]'h1) = some (l[j + 1]'h2) := isRootPath_adj hp j h2
        have hf2 : (s₁.compress l r).father (l[j]'h1) = some r := by
          simp [State.compress, hmem_l, hne_jr]
        have hg_eq : G (rank s' (l[j]'h1)) = G (rank s' (l[j + 1]'h2)) := by
          have hg := hj.2
          simp only [g, dif_pos h1, dif_pos h2] at hg
          exact hg
        have hle_F : rank s' (l[j + 1]'h2) ≤ F (G (rank s' (l[j]'h1))) := by
          rw [hg_eq]
          exact le_F_G _
        have hlt_r : rank s' (l[j + 1]'h2) < rank s' r := by
          have hlt := hrank_inc (j + 1) (l.length - 1) (by omega) (by omega)
          rwa [hlast] at hlt
        unfold potV
        rw [hf1, hf2]
        dsimp only
        omega
      have hpot_drop : pot s' (s₁.compress l r) + A'.card ≤ pot s' s₁ := by
        have hsum_add : pot s' (s₁.compress l r) + A'.card =
            ∑ v : Fin n, (potV s' (s₁.compress l r) v + if v ∈ A' then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          simp [pot]
        rw [hsum_add]
        unfold pot
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v ∈ A'
        · rw [if_pos hv]; exact hA'_drop v hv
        · rw [if_neg hv, Nat.add_zero]; exact hpotV_le v
      have hGpos : 1 ≤ G n := G_pos_of_two_le hn
      omega

lemma run_amortized {n : ℕ} (hn : 2 ≤ n) (tie : ℕ → Bool)
    (σ₁ σ₂ : List (Instr n)) (c₁ c₂ : ℕ) (s₁ s₂ s' : State n)
    (hrun₁ : Run tie 0 (init n) σ₁ c₁ s₁)
    (hrun₂ : Run tie (countUnions σ₁) s₁ σ₂ c₂ s₂)
    (hs' : IsRankForest tie (σ₁ ++ σ₂) s') :
    c₂ + pot s' s₂ ≤ σ₂.length * (G n + 1) + pot s' s₁ := by
  induction σ₂ generalizing σ₁ c₁ c₂ s₁ with
  | nil =>
    cases hrun₂
    simp
  | cons ins rest ih =>
    cases hrun₂ with
    | @cons _ m₁ _ s_mid _ _ _ c_step c_rest hstep hrest =>
      have hstep_le := step_amortized hn tie σ₁ rest c₁ c_step m₁ s₁ s_mid s' ins hrun₁ hstep hs'
      have hm₁ : m₁ = countUnions (σ₁ ++ [ins]) := by
        have hcu : countUnions (σ₁ ++ [ins]) = countUnions σ₁ + (if ins.isUnion then 1 else 0) := by
          simp only [countUnions, List.filter_append, List.length_append]
          cases ins with
          | union i j k =>
            change (σ₁.filter Instr.isUnion).length + ([Instr.union i j k]).length =
              (σ₁.filter Instr.isUnion).length + 1
            simp
          | find i =>
            change (σ₁.filter Instr.isUnion).length + ([] : List (Instr n)).length =
              (σ₁.filter Instr.isUnion).length + 0
            simp
        cases hstep <;> simp [Instr.isUnion] at hcu ⊢ <;> omega
      have hrun_mid : Run tie 0 (init n) (σ₁ ++ [ins]) (c₁ + c_step) s_mid :=
        run_unions_count hrun₁ (by simpa using hstep)
      have hs'_mid : IsRankForest tie ((σ₁ ++ [ins]) ++ rest) s' := by
        simpa [List.append_assoc] using hs'
      rw [hm₁] at hrest
      have hih := ih (σ₁ ++ [ins]) (c₁ + c_step) c_rest s_mid hrun_mid hrest hs'_mid
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * (G n + 1) = rest.length * (G n + 1) + (G n + 1) := by ring
      omega

end Theorem44Helper

theorem solution (c : ℝ) :
    ∃ c' : ℝ, ∀ n : ℕ, n ≠ 1 → ∀ (σ : List (Instr n)), (σ.length : ℝ) ≤ c * n →
      ∀ (tie : ℕ → Bool) (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s →
        (cost : ℝ) ≤ c' * n * G n := by
  refine ⟨max (2 * c + 1) 0, ?_⟩
  intro n hn1 σ hlen tie cost s hrun
  by_cases hn0 : n = 0
  · subst hn0
    cases σ with
    | nil =>
      cases hrun
      simp
    | cons ins _ =>
      cases ins with
      | union i _ _ => exact Fin.elim0 i
      | find i => exact Fin.elim0 i
  · have hn2 : 2 ≤ n := by omega
    rcases Theorem44Helper.exists_rankForest hrun with ⟨s', hs'⟩
    have hrun_nil : Run tie 0 (init n) [] 0 (init n) := RunWith.nil 0 (init n)
    have hcu_nil : countUnions ([] : List (Instr n)) = 0 := rfl
    have hamort := Theorem44Helper.run_amortized hn2 tie [] σ 0 cost (init n) s s'
      hrun_nil (by simpa [hcu_nil] using hrun) (by simpa using hs')
    have hpot0 := Theorem44Helper.pot_init_le hn2 tie σ s' hs'
    have hGpos : 1 ≤ G n := Theorem44Helper.G_pos_of_two_le hn2
    have hcost_nat : cost ≤ 2 * σ.length * G n + n * G n := by
      have h1 : G n + 1 ≤ 2 * G n := by omega
      have h2 : σ.length * (G n + 1) ≤ σ.length * (2 * G n) := Nat.mul_le_mul_left _ h1
      have h3 : σ.length * (2 * G n) = 2 * σ.length * G n := by ring
      omega
    have hcost_real : (cost : ℝ) ≤ (2 * (σ.length : ℝ) + (n : ℝ)) * (G n : ℝ) := by
      have h : (cost : ℝ) ≤ ((2 * σ.length * G n + n * G n : ℕ) : ℝ) := by exact_mod_cast hcost_nat
      push_cast at h
      linarith
    have hG_nonneg : (0 : ℝ) ≤ (G n : ℝ) := by positivity
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc (cost : ℝ)
        ≤ (2 * (σ.length : ℝ) + (n : ℝ)) * (G n : ℝ) := hcost_real
      _ ≤ (2 * (c * (n : ℝ)) + (n : ℝ)) * (G n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hG_nonneg
          linarith
      _ = (2 * c + 1) * (n : ℝ) * (G n : ℝ) := by ring
      _ ≤ max (2 * c + 1) 0 * (n : ℝ) * (G n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hG_nonneg
          apply mul_le_mul_of_nonneg_right (le_max_left _ _) hn_nonneg
