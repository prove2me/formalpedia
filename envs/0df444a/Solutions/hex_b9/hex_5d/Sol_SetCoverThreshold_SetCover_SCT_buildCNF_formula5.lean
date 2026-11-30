-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.buildCNF_formula5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.979181+00:00
-- url     : https://prove2.me/submissions/94e90f78-7c96-43e4-8991-6c23c9a7da47

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PY1

open SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT CookPvsNP

/-! ### Occurrence counts -/

/-- Number of occurrences of variable `v` in `G`, counted as (clause, position) pairs. -/
def cnt (v : ℕ) (G : CNF) : ℕ := (G.map fun C => C.countP fun l => l.2 = v).sum

@[simp] lemma cnt_nil (v : ℕ) : cnt v [] = 0 := rfl

@[simp] lemma cnt_cons (v : ℕ) (C : List (Bool × ℕ)) (G : CNF) :
    cnt v (C :: G) = C.countP (fun l => l.2 = v) + cnt v G := by
  simp [cnt]

@[simp] lemma cnt_append (v : ℕ) (G H : CNF) : cnt v (G ++ H) = cnt v G + cnt v H := by
  simp [cnt]

lemma cnt_flatMap (v : ℕ) {α : Type} (l : List α) (f : α → CNF) :
    cnt v (l.flatMap f) = (l.map fun a => cnt v (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma sum_range_succ' (f : ℕ → ℕ) (n : ℕ) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

lemma sum_range_eq_finset (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ', ih, Finset.sum_range_succ]

/-- Count of `v` among the variables `o, o+1, …, o+n-1`. -/
lemma countP_range_shift (b : ℕ → Bool) (o n v : ℕ) :
    ((List.range n).map fun q => (b q, o + q)).countP (fun l => l.2 = v) =
      if o ≤ v ∧ v < o + n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih]
    simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all <;> omega

/-! ### Well-formed clause lists -/

/-- Short clauses: at most three literals, distinct variables below `J`. -/
def Short (J : ℕ) (S : CNF) : Prop :=
  ∀ C ∈ S, C.length ≤ 3 ∧ (C.map Prod.snd).Nodup ∧ ∀ l ∈ C, l.2 < J

/-- Final clauses: exactly three literals, distinct variables below `n`. -/
def WF (n : ℕ) (G : CNF) : Prop :=
  ∀ C ∈ G, C.length = 3 ∧ (C.map Prod.snd).Nodup ∧ ∀ l ∈ C, l.2 < n

lemma WF.append {n : ℕ} {G H : CNF} (hG : WF n G) (hH : WF n H) : WF n (G ++ H) := by
  intro C hC
  rcases List.mem_append.1 hC with h | h
  · exact hG C h
  · exact hH C h

lemma WF.mono {n n' : ℕ} {G : CNF} (hG : WF n G) (h : n ≤ n') : WF n' G := by
  intro C hC
  obtain ⟨a, b, c⟩ := hG C hC
  exact ⟨a, b, fun l hl => lt_of_lt_of_le (c l hl) h⟩

lemma WF.flatMap {n : ℕ} {α : Type} (l : List α) (f : α → CNF) (h : ∀ a ∈ l, WF n (f a)) :
    WF n (l.flatMap f) := by
  intro C hC
  obtain ⟨a, ha, hC⟩ := List.mem_flatMap.1 hC
  exact h a ha C hC

lemma WF_three (n : ℕ) (a b c : Bool) (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x < n) (hy : y < n) (hz : z < n) : WF n [[(a, x), (b, y), (c, z)]] := by
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  subst hC
  refine ⟨rfl, ?_, ?_⟩
  · simp [hxy, hxz, hyz]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption

/-! ### The occurrence structure -/

lemma occVars_eq (F : CNF) :
    occVars F = ((normCNF F).flatMap fun C => C.map Prod.snd) ++
      ((normCNF F).flatMap fun C => C.map Prod.snd) := by
  simp [occVars, dblCNF, List.flatMap_append]

lemma exists_other (F : CNF) (j : ℕ) (hj : j < (occVars F).length) :
    ∃ j', j' < (occVars F).length ∧ j' ≠ j ∧ (occVars F).getD j' 0 = (occVars F).getD j 0 := by
  rw [occVars_eq] at hj ⊢
  set W := (normCNF F).flatMap fun C => C.map Prod.snd
  rw [List.length_append] at hj
  by_cases h : j < W.length
  · refine ⟨j + W.length, by rw [List.length_append]; omega, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega), List.getElem_append_left h]
    congr 1; omega
  · refine ⟨j - W.length, by rw [List.length_append]; omega, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left (by omega), List.getElem_append_right (by omega)]

/-- Characterization of `nextOcc`. -/
lemma nextOcc_spec (F : CNF) (j : ℕ) (hj : j < (occVars F).length) :
    let vs := occVars F
    nextOcc F j < vs.length ∧ vs.getD (nextOcc F j) 0 = vs.getD j 0 ∧
      ((j < nextOcc F j ∧ ∀ i, j < i → i < nextOcc F j → vs.getD i 0 ≠ vs.getD j 0) ∨
        ((∀ i, j < i → i < vs.length → vs.getD i 0 ≠ vs.getD j 0) ∧
          ∀ i, i < vs.length → vs.getD i 0 = vs.getD j 0 → nextOcc F j ≤ i)) := by
  intro vs
  have hvs : vs = occVars F := rfl
  unfold nextOcc
  simp only [← hvs]
  set v := vs.getD j 0 with hv
  rcases hfi : (vs.drop (j + 1)).findIdx? (fun u => u == v) with _ | i
  · -- no later occurrence
    simp only
    rw [List.findIdx?_eq_none_iff] at hfi
    have hlater : ∀ i, j < i → i < vs.length → vs.getD i 0 ≠ v := by
      intro i hi1 hi2 heq
      have hm : vs[i] ∈ vs.drop (j + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨i - (j + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      have := hfi _ hm
      rw [List.getD_eq_getElem _ _ hi2] at heq
      simp [heq] at this
    have hmem : v ∈ vs := by
      rw [hv, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    have hlt : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.2 hmem
    refine ⟨hlt, ?_, Or.inr ⟨hlater, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    · intro i hi heq
      by_contra hcon
      push Not at hcon
      have := List.not_of_lt_findIdx (p := fun u => u == v) (xs := vs) (i := i) hcon
      rw [List.getD_eq_getElem _ _ hi] at heq
      simp [heq] at this
  · simp only
    rw [List.findIdx?_eq_some_iff_getElem] at hfi
    obtain ⟨hi, hp, hmin⟩ := hfi
    rw [List.length_drop] at hi
    refine ⟨by omega, ?_, Or.inl ⟨by omega, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]
      rw [List.getElem_drop] at hp
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp
    · intro i' h1 h2 heq
      have := hmin (i' - (j + 1)) (by omega)
      rw [List.getElem_drop] at this
      rw [List.getD_eq_getElem _ _ (by omega)] at heq
      apply this
      have e : j + 1 + (i' - (j + 1)) = i' := by omega
      simp [e, heq]

lemma nextOcc_lt (F : CNF) (j : ℕ) (hj : j < (occVars F).length) :
    nextOcc F j < (occVars F).length := (nextOcc_spec F j hj).1

lemma nextOcc_ne (F : CNF) (j : ℕ) (hj : j < (occVars F).length) : nextOcc F j ≠ j := by
  obtain ⟨-, -, h⟩ := nextOcc_spec F j hj
  rcases h with ⟨h1, -⟩ | ⟨hlater, hfirst⟩
  · omega
  · intro heq
    obtain ⟨j', hj', hne, hval⟩ := exists_other F j hj
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hfirst j' hj' hval; omega
    · exact hlater j' h hj' hval

lemma nextOcc_inj (F : CNF) (j₁ j₂ : ℕ) (h₁ : j₁ < (occVars F).length)
    (h₂ : j₂ < (occVars F).length) (he : nextOcc F j₁ = nextOcc F j₂) : j₁ = j₂ := by
  have key : ∀ a b, a < (occVars F).length → b < (occVars F).length →
      nextOcc F a = nextOcc F b → a < b → False := by
    intro a b ha hb hab hlt
    obtain ⟨-, va, sa⟩ := nextOcc_spec F a ha
    obtain ⟨-, vb, sb⟩ := nextOcc_spec F b hb
    have hval : (occVars F).getD b 0 = (occVars F).getD a 0 := by rw [← vb, ← hab, va]
    rcases sa with ⟨a1, a2⟩ | ⟨a1, -⟩
    · rcases sb with ⟨b1, -⟩ | ⟨-, b2⟩
      · by_cases hbm : b < nextOcc F a
        · exact a2 b hlt hbm hval
        · omega
      · have := b2 a ha hval.symm; omega
    · exact a1 b hlt hb hval
  rcases lt_trichotomy j₁ j₂ with h | h | h
  · exact (key _ _ h₁ h₂ he h).elim
  · exact h
  · exact (key _ _ h₂ h₁ he.symm h).elim

lemma nextOcc_preimage (F : CNF) (v : ℕ) (hv : v < (occVars F).length) :
    ((Finset.range (occVars F).length).filter fun j => nextOcc F j = v).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨a, ha, hav⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := Finset.range (occVars F).length) (t := Finset.range (occVars F).length)
    (fun j _ => nextOcc F j)
    (fun j hj => Finset.mem_range.2 (nextOcc_lt F j (Finset.mem_range.1 hj)))
    (fun a b ha hb h => nextOcc_inj F a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h)
    le_rfl v (Finset.mem_range.2 hv)
  refine ⟨a, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, hjv⟩
    exact nextOcc_inj F j a hj (Finset.mem_range.1 ha) (by rw [hjv, hav])
  · rintro rfl
    exact ⟨Finset.mem_range.1 ha, hav.symm⟩

/-! ### Cycle clauses -/

lemma cnt_cycle (F : CNF) (v : ℕ) :
    cnt v (cycleCNF F) = if v < (occVars F).length then 4 else 0 := by
  unfold cycleCNF
  rw [cnt_flatMap, sum_range_eq_finset]
  have hterm : ∀ j ∈ Finset.range (occVars F).length,
      cnt v [[(true, j), (false, nextOcc F j)], [(false, j), (true, nextOcc F j)]] =
        2 * (if j = v then 1 else 0) + 2 * (if nextOcc F j = v then 1 else 0) := by
    intro j _
    simp only [cnt_cons, cnt_nil, List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  split_ifs with hv
  · rw [nextOcc_preimage F v hv]
    simp [Finset.filter_eq', hv]
  · have h2 : ((Finset.range (occVars F).length).filter fun j => nextOcc F j = v) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hj he
      have := nextOcc_lt F j hj; omega
    simp [Finset.filter_eq', hv, h2]

lemma short_cycle (F : CNF) : Short (occVars F).length (cycleCNF F) := by
  intro C hC
  unfold cycleCNF at hC
  obtain ⟨j, hj, hC⟩ := List.mem_flatMap.1 hC
  rw [List.mem_range] at hj
  have hne := nextOcc_ne F j hj
  have hlt := nextOcc_lt F j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · refine ⟨by simp, by simp [Ne.symm hne], ?_⟩
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> assumption
  · refine ⟨by simp, by simp [Ne.symm hne], ?_⟩
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> assumption

/-! ### Derived clauses -/

/-- Recursive form of `derivedCNF`. -/
def derAux : ℕ → CNF → CNF
  | _, [] => []
  | o, C :: D => ((List.range C.length).map fun q => ((C.getD q (false, 0)).1, o + q)) ::
      derAux (o + C.length) D

lemma der_gen (o : ℕ) (D : CNF) :
    (List.range D.length).map (fun ci =>
      (List.range (D.getD ci []).length).map fun q =>
        (((D.getD ci []).getD q (false, 0)).1, o + ((D.take ci).map List.length).sum + q)) =
      derAux o D := by
  induction D generalizing o with
  | nil => rfl
  | cons C D ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [derAux, List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil,
      Nat.add_zero]
    congr 1
    rw [← ih (o + C.length)]
    apply List.map_congr_left
    intro ci _
    simp only [Function.comp, List.getD_cons_succ, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc]

lemma derived_eq (F : CNF) : derivedCNF F = derAux 0 (dblCNF F) := by
  rw [← der_gen]
  simp [derivedCNF]

lemma cnt_derAux (v o : ℕ) (D : CNF) :
    cnt v (derAux o D) = if o ≤ v ∧ v < o + (D.map List.length).sum then 1 else 0 := by
  induction D generalizing o with
  | nil => simp [derAux]
  | cons C D ih =>
    simp only [derAux, cnt_cons, ih, countP_range_shift, List.map_cons, List.sum_cons]
    split_ifs <;> omega

lemma short_derAux (o : ℕ) (D : CNF) (hD : ∀ C ∈ D, C.length ≤ 3) :
    Short (o + (D.map List.length).sum) (derAux o D) := by
  induction D generalizing o with
  | nil => intro C hC; simp [derAux] at hC
  | cons C D ih =>
    intro C' hC'
    simp only [derAux, List.mem_cons] at hC'
    rcases hC' with rfl | h
    · refine ⟨by simpa using hD C (by simp), ?_, ?_⟩
      · rw [List.map_map]
        exact (List.nodup_range).map (fun a b h => by simpa using h)
      · intro l hl
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        rw [List.mem_range] at hq
        simp only [List.map_cons, List.sum_cons]; omega
    · have := ih (o + C.length) (fun C hC => hD C (by simp [hC])) C' h
      simp only [List.map_cons, List.sum_cons]
      refine ⟨this.1, this.2.1, fun l hl => ?_⟩
      have := this.2.2 l hl; omega

lemma dbl_len (F : CNF) : ((dblCNF F).map List.length).sum = (occVars F).length := by
  simp [occVars, List.length_flatMap]

lemma dbl_le3 (F : CNF) : ∀ C ∈ dblCNF F, C.length ≤ 3 := by
  intro C hC
  simp only [dblCNF, normCNF, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨C', -, rfl⟩ | ⟨C', -, rfl⟩ <;> simp

lemma cnt_derived (F : CNF) (v : ℕ) :
    cnt v (derivedCNF F) = if v < (occVars F).length then 1 else 0 := by
  rw [derived_eq, cnt_derAux, dbl_len]
  split_ifs <;> omega

lemma short_derived (F : CNF) : Short (occVars F).length (derivedCNF F) := by
  have := short_derAux 0 (dblCNF F) (dbl_le3 F)
  rw [dbl_len, Nat.zero_add] at this
  rw [derived_eq]; exact this

lemma derived_length (F : CNF) : (derivedCNF F).length = (dblCNF F).length := by
  simp [derivedCNF]

/-! ### Padding -/

/-- Recursive form of `paddedCNF`. -/
def padAux (J : ℕ) : ℕ → CNF → CNF
  | _, [] => []
  | o, C :: S => (C ++ (List.range (3 - C.length)).map fun i => (false, J + o + i)) ::
      padAux J (o + (3 - C.length)) S

lemma pad_gen (J o : ℕ) (S : CNF) :
    (List.range S.length).map (fun s =>
      S.getD s [] ++ (List.range (3 - (S.getD s []).length)).map fun i =>
        (false, J + o + padOff S s + i)) = padAux J o S := by
  induction S generalizing o with
  | nil => rfl
  | cons C S ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [padAux, List.getD_cons_zero]
    refine congrArg₂ List.cons (by simp [padOff]) ?_
    rw [← ih (o + (3 - C.length))]
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, List.getD_cons_succ, padOff, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc]

lemma padded_eq (J : ℕ) (S : CNF) : paddedCNF J S = padAux J 0 S := by
  rw [← pad_gen]
  simp [paddedCNF]

lemma padTotal_cons (C : List (Bool × ℕ)) (S : CNF) :
    padTotal (C :: S) = (3 - C.length) + padTotal S := by simp [padTotal]

lemma cnt_padAux (J v o : ℕ) (S : CNF) :
    cnt v (padAux J o S) = cnt v S + if J + o ≤ v ∧ v < J + o + padTotal S then 1 else 0 := by
  induction S generalizing o with
  | nil => simp [padAux, padTotal]
  | cons C S ih =>
    simp only [padAux, cnt_cons, ih, List.countP_append, countP_range_shift, padTotal_cons]
    split_ifs <;> omega

lemma wf_padAux (J o : ℕ) (S : CNF) (hS : Short J S) :
    WF (J + o + padTotal S) (padAux J o S) := by
  induction S generalizing o with
  | nil => intro C hC; simp [padAux] at hC
  | cons C S ih =>
    intro C' hC'
    simp only [padAux, List.mem_cons] at hC'
    obtain ⟨hl, hnd, hlt⟩ := hS C (by simp)
    rcases hC' with rfl | h
    · refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd, ?_, ?_⟩
        · rw [List.map_map]
          exact (List.nodup_range).map (fun a b h => by simpa using h)
        · intro a ha b hb
          obtain ⟨l, hl', rfl⟩ := List.mem_map.1 ha
          rw [List.map_map] at hb
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
          have := hlt l hl'
          simp only [Function.comp]; omega
      · intro l hl'
        rcases List.mem_append.1 hl' with h | h
        · have := hlt l h; rw [padTotal_cons]; omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
          rw [List.mem_range] at hi
          rw [padTotal_cons]; simp only; omega
    · have := ih (o + (3 - C.length)) (fun C hC => hS C (by simp [hC])) C' h
      rw [padTotal_cons]
      refine ⟨this.1, this.2.1, fun l hl => ?_⟩
      have := this.2.2 l hl; omega

lemma padAux_length (J o : ℕ) (S : CNF) : (padAux J o S).length = S.length := by
  induction S generalizing o with
  | nil => rfl
  | cons C S ih => simp [padAux, ih]

/-! ### Gadgets -/

/-- One gadget slot, with general `y` and `z` bases. -/
def gad (y z : ℕ) : CNF :=
  [[(true, y), (true, z), (true, z + 1)], [(true, y), (false, z), (true, z + 1)],
    [(true, y), (true, z), (false, z + 1)], [(true, y), (false, z), (false, z + 1)]]

lemma cnt_gad (v y z : ℕ) :
    cnt v (gad y z) = 4 * (if y = v then 1 else 0) + 4 * (if z = v then 1 else 0) +
      4 * (if z + 1 = v then 1 else 0) := by
  simp only [gad, cnt_cons, cnt_nil, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all

lemma sum_gad (v a b n : ℕ) :
    ((List.range n).map fun q => cnt v (gad (a + q) (b + 2 * q))).sum =
      (if a ≤ v ∧ v < a + n then 4 else 0) + (if b ≤ v ∧ v < b + 2 * n then 4 else 0) := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil]; split_ifs <;> omega
  | succ n ih =>
    rw [sum_range_succ', ih, cnt_gad]
    split_ifs <;> omega

lemma gadget_eq (J h : ℕ) : gadgetCNF J h = (List.range h).flatMap fun q => gad (J + q) (J + h + 2 * q) := by
  rfl

lemma cnt_gadget (v J h : ℕ) :
    cnt v (gadgetCNF J h) =
      (if J ≤ v ∧ v < J + h then 4 else 0) + (if J + h ≤ v ∧ v < J + h + 2 * h then 4 else 0) := by
  rw [gadget_eq, cnt_flatMap, sum_gad]

lemma wf_gadget (J h : ℕ) : WF (J + 3 * h) (gadgetCNF J h) := by
  rw [gadget_eq]
  apply WF.flatMap
  intro q hq
  rw [List.mem_range] at hq
  unfold gad
  have e : ∀ (G H : CNF), G ++ H = G ++ H := fun _ _ => rfl
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
  · refine ⟨rfl, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega, by simp, List.nodup_nil⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp only <;> omega

/-! ### Filler -/

lemma cnt_e1 (v z w : ℕ) :
    cnt v (e1Block z w) = (if z = v then 1 else 0) + (if w ≤ v ∧ v < w + 4 then 5 else 0) := by
  simp only [e1Block, cnt_cons, cnt_nil, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all <;> omega

lemma sum_e1 (v a b n : ℕ) :
    ((List.range n).map fun e => cnt v (e1Block (a + e) (b + 4 * e))).sum =
      (if a ≤ v ∧ v < a + n then 1 else 0) + (if b ≤ v ∧ v < b + 4 * n then 5 else 0) := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil]; split_ifs <;> omega
  | succ n ih =>
    rw [sum_range_succ', ih, cnt_e1]
    split_ifs <;> omega

lemma sum_tri (v a n : ℕ) :
    ((List.range n).map fun u => [(true, a + 3 * u), (true, a + 3 * u + 1),
      (true, a + 3 * u + 2)].countP (fun l => l.2 = v)).sum =
      if a ≤ v ∧ v < a + 3 * n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', ih]
    simp only [List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all <;> omega

lemma cnt_filler (v J h : ℕ) :
    cnt v (fillerCNF J h) =
      (if J + h ≤ v ∧ v < J + h + (2 * h) % 3 then 1 else 0) +
        (if J + 3 * h ≤ v ∧ v < J + 3 * h + 4 * ((2 * h) % 3) then 5 else 0) +
        (if J + h + (2 * h) % 3 ≤ v ∧ v < J + h + (2 * h) % 3 + 3 * ((2 * h - (2 * h) % 3) / 3)
          then 1 else 0) := by
  unfold fillerCNF
  simp only [cnt_append, cnt_flatMap, sum_e1]
  have : cnt v ((List.range ((2 * h - (2 * h) % 3) / 3)).map fun u =>
      [(true, J + h + (2 * h) % 3 + 3 * u), (true, J + h + (2 * h) % 3 + 3 * u + 1),
        (true, J + h + (2 * h) % 3 + 3 * u + 2)]) =
      if J + h + (2 * h) % 3 ≤ v ∧ v < J + h + (2 * h) % 3 + 3 * ((2 * h - (2 * h) % 3) / 3)
        then 1 else 0 := by
    rw [← sum_tri]; simp [cnt, List.map_map, Function.comp_def]
  rw [this]

lemma wf_filler (J h : ℕ) : WF (J + 3 * h + 4 * ((2 * h) % 3)) (fillerCNF J h) := by
  unfold fillerCNF
  apply WF.append
  · apply WF.flatMap
    intro e he
    rw [List.mem_range] at he
    have hr : (2 * h) % 3 ≤ 2 * h := Nat.mod_le _ _
    intro C hC
    simp only [e1Block, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨rfl, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or]
        refine ⟨⟨by omega, by omega⟩, by omega, by simp, List.nodup_nil⟩
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp only <;> omega
  · intro C hC
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hC
    rw [List.mem_range] at hu
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega, by simp, List.nodup_nil⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp only <;> omega

/-! ### The construction -/

lemma short_shortCNF (F : CNF) : Short (occVars F).length (shortCNF F) := by
  intro C hC
  rcases List.mem_append.1 hC with h | h
  · exact short_derived F C h
  · exact short_cycle F C h

lemma cnt_short (F : CNF) (v : ℕ) :
    cnt v (shortCNF F) = if v < (occVars F).length then 5 else 0 := by
  simp only [shortCNF, cnt_append, cnt_derived, cnt_cycle]
  split_ifs <;> omega

theorem build_props (F : CNF) :
    buildCNF F ≠ [] ∧ WF (buildVars F) (buildCNF F) ∧ ∀ v < buildVars F, cnt v (buildCNF F) = 5 := by
  unfold buildCNF buildVars
  split_ifs with h0
  · refine ⟨by simp [defaultCNF], ?_, ?_⟩
    · intro C hC
      simp only [defaultCNF, List.mem_replicate] at hC
      obtain ⟨-, rfl⟩ := hC
      refine ⟨rfl, by simp, ?_⟩
      intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · intro v hv
      interval_cases v <;> simp [defaultCNF, cnt]
  · simp only
    set J := (occVars F).length
    set S := shortCNF F
    set h := padTotal S
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_append, List.length_append, padded_eq, padAux_length] at hlen
      have h1 : 0 < (normCNF F).length := List.length_pos_iff.2 h0
      have h2 : 0 < (shortCNF F).length := by
        simp only [shortCNF, List.length_append, derived_length, dblCNF]
        omega
      have h3 : S.length = (shortCNF F).length := rfl
      simp only [List.length_nil] at hlen
      omega
    · refine WF.append (WF.append ?_ ?_) ?_
      · rw [padded_eq]
        exact (wf_padAux J 0 S (short_shortCNF F)).mono (by omega)
      · exact (wf_gadget J h).mono (by omega)
      · exact wf_filler J h
    · intro v hv
      simp only [cnt_append, cnt_gadget, cnt_filler]
      rw [padded_eq, cnt_padAux, cnt_short]
      have h3 : 3 * ((2 * h - (2 * h) % 3) / 3) = 2 * h - (2 * h) % 3 := by omega
      have hr : (2 * h) % 3 ≤ 2 * h := Nat.mod_le _ _
      rw [h3]
      split_ifs <;> omega

/-! ### Packaging into `Formula5` -/

lemma sum_fin3 (C : List (Bool × ℕ)) (hC : C.length = 3) (v : ℕ) :
    (∑ p : Fin 3, if (C[p.val]'(by omega)).2 = v then 1 else 0) = C.countP (fun l => l.2 = v) := by
  match C, hC with
  | [a, b, c], _ =>
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
      List.getElem_cons_succ, List.countP_cons, List.countP_nil]
    split_ifs <;> simp_all

theorem pack (G : CNF) (n : ℕ) (hne : G ≠ []) (hwf : WF n G) (h5 : ∀ v < n, cnt v G = 5) :
    ∃ φ : Formula5, φ.toCNF = G := by
  have hl : ∀ c : Fin G.length, (G[c.val]).length = 3 := fun c => (hwf _ (List.getElem_mem _)).1
  let φ : Formula5 :=
    { n := n
      M := G.length
      M_pos := List.length_pos_iff.2 hne
      clause := fun c p =>
        ((G[c.val][p.val]'(by rw [hl c]; exact p.2)).1,
          ⟨(G[c.val][p.val]'(by rw [hl c]; exact p.2)).2,
            (hwf _ (List.getElem_mem _)).2.2 _ (List.getElem_mem _)⟩)
      distinct := by
        intro c p q hpq
        simp only [Fin.mk.injEq] at hpq
        have hnd := (hwf _ (List.getElem_mem (h := c.2))).2.1
        have e := (List.Nodup.getElem_inj_iff hnd (i := p.val) (j := q.val)
          (hi := by simp [hl c]) (hj := by simp [hl c])).1 (by simpa using hpq)
        exact Fin.ext e
      five := by
        intro v
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp only [Fin.ext_iff]
        have : ∀ c : Fin G.length, (∑ p : Fin 3,
            if (G[c.val][p.val]'(by rw [hl c]; exact p.2)).2 = v.val then 1 else 0) =
            (G[c.val]).countP (fun l => l.2 = v.val) := fun c => sum_fin3 _ (hl c) v.val
        refine (Finset.sum_congr rfl (fun c _ => this c)).trans ?_
        rw [Fin.sum_univ_fun_getElem G (fun C => C.countP fun l => l.2 = v.val)]
        exact h5 v.val v.2 }
  refine ⟨φ, ?_⟩
  unfold Formula5.toCNF
  apply List.ext_getElem
  · simp [φ]
  · intro c h1 h2
    simp only [List.getElem_ofFn]
    apply List.ext_getElem
    · simp [φ, hl ⟨c, h2⟩]
    · intro p hp1 hp2
      have hp : p < 3 := by simpa [hl ⟨c, h2⟩] using hp2
      simp [φ]
      interval_cases p <;> rfl

end SetCoverThreshold.SetCover.SCT.P_PY1

open SetCoverThreshold.SetCover.SCT.P_PY1 in
theorem SetCoverThreshold.SetCover.SCT.buildCNF_formula5_pf :
    ∃ g : CookPvsNP.CNF → SetCoverThreshold.SetCover.Formula5,
      ∀ F, (g F).toCNF = SetCoverThreshold.SetCover.SCT.buildCNF F := by
  have h : ∀ F, ∃ φ : SetCoverThreshold.SetCover.Formula5,
      φ.toCNF = SetCoverThreshold.SetCover.SCT.buildCNF F := by
    intro F
    obtain ⟨hne, hwf, h5⟩ := build_props F
    exact pack _ _ hne hwf h5
  exact ⟨fun F => (h F).choose, fun F => (h F).choose_spec⟩


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution : ∃ g : CNF → Formula5, ∀ F, (g F).toCNF = buildCNF F := by
  apply SetCoverThreshold.SetCover.SCT.buildCNF_formula5_pf <;> assumption
