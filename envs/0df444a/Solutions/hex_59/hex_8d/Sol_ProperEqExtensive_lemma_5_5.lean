-- Prove2me | solution 1 for ProperEqExtensive.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:58:38.582287+00:00
-- url     : https://prove2.me/submissions/1ac8d876-df35-4956-b7ea-35b3a606cc84

import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
open ProperEqExtensive
noncomputable section
open Classical
namespace FixedPointEncoding

structure Line (m n : ℕ) where
  q : ℚ
  e : ℚ
  z : Fin m → ℚ
  x : Fin n → ℚ

variable {m n : ℕ}

def Line.val (l : Line m n) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (l.q : ℝ) + ε * l.e + (∑ j, (l.z j : ℝ) * z j) + ∑ i, (l.x i : ℝ) * x i

def Good (F : Circuit) (q : ℚ) : Prop :=
  q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 2 ∨ q = -2 ∨
    ∃ c, Gate.const c ∈ F.gates ∧ (q = c ∨ q = -c)

def Nice (F : Circuit) (l : Line m n) : Prop :=
  Good F l.q ∧ Good F l.e ∧ (∀ j, Good F (l.z j)) ∧ ∀ i, Good F (l.x i)

def Sat (p : Line m n × Line m n) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  0 ≤ p.1.val ε z x ∧ 0 ≤ p.2.val ε z x ∧ p.1.val ε z x * p.2.val ε z x = 0

abbrev Idx (m n : ℕ) := Fin n ⊕ (Fin m ⊕ Fin m)

def SmallLCP (F : Circuit) (L : LCPFamily m) : Prop :=
  L.N ≤ 12 * (m + F.gates.length) ∧
  (∀ i, Good F (L.q0 i)) ∧ (∀ i, Good F (L.q1 i)) ∧
  (∀ i j, Good F (L.M0 i j)) ∧ ∀ i j, Good F (L.M1 i j)

def evalAt (F : Circuit) (ε : ℝ) (z : Fin m → ℝ) (x : Fin F.gates.length → ℝ)
    (i : Fin F.gates.length) :=
  F.gates[i.val].eval (Circuit.extend (Fin.cons ε z : Fin (m+1) → ℝ)) (List.ofFn x)

private def gpFlip (l : Line m n) : Line m n :=
  ⟨-l.q, -l.e, fun j => -l.z j, fun j => -l.x j⟩

private lemma gpFlip_good {F : Circuit} {q : ℚ} (h : Good F q) : Good F (-q) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl | rfl⟩
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · exact .inr (.inr (.inr (.inr (.inr ⟨_, hc, .inr rfl⟩))))
  · rw [neg_neg]
    exact .inr (.inr (.inr (.inr (.inr ⟨c, hc, .inl rfl⟩))))

private lemma gpFlip_nice {F : Circuit} {l : Line m n} (h : Nice F l) : Nice F (gpFlip l) :=
  ⟨gpFlip_good h.1, gpFlip_good h.2.1, fun j => gpFlip_good (h.2.2.1 j),
   fun j => gpFlip_good (h.2.2.2 j)⟩

private lemma gpFlip_val (l : Line m n) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    (gpFlip l).val ε z x = -l.val ε z x := by
  simp only [gpFlip, Line.val, Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma gpEq (l : Line m n) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    Sat (l, gpFlip l) ε z x ↔ l.val ε z x = 0 := by
  simp only [Sat, gpFlip_val, neg_nonneg]
  exact ⟨fun h => le_antisymm h.2.1 h.1, fun h => by simp [h]⟩

private def gpAt (i : Fin n) (c : ℚ) (j : Fin n) : ℚ := if j = i then c else 0

private lemma gpAt_sum (i : Fin n) (c : ℚ) (x : Fin n → ℝ) :
    ∑ j, (gpAt i c j : ℝ) * x j = (c : ℝ) * x i := by
  rw [Finset.sum_eq_single i]
  · simp [gpAt]
  · intro j _ h
    simp [gpAt, h]
  · simp

private lemma gpAt_good {F : Circuit} (i : Fin n) {c : ℚ} (hc : Good F c) (j : Fin n) :
    Good F (gpAt i c j) := by
  unfold gpAt
  split
  · exact hc
  · exact .inl rfl

private lemma gpGet (x : Fin n → ℝ) (a : ℕ) (ha : a < n) :
    (List.ofFn x).getD a 0 = x ⟨a, ha⟩ := by
  simp [List.getD, ha]

private def gpDiff (m : ℕ) (i a : Fin n) (c : ℚ) : Line m n :=
  ⟨0, 0, fun _ => 0, fun j => gpAt i 1 j - gpAt a c j⟩

private lemma gpDiff_val (i a : Fin n) (c : ℚ) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    (gpDiff m i a c).val ε z x = x i - c * x a := by
  simp [Line.val, gpDiff, sub_mul, Finset.sum_sub_distrib, gpAt_sum]

private lemma gpDiff_nice {F : Circuit} (i a : Fin n) (ha : a < i) {c : ℚ} (hc : Good F c) :
    Nice F (gpDiff m i a c) := by
  refine ⟨.inl rfl, .inl rfl, fun _ => .inl rfl, ?_⟩
  intro j
  by_cases h : j = i
  · simp [gpDiff, gpAt, h, ne_of_gt ha, Good]
  · by_cases h' : j = a
    · simpa [gpDiff, gpAt, h, h', ne_of_lt ha] using gpFlip_good hc
    · simp [gpDiff, gpAt, h, h', Good]

private lemma gpConst {F : Circuit} {j : Fin F.gates.length} {c : ℚ}
    (h : F.gates[j.val] = .const c) : Good F c := by
  have hc : Gate.const c ∈ F.gates := h ▸ List.getElem_mem j.isLt
  exact .inr (.inr (.inr (.inr (.inr ⟨c, hc, .inl rfl⟩))))

private lemma gpMax (u a b : ℝ) :
    (0 ≤ u - a ∧ 0 ≤ u - b ∧ (u - a) * (u - b) = 0) ↔ u = max a b := by
  simp only [sub_nonneg, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨ha, hb, h | h⟩
    · exact le_antisymm (h ▸ le_max_left _ _) (max_le ha hb)
    · exact le_antisymm (h ▸ le_max_right _ _) (max_le ha hb)
  · rintro rfl
    exact ⟨le_max_left _ _, le_max_right _ _, max_choice _ _⟩

private lemma gpMin (u a b : ℝ) :
    (0 ≤ a - u ∧ 0 ≤ b - u ∧ (a - u) * (b - u) = 0) ↔ u = min a b := by
  simp only [sub_nonneg, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨ha, hb, h | h⟩
    · exact le_antisymm (le_min ha hb) (h ▸ min_le_left _ _)
    · exact le_antisymm (le_min ha hb) (h ▸ min_le_right _ _)
  · rintro rfl
    exact ⟨min_le_left _ _, min_le_right _ _, (min_choice _ _).imp Eq.symm Eq.symm⟩

private lemma gate_pair (F : Circuit) (shape : F.HasShape (m+1) m) (pl : F.IsPL)
    (i : Fin F.gates.length) :
    ∃ p : Line m F.gates.length × Line m F.gates.length, Nice F p.1 ∧ Nice F p.2 ∧
      (∀ ε z x, ∀ c, F.gates[i.val] = .const c → Sat p ε z x → x i = (c : ℝ)) ∧
      ∀ ε z x, (∀ j : Fin F.gates.length, ∀ c, F.gates[j.val] = .const c → x j = (c : ℝ)) →
        (Sat p ε z x ↔ x i = evalAt F ε z x i) := by
  have wf := shape.1.1 i.val i.isLt
  have earlier (a b : ℕ) (h : F.gates[i.val].args = [a,b]) :
      a < F.gates.length ∧ b < F.gates.length ∧ a < i.val ∧ b < i.val := by
    have ha := wf.2 a (by simp [h])
    have hb := wf.2 b (by simp [h])
    exact ⟨ha.trans i.isLt, hb.trans i.isLt, ha, hb⟩
  unfold evalAt
  cases hg : F.gates[i.val] with
  | const c =>
    let l : Line m F.gates.length := ⟨-c, 0, fun _ => 0, gpAt i 1⟩
    have hl : Nice F l := by
      exact ⟨gpFlip_good (gpConst (j := i) hg), .inl rfl, fun _ => .inl rfl,
        gpAt_good i (by simp [Good])⟩
    have he (ε z x) : Sat (l, gpFlip l) ε z x ↔ x i = (c : ℝ) := by
      rw [gpEq]
      simp [l, Line.val, gpAt_sum, neg_add_eq_zero]
      exact eq_comm
    refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, ?_, fun ε z x _ => he ε z x⟩
    intro ε z x d hd
    cases hd
    exact (he ε z x).mp
  | input k =>
    have hk : k < m+1 := shape.2.1 ▸ wf.1 k hg
    cases k with
    | zero =>
      let l : Line m F.gates.length := ⟨0, -1, fun _ => 0, gpAt i 1⟩
      have hl : Nice F l :=
        ⟨.inl rfl, by simp [l, Good], fun _ => .inl rfl, gpAt_good i (by simp [Good])⟩
      refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
      intro ε z x _
      rw [gpEq]
      simp [Gate.eval, Circuit.extend, l, Line.val, gpAt_sum, neg_add_eq_zero]
      exact eq_comm
    | succ k =>
      let j : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let l : Line m F.gates.length := ⟨0, 0, gpAt j (-1), gpAt i 1⟩
      have hl : Nice F l :=
        ⟨.inl rfl, .inl rfl, gpAt_good j (by simp [Good]), gpAt_good i (by simp [Good])⟩
      refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
      intro ε z x _
      rw [gpEq, Gate.eval, Circuit.extend, dif_pos hk]
      change l.val ε z x = 0 ↔ x i = (Fin.cons ε z : Fin (m+1) → ℝ) j.succ
      simp [l, Line.val, gpAt_sum, neg_add_eq_zero]
      exact eq_comm
  | add a b =>
    obtain ⟨ha, hb, hai, hbi⟩ := earlier a b (by rw [hg]; rfl)
    let l : Line m F.gates.length :=
      ⟨0, 0, fun _ => 0, fun j => gpAt i 1 j - gpAt ⟨a, ha⟩ 1 j - gpAt ⟨b, hb⟩ 1 j⟩
    have hl : Nice F l := by
      refine ⟨.inl rfl, .inl rfl, fun _ => .inl rfl, ?_⟩
      intro j
      dsimp only [l, gpAt]
      split_ifs <;> norm_num [Good]
    refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
    intro ε z x _
    rw [gpEq, Gate.eval, gpGet x a ha, gpGet x b hb]
    simp [l, Line.val, sub_mul, Finset.sum_sub_distrib, gpAt_sum]
    constructor <;> intro h <;> linarith
  | sub a b =>
    obtain ⟨ha, hb, hai, hbi⟩ := earlier a b (by rw [hg]; rfl)
    let l : Line m F.gates.length :=
      ⟨0, 0, fun _ => 0, fun j => gpAt i 1 j - gpAt ⟨a, ha⟩ 1 j + gpAt ⟨b, hb⟩ 1 j⟩
    have hl : Nice F l := by
      refine ⟨.inl rfl, .inl rfl, fun _ => .inl rfl, ?_⟩
      intro j
      dsimp only [l, gpAt]
      split_ifs <;> norm_num [Good]
    refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
    intro ε z x _
    rw [gpEq, Gate.eval, gpGet x a ha, gpGet x b hb]
    simp [l, Line.val, sub_mul, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, gpAt_sum]
    constructor <;> intro h <;> linarith
  | mul a b =>
    obtain ⟨ha, hb, hai, hbi⟩ := earlier a b (by rw [hg]; rfl)
    rcases pl i.val i.isLt a b hg with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [List.getElem?_eq_getElem ha, Option.some.injEq] at hc
      let l := gpDiff m i ⟨b, hb⟩ c
      have hl : Nice F l := gpDiff_nice i _ hbi (gpConst (j := ⟨a, ha⟩) hc)
      refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
      intro ε z x hx
      rw [gpEq, Gate.eval, gpGet x a ha, gpGet x b hb, hx ⟨a, ha⟩ c hc]
      simp only [l, gpDiff_val, sub_eq_zero]
    · rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hc
      let l := gpDiff m i ⟨a, ha⟩ c
      have hl : Nice F l := gpDiff_nice i _ hai (gpConst (j := ⟨b, hb⟩) hc)
      refine ⟨(l, gpFlip l), hl, gpFlip_nice hl, by simp, ?_⟩
      intro ε z x hx
      rw [gpEq, Gate.eval, gpGet x a ha, gpGet x b hb, hx ⟨b, hb⟩ c hc, mul_comm]
      simp only [l, gpDiff_val, sub_eq_zero]
  | max a b =>
    obtain ⟨ha, hb, hai, hbi⟩ := earlier a b (by rw [hg]; rfl)
    refine ⟨(gpDiff m i ⟨a, ha⟩ 1, gpDiff m i ⟨b, hb⟩ 1),
      gpDiff_nice i _ hai (by simp [Good]), gpDiff_nice i _ hbi (by simp [Good]), by simp, ?_⟩
    intro ε z x _
    simp only [Sat, gpDiff_val, Rat.cast_one, one_mul, Gate.eval, gpGet x a ha, gpGet x b hb, gpMax]
  | min a b =>
    obtain ⟨ha, hb, hai, hbi⟩ := earlier a b (by rw [hg]; rfl)
    refine ⟨(gpFlip (gpDiff m i ⟨a, ha⟩ 1), gpFlip (gpDiff m i ⟨b, hb⟩ 1)),
      gpFlip_nice (gpDiff_nice i _ hai (by simp [Good])),
      gpFlip_nice (gpDiff_nice i _ hbi (by simp [Good])), by simp, ?_⟩
    intro ε z x _
    simp only [Sat, gpFlip_val, gpDiff_val, Rat.cast_one, one_mul, neg_sub,
      Gate.eval, gpGet x a ha, gpGet x b hb, gpMin]

private def execute (input : ℕ → ℝ) (g : List Gate) : List ℝ :=
  g.foldl (fun acc a => acc ++ [a.eval input acc]) []

private lemma exec_extends (input : ℕ → ℝ) (gs : List Gate) (init : List ℝ) :
    ∃ ys : List ℝ, ys.length = gs.length ∧
      gs.foldl (fun acc a => acc ++ [a.eval input acc]) init = init ++ ys := by
  induction gs generalizing init with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons g gs ih =>
    obtain ⟨ys,hy,he⟩ := ih (init ++ [g.eval input init])
    exact ⟨g.eval input init :: ys, by simp [hy], by simp [he]⟩

private lemma exec_len (input : ℕ → ℝ) (gs : List Gate) :
    (execute input gs).length = gs.length := by
  obtain ⟨_, h, e⟩ := exec_extends input gs []
  simp [execute, e, h]

private lemma exec_prefix (input : ℕ → ℝ) (gs : List Gate) (k : ℕ) (hk : k ≤ gs.length) :
    execute input (gs.take k) = (execute input gs).take k := by
  obtain ⟨ys,_,hy⟩ := exec_extends input (gs.drop k) (execute input (gs.take k))
  have h : execute input gs = execute input (gs.take k) ++ ys := by
    rw [← hy]
    unfold execute
    rw [← List.foldl_append, List.take_append_drop]
  rw [h, List.take_left' (by simp [exec_len, hk])]

private lemma gate_take (g : Gate) (input : ℕ → ℝ) (l : List ℝ) (i : ℕ)
    (ha : ∀ a ∈ g.args, a < i) : g.eval input (l.take i) = g.eval input l := by
  have h (a : ℕ) (h : a < i) : (l.take i).getD a 0 = l.getD a 0 := by
    simp [List.getD_eq_getElem?_getD, h]
  cases g <;> try rfl
  all_goals simp [Gate.args] at ha; simp only [Gate.eval, h _ ha.1, h _ ha.2]

private lemma eval_iff (F : Circuit) (shape : F.HasShape (m+1) m) (ε : ℝ) (z : Fin m → ℝ)
    (x : Fin F.gates.length → ℝ) :
    (∀ i, x i = evalAt F ε z x i) ↔ List.ofFn x = F.values (Circuit.extend (Fin.cons ε z : Fin (m+1) → ℝ)) := by
  let input := Circuit.extend (Fin.cons ε z : Fin (m+1) → ℝ)
  have succ (k : ℕ) (hk : k < F.gates.length) :
      execute input (F.gates.take (k+1)) = execute input (F.gates.take k) ++
        [F.gates[k].eval input (execute input (F.gates.take k))] := by
    rw [List.take_succ_eq_append_getElem hk]
    simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have step (k : ℕ) (hk : k < F.gates.length) :
      (List.ofFn x).take (k+1) = (List.ofFn x).take k ++ [x ⟨k,hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_ofFn]
  change _ ↔ List.ofFn x = execute input F.gates
  constructor
  · intro h
    have all (k : ℕ) (hk : k ≤ F.gates.length) :
        (List.ofFn x).take k = execute input (F.gates.take k) := by
      induction k with
      | zero => simp [execute]
      | succ k ih =>
        rw [step k hk, succ k hk, ← ih (by omega), gate_take _ _ _ k (shape.1.1 k hk).2]
        rw [h ⟨k,hk⟩]; rfl
    simpa [List.take_of_length_le (show (List.ofFn x).length ≤ F.gates.length by simp)]
      using all F.gates.length le_rfl
  · intro h i
    have all (k : ℕ) (hk : k ≤ F.gates.length) :
        execute input (F.gates.take k) = (List.ofFn x).take k := by rw [exec_prefix _ _ _ hk, h]
    have h' := succ i.val i.isLt
    rw [all _ i.isLt, all _ i.isLt.le, step _ i.isLt,
      gate_take _ _ _ i.val (shape.1.1 _ i.isLt).2] at h'
    exact List.singleton_inj.mp (List.append_cancel_left h')

private def capRow (j : Fin m) : Line m n × Line m n :=
  (⟨1,0,fun k => if k = j then -1 else 0,fun _ => 0⟩, ⟨0,0,fun _ => 0,fun _ => 0⟩)

private def readRow (j : Fin m) (i : Fin n) : Line m n × Line m n :=
  (⟨0,0,fun k => if k = j then -1 else 0,fun k => if k = i then 1 else 0⟩,
   ⟨0,0,fun k => if k = j then 1 else 0,fun k => if k = i then -1 else 0⟩)

private lemma capSat (j : Fin m) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    Sat (capRow j) ε z x ↔ z j ≤ 1 := by
  simp [Sat, capRow, Line.val, apply_ite Rat.cast, ite_mul]

private lemma readSat (j : Fin m) (i : Fin n) (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    Sat (readRow j i) ε z x ↔ x i = z j := by
  simp [Sat, readRow, Line.val, apply_ite Rat.cast, ite_mul]
  constructor
  · rintro ⟨h,k,_⟩; linarith
  · intro h; simp [h]

private lemma capNice (F : Circuit) (j : Fin m) :
    Nice F (capRow (n := n) j).1 ∧ Nice F (capRow (n := n) j).2 := by
  simp [Nice, capRow, Good]
  grind

private lemma readNice (F : Circuit) (j : Fin m) (i : Fin n) :
    Nice F (readRow j i).1 ∧ Nice F (readRow j i).2 := by
  simp [Nice, readRow, Good]
  grind

private lemma output_equations (F : Circuit) (shape : F.HasShape (m+1) m) :
    ∃ o : Fin m → Fin F.gates.length, ∀ (ε : ℝ) (z : Fin m → ℝ),
      (∃ x : Fin F.gates.length → ℝ, (∀ i, x i = evalAt F ε z x i) ∧ ∀ j, x (o j) = z j) ↔
        F.toFun m (Fin.cons ε z : Fin (m+1) → ℝ) = z := by
  have hj (j : Fin m) : j.val < F.outs.length := shape.2.2.symm ▸ j.isLt
  let o : Fin m → Fin F.gates.length := fun j =>
    ⟨F.outs[j.val]'(hj j), shape.1.2 _ (List.getElem_mem _)⟩
  refine ⟨o, fun ε z => ?_⟩
  let input := Circuit.extend (Fin.cons ε z : Fin (m+1) → ℝ)
  have out (x : Fin F.gates.length → ℝ) (h : List.ofFn x = F.values input) (j : Fin m) :
      F.toFun m (Fin.cons ε z : Fin (m+1) → ℝ) j = x (o j) := by
    change (F.values input).getD (F.outs.getD j.val 0) 0 = _
    rw [← h, List.getD_eq_getElem _ _ (hj j), List.getD_eq_getElem _ _ (by
      rw [List.length_ofFn]; exact (o j).isLt), List.getElem_ofFn]
  constructor
  · rintro ⟨x, hx, hxz⟩
    exact funext fun j => (out x ((eval_iff F shape ε z x).mp hx) j).trans (hxz j)
  · intro heq
    have len : (F.values input).length = F.gates.length := exec_len input F.gates
    obtain ⟨x, hx⟩ : ∃ x : Fin F.gates.length → ℝ, List.ofFn x = F.values input := by
      generalize F.values input = l at len ⊢
      rw [← len]
      exact ⟨l.get, List.ofFn_get l⟩
    exact ⟨x, (eval_iff F shape ε z x).mpr hx, fun j => (out x hx j).symm.trans (congrFun heq j)⟩

namespace PairCompiler
open Sum (inl inr)

-- The first block stores z, x⁺ and x⁻. Each pair contributes a copy of its first side and two equality constraints.
private abbrev Vars (m n : ℕ) (J : Type) := (Fin m ⊕ Fin n ⊕ Fin n) ⊕ J ⊕ J ⊕ J
private abbrev Row (m n : ℕ) (J : Type) := ℚ × ℚ × (Vars m n J → ℚ)

variable {J : Type} {N : ℕ}

private def lineRow (l : Line m n) (a : J → ℚ) : Row m n J :=
  (l.q, l.e, Sum.elim (Sum.elim l.z (Sum.elim l.x (-l.x))) (Sum.elim a (fun _ => 0)))

private def diffRow (l : Line m n) (j : J) : Row m n J :=
  lineRow l (fun k => if j = k then -1 else 0)

variable (P : J → Line m n × Line m n) (e : Vars m n J ≃ Fin N)

private def rows : Vars m n J → Row m n J :=
  Sum.elim (fun _ => 0) (Sum.elim (fun j => lineRow (P j).2 0)
    (Sum.elim (fun j => diffRow (P j).1 j) (fun j => -diffRow (P j).1 j)))

private abbrev family : LCPFamily m where
  N := N
  M0 i k := (rows P (e.symm i)).2.2 (e.symm k)
  M1 _ _ := 0
  q0 i := (rows P (e.symm i)).1
  q1 i := (rows P (e.symm i)).2.1
  proj i := e (inl (inl i))

private lemma goodNeg {F : Circuit} {q : ℚ} (h : Good F q) : Good F (-q) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl | rfl⟩
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · simp [Good]
  · exact .inr (.inr (.inr (.inr (.inr ⟨_, hc, .inr rfl⟩))))
  · rw [neg_neg]; exact .inr (.inr (.inr (.inr (.inr ⟨c, hc, .inl rfl⟩))))

private def goodRow (F : Circuit) (r : Row m n J) : Prop :=
  Good F r.1 ∧ Good F r.2.1 ∧ ∀ k, Good F (r.2.2 k)

private lemma goodLine {F : Circuit} {l : Line m n} (hl : Nice F l)
    {a : J → ℚ} (ha : ∀ j, Good F (a j)) : goodRow F (lineRow l a) := by
  refine ⟨hl.1, hl.2.1, ?_⟩
  rintro ((i | i | i) | j | j)
  · exact hl.2.2.1 i
  · exact hl.2.2.2 i
  · exact goodNeg (hl.2.2.2 i)
  · exact ha j
  · exact .inl rfl

private lemma goodRows {F : Circuit} (hp : ∀ i, Nice F (P i).1 ∧ Nice F (P i).2)
    (i : Vars m n J) : goodRow F (rows P i) := by
  have hd (j : J) : goodRow F (diffRow (P j).1 j) := by
    apply goodLine (hp j).1
    intro k
    split <;> simp [Good]
  rcases i with i | j | j | j
  · exact ⟨.inl rfl, .inl rfl, fun _ => .inl rfl⟩
  · exact goodLine (hp j).2 (fun _ => .inl rfl)
  · exact hd j
  · exact ⟨goodNeg (hd j).1, goodNeg (hd j).2.1, fun k => goodNeg ((hd j).2.2 k)⟩

private lemma small {F : Circuit} (hn : N ≤ 12 * (m + F.gates.length))
    (hp : ∀ i, Nice F (P i).1 ∧ Nice F (P i).2) : SmallLCP F (family P e) :=
  ⟨hn, fun i => (goodRows P hp (e.symm i)).1, fun i => (goodRows P hp (e.symm i)).2.1,
    fun i k => (goodRows P hp (e.symm i)).2.2 (e.symm k), fun _ _ => .inl rfl⟩

private def readZ (u : Vars m n J → ℝ) (i : Fin m) := u (inl (inl i))
private def readX (u : Vars m n J → ℝ) (i : Fin n) :=
  u (inl (inr (inl i))) - u (inl (inr (inr i)))
private def readA (u : Vars m n J → ℝ) (j : J) := u (inr (inl j))

variable [Fintype J] (ε : ℝ) (u : Vars m n J → ℝ)

private def rowVal (r : Row m n J) : ℝ :=
  (r.1 : ℝ) + ε * r.2.1 + ∑ k, (r.2.2 k : ℝ) * u k

private lemma valZero : rowVal ε u 0 = 0 := by
  simp [rowVal]

private lemma valNeg (r : Row m n J) : rowVal ε u (-r) = -rowVal ε u r := by
  simp [rowVal]
  ring

private lemma valLine (l : Line m n) (a : J → ℚ) :
    rowVal ε u (lineRow l a) = l.val ε (readZ u) (readX u) + ∑ j, (a j : ℝ) * readA u j := by
  simp [rowVal, lineRow, Line.val, readZ, readX, readA, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma valRight (l : Line m n) :
    rowVal ε u (lineRow l 0) = l.val ε (readZ u) (readX u) := by
  simp [valLine]

private lemma valDiff (l : Line m n) (j : J) :
    rowVal ε u (diffRow l j) = l.val ε (readZ u) (readX u) - readA u j := by
  rw [diffRow, valLine]
  rw [Finset.sum_eq_single j]
  · simp [sub_eq_add_neg]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private lemma slack (v : Fin N → ℝ) (hv : ∀ k, v (e k) = u k) (i : Vars m n J) :
    (family P e).slack ε v (e i) = rowVal ε u (rows P i) := by
  unfold LCPFamily.slack
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Rat.cast_zero, mul_zero, add_zero, hv, rowVal]

private lemma pointwise (L : LCPFamily m) (v : Fin L.N → ℝ) :
    L.Solves ε v ↔ ∀ i, 0 ≤ v i ∧ 0 ≤ L.slack ε v i ∧ v i * L.slack ε v i = 0 := by
  constructor
  · rintro ⟨hv, hw, h⟩ i
    exact ⟨hv i, hw i, congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
      (fun k => mul_nonneg (hv k) (hw k))).mp h) i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2.1, Finset.sum_eq_zero fun i _ => (h i).2.2⟩

private lemma solves (v : Fin N → ℝ) (hv : ∀ k, v (e k) = u k) :
    (family P e).Solves ε v ↔ ∀ k, 0 ≤ u k ∧ 0 ≤ rowVal ε u (rows P k) ∧
      u k * rowVal ε u (rows P k) = 0 := by
  rw [pointwise]
  symm
  apply e.forall_congr
  intro k
  rw [slack P e ε u v hv, hv]

private lemma correct (z : Fin m → ℝ) :
    ((∀ j, 0 ≤ z j) ∧ ∃ x, ∀ i, Sat (P i) ε z x) ↔
      ∃ v, (family P e).Solves ε v ∧ z = fun i => v ((family P e).proj i) := by
  constructor
  · rintro ⟨hz, x, hx⟩
    let w : Vars m n J → ℝ := Sum.elim
      (Sum.elim z (Sum.elim (fun i => max 0 (x i)) (fun i => max 0 (x i) - x i)))
      (Sum.elim (fun j => (P j).1.val ε z x) (fun _ => 0))
    have hwZ : readZ w = z := rfl
    have hwX : readX w = x := by
      funext i
      exact sub_sub_cancel (max 0 (x i)) (x i)
    have hwA (j : J) : readA w j = (P j).1.val ε z x := rfl
    let v := fun i => w (e.symm i)
    have hv (k) : v (e k) = w k := by simp [v]
    refine ⟨v, (solves P e ε w v hv).mpr ?_, funext fun i => (hv (inl (inl i))).symm⟩
    rintro (i | j | j | j)
    · change 0 ≤ w (inl i) ∧ 0 ≤ rowVal ε w 0 ∧ w (inl i) * rowVal ε w 0 = 0
      rw [valZero, mul_zero]
      refine ⟨?_, le_rfl, rfl⟩
      rcases i with i | i | i
      · exact hz i
      · exact le_max_left _ _
      · exact sub_nonneg.mpr (le_max_right _ _)
    · change 0 ≤ readA w j ∧ 0 ≤ rowVal ε w (lineRow (P j).2 0) ∧
        readA w j * rowVal ε w (lineRow (P j).2 0) = 0
      rw [valRight, hwZ, hwX, hwA]
      exact hx j
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ rowVal ε w (diffRow (P j).1 j) ∧
        0 * rowVal ε w (diffRow (P j).1 j) = 0
      rw [valDiff, hwZ, hwX, hwA, sub_self, zero_mul]
      exact ⟨le_rfl, le_rfl, rfl⟩
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ rowVal ε w (-diffRow (P j).1 j) ∧
        0 * rowVal ε w (-diffRow (P j).1 j) = 0
      rw [valNeg, valDiff, hwZ, hwX, hwA, sub_self, neg_zero, zero_mul]
      exact ⟨le_rfl, le_rfl, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    let w := fun k => v (e k)
    have h := (solves P e ε w v (fun _ => rfl)).mp hv
    refine ⟨fun i => (h (inl (inl i))).1, readX w, fun j => ?_⟩
    have hp : 0 ≤ rowVal ε w (diffRow (P j).1 j) := (h (inr (inr (inl j)))).2.1
    have hm : 0 ≤ rowVal ε w (-diffRow (P j).1 j) := (h (inr (inr (inr j)))).2.1
    have ha : (P j).1.val ε (readZ w) (readX w) = readA w j := by
      rw [valNeg] at hm
      exact sub_eq_zero.mp ((valDiff ε w (P j).1 j).symm.trans
        (le_antisymm (neg_nonneg.mp hm) hp))
    change Sat (P j) ε (readZ w) (readX w)
    unfold Sat
    rw [ha, ← valRight]
    exact h (inr (inl j))

end PairCompiler

private lemma compile_pairs (F : Circuit)
    (P : Idx m F.gates.length → Line m F.gates.length × Line m F.gates.length)
    (hp : ∀ i, Nice F (P i).1 ∧ Nice F (P i).2) :
    ∃ L : LCPFamily m, SmallLCP F L ∧ ∀ (ε : ℝ) (z : Fin m → ℝ),
      ((∀ j, 0 ≤ z j) ∧ ∃ x, ∀ i, Sat (P i) ε z x) ↔
        ∃ v, L.Solves ε v ∧ z = fun i => v (L.proj i) := by
  let e := Fintype.equivFin (PairCompiler.Vars m F.gates.length (Idx m F.gates.length))
  refine ⟨PairCompiler.family P e, PairCompiler.small P e ?_ hp, PairCompiler.correct P e⟩
  simp only [PairCompiler.Vars, Idx, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma code_cons {α : Type} (e : α → List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = (e a).length + 1 + (encList e l).length := by
  simp only [encList, List.flatMap_cons, List.length_append, List.length_cons]
  omega

private lemma code_lower {α : Type} (e : α → List Bool) (l : List α) :
    l.length + 1 ≤ (encList e l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [code_cons, List.length_cons]; omega

private lemma code_member {α : Type} (e : α → List Bool) {a : α} {l : List α} (ha : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [code_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

private lemma code_neg (q : ℚ) : (encRat (-q)).length = (encRat q).length := by
  simp only [encRat, encInt, List.length_append, List.length_cons, Rat.den_neg_eq_den,
    Rat.num_neg_eq_neg_num, Int.natAbs_neg]

private lemma code_good {F : Circuit} {q : ℚ} (h : Good F q) :
    (encRat q).length ≤ (encCircuit F).length + 12 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨c, hc, hq⟩
  all_goals try exact le_trans (show _ ≤ 12 by decide) (Nat.le_add_left _ _)
  have he := code_member encGate hc
  simp only [encGate, List.length_append] at he
  simp only [encCircuit, List.length_append]
  rcases hq with rfl | rfl
  · omega
  · rw [code_neg]; omega

private lemma code_upper {α : Type} (e : α → List Bool) (l : List α) (b : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ b) : (encList e l).length ≤ l.length * (b+1) + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [code_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma code_fn {α : Type} (e : α → List Bool) (f : Fin n → α) (b : ℕ)
    (h : ∀ i, (e (f i)).length ≤ b) : (encList e (List.ofFn f)).length ≤ n * (b+1) + 1 := by
  apply le_trans (code_upper e _ b ?_) (by rw [List.length_ofFn])
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact h i

private lemma code_nat (t : ℕ) : (encNat t).length ≤ 2*t + 1 := by
  have h : t.bits.length ≤ t := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  change (encList (fun b : Bool => [b]) t.bits).length ≤ _
  have hu := code_upper (fun b : Bool => [b]) t.bits 1 (fun _ _ => le_rfl)
  omega

private lemma size_bound : ∃ k : ℕ, ∀ (m : ℕ) (F : Circuit), F.HasShape (m+1) m →
    ∀ L : LCPFamily m, SmallLCP F L → (encLCP L).length ≤ (encCircuit F).length ^ k + k := by
  refine ⟨15, ?_⟩
  intro m F shape L small
  obtain ⟨hN, hq0, hq1, hM0, hM1⟩ := small
  let s := (encCircuit F).length
  have hs : m + F.gates.length + 2 ≤ s := by
    have hg := code_lower encGate F.gates
    have ho := code_lower encNat F.outs
    rw [shape.2.2] at ho
    simp only [s, encCircuit, List.length_append]
    omega
  have h2 : 2 ≤ s := by omega
  have hn : L.N ≤ 12*s := by omega
  have hm : m ≤ s := by omega
  have hv (v : Fin L.N → ℚ) (h : ∀ i, Good F (v i)) :
      (encRatVec v).length ≤ 12*s*(s+12+1)+1 := by
    exact (code_fn encRat v (s+12) (fun i => code_good (h i))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  have hM (M : Fin L.N → Fin L.N → ℚ) (h : ∀ i j, Good F (M i j)) :
      (encList encRatVec (List.ofFn M)).length ≤ 12*s*(12*s*(s+12+1)+1+1)+1 := by
    exact (code_fn encRatVec M _ (fun i => hv _ (h i))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  have hp : (encList encNat (List.ofFn fun i => (L.proj i : ℕ))).length ≤ s*(24*s+1+1)+1 := by
    refine (code_fn encNat _ (24*s+1) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)
    intro i
    have hi := (L.proj i).isLt
    exact (code_nat _).trans (by omega)
  have hsum : (encLCP L).length ≤ 4096*s^3 := by
    simp only [encLCP, List.length_append]
    have hs2 : s ≤ s^2 := by nlinarith
    have hs3 : 2*s^2 ≤ s^3 := by
      rw [pow_succ' s 2]
      exact Nat.mul_le_mul_right _ h2
    linarith only [h2, hs2, hs3, hn, code_nat L.N, hM _ hM0, hM _ hM1, hv _ hq0, hv _ hq1, hp]
  have hc : 4096 ≤ s^12 := le_trans (show 4096 ≤ (2:ℕ)^12 by decide) (Nat.pow_le_pow_left h2 _)
  apply hsum.trans
  change 4096*s^3 ≤ s^(12+3) + 15
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ hc).trans (Nat.le_add_right _ _)

end FixedPointEncoding
open FixedPointEncoding

theorem solution :
    ∃ k : ℕ, ∀ (m : ℕ) (F : Circuit), F.HasShape (m + 1) m → F.IsPL → F.MapsCube (m + 1) m →
      ∃ L : LCPFamily m, (encLCP L).length ≤ (encCircuit F).length ^ k + k ∧
        ∀ ε : ℝ, 0 < ε →
          {z : Fin m → ℝ | z ∈ cube m ∧ F.toFun m (Fin.cons ε z : Fin (m + 1) → ℝ) = z} =
            {z | ∃ v, L.Solves ε v ∧ z = fun i => v (L.proj i)} := by
  obtain ⟨k,hk⟩ := size_bound
  refine ⟨k, fun m F shape pl _ => ?_⟩
  choose g hg using gate_pair F shape pl
  obtain ⟨o,ho⟩ := output_equations F shape
  let P : Idx m F.gates.length → Line m F.gates.length × Line m F.gates.length :=
    Sum.elim g (Sum.elim (fun j => readRow j (o j)) (fun j => capRow j))
  have nice : ∀ i, Nice F (P i).1 ∧ Nice F (P i).2 := by
    rintro (i | j | j)
    · exact ⟨(hg i).1, (hg i).2.1⟩
    · exact readNice F j (o j)
    · exact capNice F j
  obtain ⟨L, hL, spec⟩ := compile_pairs F P nice
  refine ⟨L, hk m F shape L hL, fun ε _ => ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, ← spec ε z, ← ho ε z]
  constructor
  · rintro ⟨hz,x,hx,he⟩
    have hc (j : Fin F.gates.length) (c) (e : F.gates[j.val] = .const c) : x j = (c : ℝ) := by
      rw [hx j, evalAt, e, Gate.eval]
    refine ⟨fun j => (hz j).1, x, ?_⟩
    rintro (i | j | j)
    · exact ((hg i).2.2.2 ε z x hc).mpr (hx i)
    · exact (readSat j (o j) ε z x).mpr (he j)
    · exact (capSat j ε z x).mpr (hz j).2
  · rintro ⟨hz,x,hx⟩
    have hc (j : Fin F.gates.length) (c) (e : F.gates[j.val] = .const c) : x j = (c : ℝ) :=
      (hg j).2.2.1 ε z x c e (hx (.inl j))
    exact ⟨fun j => ⟨hz j, (capSat j ε z x).mp (hx (.inr (.inr j)))⟩, x,
      fun i => ((hg i).2.2.2 ε z x hc).mp (hx (.inl i)),
      fun j => (readSat j (o j) ε z x).mp (hx (.inr (.inl j)))⟩
