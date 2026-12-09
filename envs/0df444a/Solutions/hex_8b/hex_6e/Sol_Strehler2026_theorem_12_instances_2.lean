-- Prove2me | solution 2 for Strehler2026.theorem_12_instances
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T18:15:59.279689+00:00
-- url     : https://prove2.me/submissions/b7aca86f-dfd8-4a95-ae85-d072e9467bba

import Mathlib
import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs


namespace Strehler2026

theorem sgn_tri (a b : ℕ) :
    (a < b ∧ Int.sign ((a : ℤ) - b) = -1) ∨ (a = b ∧ Int.sign ((a : ℤ) - b) = 0) ∨
      (b < a ∧ Int.sign ((a : ℤ) - b) = 1) := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl ⟨h, Int.sign_eq_neg_one_of_neg (by omega)⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  · exact Or.inr (Or.inr ⟨h, Int.sign_eq_one_of_pos (by omega)⟩)

theorem sgn_anti (a b : ℕ) : Int.sign ((a : ℤ) - b) = - Int.sign ((b : ℤ) - a) := by
  rw [← Int.sign_neg, neg_sub]

theorem cross_add_left (A A' B : Multiset ℕ) : cross (A + A') B = cross A B + cross A' B := by
  simp [cross, Multiset.map_add, Multiset.sum_add]

theorem cross_add_right (A B B' : Multiset ℕ) : cross A (B + B') = cross A B + cross A B' := by
  simp [cross, Multiset.map_add, Multiset.sum_add, Multiset.sum_map_add]

theorem cross_pair (a b c d : ℕ) :
    cross {a, b} {c, d} = Int.sign ((a : ℤ) - c) + Int.sign ((a : ℤ) - d) +
      (Int.sign ((b : ℤ) - c) + Int.sign ((b : ℤ) - d)) := by
  simp [cross]

theorem sumSgn_swap (pre post : Position) (A B A' B' : Multiset ℕ) (h : A + B = A' + B') :
    sumSgn (pre ++ A' :: B' :: post) - sumSgn (pre ++ A :: B :: post) = cross A' B' - cross A B := by
  induction pre with
  | nil =>
    simp only [List.nil_append, sumSgn, List.sum_cons, cross_add_right]
    have := cross_add_left A B post.sum
    have := cross_add_left A' B' post.sum
    rw [h] at *
    linarith
  | cons c pre ih =>
    simp only [List.cons_append, sumSgn, List.sum_append, List.sum_cons]
    have : A + (B + post.sum) = A' + (B' + post.sum) := by rw [← add_assoc, h, add_assoc]
    rw [this]; linarith

theorem sumSgn_move (pre post : Position) (x y z w : ℕ) :
    sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
      sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) =
    (-Int.sign ((x : ℤ) - y) + Int.sign ((z : ℤ) - x) - Int.sign ((z : ℤ) - y)) +
    (-Int.sign ((x : ℤ) - y) + Int.sign ((w : ℤ) - x) - Int.sign ((w : ℤ) - y)) := by
  rw [sumSgn_swap pre post _ _ _ _ (by
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons,
      Multiset.singleton_add]
    exact Multiset.cons_swap _ _ _), cross_pair, cross_pair,
    sgn_anti y x, sgn_anti y w, sgn_anti x w, sgn_anti z w]
  ring

/-- Forward half: exact value. -/
theorem half_fwd (x y o : ℕ) (hxy : y < x) :
    -Int.sign ((x : ℤ) - y) + Int.sign ((o : ℤ) - x) - Int.sign ((o : ℤ) - y) =
      -3 + (if y < o ∧ o < x then 0 else if o = x ∨ o = y then 1 else 2) := by
  rcases sgn_tri x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases sgn_tri o x with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rcases sgn_tri o y with ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
  rw [e1, e2, e3] <;> split_ifs <;> omega

/-- Backward half: lower bound. -/
theorem half_bwd (x y o : ℕ) (hxy : x < y) :
    1 ≤ -Int.sign ((x : ℤ) - y) + Int.sign ((o : ℤ) - x) - Int.sign ((o : ℤ) - y) := by
  rcases sgn_tri x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases sgn_tri o x with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rcases sgn_tri o y with ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
  rw [e1, e2, e3] <;> omega

/-- Events half: each companion costs at least its events. -/
theorem half_events (x y o : ℕ) :
    (if o = x then 1 else 0 : ℤ) + (if o = y then 1 else 0) ≤
      3 + (-Int.sign ((x : ℤ) - y) + Int.sign ((o : ℤ) - x) - Int.sign ((o : ℤ) - y)) := by
  rcases sgn_tri x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases sgn_tri o x with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rcases sgn_tri o y with ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
  rw [e1, e2, e3] <;> split_ifs <;> omega

theorem isHom_pair (a b : ℕ) : IsHom {a, b} ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    have ha : a ∈ ({c, c} : Multiset ℕ) := hc ▸ by simp
    have hb : b ∈ ({c, c} : Multiset ℕ) := hc ▸ by simp
    simp at ha hb; omega
  · rintro rfl; exact ⟨a, rfl⟩

end Strehler2026
namespace Strehler2026

theorem lam_eq (x y o : ℕ) :
    lam x y o = ((if y < o ∧ o < x then 0 else if o = x ∨ o = y then 1 else 2 : ℤ) : ℚ) / 2 := by
  unfold lam; split_ifs <;> norm_num

theorem half_le_aux (D : ℤ) (h : 2 ≤ D) : (1 : ℚ) ≤ (D : ℚ) / 2 := by
  have : ((2 : ℤ) : ℚ) ≤ D := Int.cast_le.2 h
  push_cast at this; linarith

theorem events_le_aux (E : ℕ) (D : ℤ) (h : (E : ℤ) ≤ 6 + D) : (E : ℚ) / 2 ≤ 3 + (D : ℚ) / 2 := by
  have : ((E : ℤ) : ℚ) ≤ ((6 + D : ℤ) : ℚ) := Int.cast_le.2 h
  push_cast at this; linarith

theorem lam_nonneg (x y o : ℕ) : 0 ≤ lam x y o := by
  unfold lam; split_ifs <;> norm_num

theorem lam_eq_zero (x y o : ℕ) : lam x y o = 0 ↔ y < o ∧ o < x := by
  unfold lam; split_ifs with h1 h2 <;> simp_all

theorem psi_diff (p q : Position) : Psi q - Psi p = ((sumSgn q - sumSgn p : ℤ) : ℚ) / 2 := by
  unfold Psi; push_cast; ring

/-- Lemma 2 (move balance). -/
theorem move_balance (pre post : Position) (x y z w : ℕ) :
    (y < x → Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) =
        -3 + lam x y z + lam x y w) ∧
    (x < y → 1 ≤ Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
  rw [psi_diff, sumSgn_move]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [half_fwd x y z h, half_fwd x y w h, lam_eq, lam_eq]; push_cast; ring
  · have h1 := half_bwd x y z h
    have h2 := half_bwd x y w h
    exact half_le_aux _ (by omega)

/-- Inequality (2): the defect `3 + ΔΨ` of a move is at least half its number of events. -/
theorem defect_ge_events (pre post : Position) (x y z w : ℕ) :
    (events {x, z} {y, w} {y, z} {x, w} : ℚ) / 2 ≤
      3 + (Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
  rw [psi_diff, sumSgn_move]
  have hz := half_events x y z
  have hw := half_events x y w
  have key : (events {x, z} {y, w} {y, z} {x, w} : ℤ) ≤
      6 + ((-Int.sign ((x : ℤ) - y) + Int.sign ((z : ℤ) - x) - Int.sign ((z : ℤ) - y)) +
        (-Int.sign ((x : ℤ) - y) + Int.sign ((w : ℤ) - x) - Int.sign ((w : ℤ) - y))) := by
    simp only [events, isHom_pair]
    split_ifs at hz hw ⊢ <;> push_cast <;> omega
  exact events_le_aux _ _ key

/-- Lemma 6: a move has `ΔΨ = -3` (it is perfect) exactly when `y < z < x` and `y < w < x`. -/
theorem perfect_iff (pre post : Position) (x y z w : ℕ) (hxy : x ≠ y) :
    Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) = -3 ↔
      y < z ∧ z < x ∧ y < w ∧ w < x := by
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · have := (move_balance pre post x y z w).2 h
    constructor
    · intro e; linarith
    · rintro ⟨h1, h2, -, -⟩; omega
  · rw [(move_balance pre post x y z w).1 h]
    have a1 := lam_nonneg x y z
    have a2 := lam_nonneg x y w
    constructor
    · intro e
      have e1 : lam x y z = 0 := by linarith
      have e2 : lam x y w = 0 := by linarith
      exact ⟨((lam_eq_zero _ _ _).1 e1).1, ((lam_eq_zero _ _ _).1 e1).2,
        ((lam_eq_zero _ _ _).1 e2).1, ((lam_eq_zero _ _ _).1 e2).2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rw [(lam_eq_zero _ _ _).2 ⟨h1, h2⟩, (lam_eq_zero _ _ _).2 ⟨h3, h4⟩]; norm_num

end Strehler2026
namespace Strehler2026

/-! ### Theorem 3: the lower bound -/

open Classical in
/-- Proof device: how many events pile `A` still needs (`N` is the largest card). -/
noncomputable def needPile (N : ℕ) (A L G : Multiset ℕ) : ℕ :=
  if IsHom A then (if A = G ∧ N ∉ L then 0 else 2) else 1

/-- Total need of a position `p` measured against `g`; `L` collects the cards to the left. -/
noncomputable def needL (N : ℕ) : Multiset ℕ → Position → Position → ℕ
  | L, A :: p, G :: g => needPile N A L G + needL N (L + A) p g
  | _, _, _ => 0

open Classical in
theorem needPile_drop (N : ℕ) (A Q L L' G G' : Multiset ℕ) (h : ¬ (IsHom A ∧ IsHom Q)) :
    (needPile N A L G : ℤ) - needPile N Q L' G' ≤
      (if IsHom A then 1 else 0) + (if IsHom Q then 1 else 0) := by
  unfold needPile
  split_ifs <;> simp_all

open Classical in
theorem needL_swap (N : ℕ) (A B A' B' : Multiset ℕ) (hs : A + B = A' + B')
    (hA : ¬ (IsHom A ∧ IsHom A')) (hB : ¬ (IsHom B ∧ IsHom B')) (post : Position) :
    ∀ (pre g : Position) (L : Multiset ℕ),
    (needL N L (pre ++ A :: B :: post) g : ℤ) - needL N L (pre ++ A' :: B' :: post) g ≤
      (if IsHom A then 1 else 0) + (if IsHom A' then 1 else 0) +
      ((if IsHom B then 1 else 0) + (if IsHom B' then 1 else 0)) := by
  have p1 : (0 : ℤ) ≤ (if IsHom A then 1 else 0) + (if IsHom A' then 1 else 0) := by
    split_ifs <;> norm_num
  have p2 : (0 : ℤ) ≤ (if IsHom B then 1 else 0) + (if IsHom B' then 1 else 0) := by
    split_ifs <;> norm_num
  intro pre
  induction pre with
  | nil =>
    intro g L
    rcases g with _ | ⟨G1, _ | ⟨G2, g⟩⟩
    · simp [needL]; linarith
    · simp only [List.nil_append, needL]
      have := needPile_drop N A A' L L G1 G1 hA
      push_cast; linarith
    · simp only [List.nil_append, needL]
      have e : L + A + B = L + A' + B' := by rw [add_assoc, hs, ← add_assoc]
      rw [e]
      have := needPile_drop N A A' L L G1 G1 hA
      have := needPile_drop N B B' (L + A) (L + A') G2 G2 hB
      push_cast; linarith
  | cons c pre ih =>
    intro g L
    rcases g with _ | ⟨G, g⟩
    · simp [needL]; linarith
    · simp only [List.cons_append, needL]
      have := ih g (L + c)
      push_cast; linarith

open Classical in
theorem move_need (N : ℕ) (g : Position) {p q : Position} (h : IsMove p q) :
    (needL N 0 p g : ℚ) - needL N 0 q g ≤ 6 + 2 * (Psi q - Psi p) := by
  obtain ⟨pre, post, x, y, z, w, hxy, rfl, rfl⟩ := h
  have hs : ({x, z} : Multiset ℕ) + {y, w} = {y, z} + {x, w} := by
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons,
      Multiset.singleton_add]
    exact Multiset.cons_swap _ _ _
  have hA : ¬ (IsHom ({x, z} : Multiset ℕ) ∧ IsHom ({y, z} : Multiset ℕ)) := by
    rw [isHom_pair, isHom_pair]; omega
  have hB : ¬ (IsHom ({y, w} : Multiset ℕ) ∧ IsHom ({x, w} : Multiset ℕ)) := by
    rw [isHom_pair, isHom_pair]; omega
  have k1 := needL_swap N _ _ _ _ hs hA hB post pre g 0
  have k2 := defect_ge_events pre post x y z w
  have ev : ((events {x, z} {y, w} {y, z} {x, w} : ℕ) : ℤ) =
      (if IsHom ({x, z} : Multiset ℕ) then 1 else 0) + (if IsHom ({y, z} : Multiset ℕ) then 1 else 0) +
      ((if IsHom ({y, w} : Multiset ℕ) then 1 else 0) +
        (if IsHom ({x, w} : Multiset ℕ) then 1 else 0)) := by
    unfold events; push_cast; ring
  rw [← ev] at k1
  have k1' : (((needL N 0 (pre ++ {x, z} :: {y, w} :: post) g : ℤ) -
      needL N 0 (pre ++ {y, z} :: {x, w} :: post) g : ℤ) : ℚ) ≤
      ((events {x, z} {y, w} {y, z} {x, w} : ℕ) : ℤ) := Int.cast_le.2 k1
  push_cast at k1'
  linarith

theorem reach_need (N : ℕ) (g : Position) {k : ℕ} {p r : Position} (h : ReachIn k p r) :
    (needL N 0 p g : ℚ) - needL N 0 r g ≤ 6 * k + 2 * (Psi r - Psi p) := by
  induction h with
  | refl p => simp
  | step hm _ ih =>
    have := move_need N g hm
    push_cast; linarith

/-! Values at the start and the goal. -/

theorem start_succ (m : ℕ) : start (m + 1) = ({m + 1, m + 1} : Multiset ℕ) :: start m := by
  simp only [start, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_sub_add_right]

theorem goal_succ (m : ℕ) : goal (m + 1) = goal m ++ [({m + 1, m + 1} : Multiset ℕ)] := by
  simp [goal, List.range_succ]

theorem goal_succ' (m : ℕ) :
    ∃ gt : Position, goal (m + 1) = ({1, 1} : Multiset ℕ) :: gt ∧ gt.length = m := by
  refine ⟨((List.range m).map Nat.succ).map fun i => {i + 1, i + 1}, ?_, by simp⟩
  simp [goal, List.range_succ_eq_map]

theorem start_props (m : ℕ) :
    (∀ v ∈ (start m).sum, v ≤ m) ∧ Multiset.card (start m).sum = 2 * m ∧
      (∀ A ∈ start m, IsHom A) := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [start_succ]
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · simp only [List.sum_cons, Multiset.mem_add] at hv
      rcases hv with hv | hv
      · simp at hv; omega
      · have := h1 v hv; omega
    · simp [h2]; ring
    · intro A hA
      simp only [List.mem_cons] at hA
      rcases hA with rfl | hA
      · exact ⟨_, rfl⟩
      · exact h3 A hA

theorem goal_props (m : ℕ) :
    (∀ v ∈ (goal m).sum, v ≤ m) ∧ Multiset.card (goal m).sum = 2 * m := by
  induction m with
  | zero => simp [goal]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [goal_succ]
    refine ⟨fun v hv => ?_, ?_⟩
    · simp only [List.sum_append, List.sum_singleton, Multiset.mem_add] at hv
      rcases hv with hv | hv
      · have := h1 v hv; omega
      · simp at hv; omega
    · simp [h2]; ring

theorem cross_const_left (c : ℕ) (B : Multiset ℕ) (h : ∀ v ∈ B, v < c) :
    cross {c, c} B = 2 * Multiset.card B := by
  have e : B.map (fun v : ℕ => Int.sign ((c : ℤ) - (v : ℤ))) = B.map (fun _ => (1 : ℤ)) :=
    Multiset.map_congr rfl fun v hv =>
      Int.sign_eq_one_of_pos (show (0 : ℤ) < (c : ℤ) - (v : ℤ) by have := h v hv; omega)
  simp [cross, e]; ring

theorem cross_zero_left (B : Multiset ℕ) : cross 0 B = 0 := by simp [cross]
theorem cross_zero_right (A : Multiset ℕ) : cross A 0 = 0 := by simp [cross]

theorem cross_const_right (c : ℕ) (A : Multiset ℕ) (h : ∀ u ∈ A, u < c) :
    cross A {c, c} = -2 * Multiset.card A := by
  induction A using Multiset.induction_on with
  | empty => simp [cross_zero_left]
  | cons a A ih =>
    rw [← Multiset.singleton_add, cross_add_left, ih (fun u hu => h u (by simp [hu]))]
    have : Int.sign ((a : ℤ) - c) = -1 :=
      Int.sign_eq_neg_one_of_neg (by have := h a (by simp); omega)
    simp [cross, this]; ring


theorem sumSgn_append_single (l : Position) (B : Multiset ℕ) :
    sumSgn (l ++ [B]) = sumSgn l + cross l.sum B := by
  induction l with
  | nil => simp [sumSgn, cross_zero_left, cross_zero_right]
  | cons A l ih =>
    simp only [List.cons_append, sumSgn, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      ih, cross_add_right, cross_add_left]
    ring

theorem sumSgn_start (m : ℕ) : sumSgn (start m) = 2 * (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp [start, sumSgn]
  | succ m ih =>
    rw [start_succ, sumSgn, ih, cross_const_left _ _ (fun v hv => by
      have := (start_props m).1 v hv; omega), (start_props m).2.1]
    push_cast; ring

theorem sumSgn_goal (m : ℕ) : sumSgn (goal m) = -2 * (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp [goal, sumSgn]
  | succ m ih =>
    rw [goal_succ, sumSgn_append_single, ih, cross_const_right _ _ (fun v hv => by
      have := (goal_props m).1 v hv; omega), (goal_props m).2]
    push_cast; ring

theorem needL_append (N : ℕ) (A G : Multiset ℕ) :
    ∀ (p g : Position) (L : Multiset ℕ), p.length = g.length →
      needL N L (p ++ [A]) (g ++ [G]) = needL N L p g + needPile N A (L + p.sum) G := by
  intro p
  induction p with
  | nil =>
    intro g L hl
    rcases g with _ | ⟨G', g⟩
    · simp [needL]
    · simp at hl
  | cons A' p ih =>
    intro g L hl
    rcases g with _ | ⟨G', g⟩
    · simp at hl
    · simp only [List.cons_append, needL, List.sum_cons]
      rw [ih g (L + A') (by simpa using hl), add_assoc L A' p.sum]
      ring

theorem need_goal (n : ℕ) : ∀ m, m ≤ n → needL n 0 (goal m) (goal m) = 0 := by
  intro m
  induction m with
  | zero => intro _; simp [goal, needL]
  | succ m ih =>
    intro hm
    rw [goal_succ, needL_append _ _ _ _ _ _ rfl, ih (by omega)]
    have hn : n ∉ 0 + (goal m).sum := by
      intro hv; rw [zero_add] at hv; have := (goal_props m).1 n hv; omega
    have hh : IsHom ({m + 1, m + 1} : Multiset ℕ) := ⟨_, rfl⟩
    rw [needPile, if_pos hh, if_pos ⟨rfl, hn⟩]

theorem need_all_two (n : ℕ) : ∀ (p g : Position) (L : Multiset ℕ), n ∈ L →
    (∀ A ∈ p, IsHom A) → p.length = g.length → needL n L p g = 2 * p.length := by
  intro p
  induction p with
  | nil => intro g L _ _ _; simp [needL]
  | cons A p ih =>
    intro g L hL hh hl
    rcases g with _ | ⟨G, g⟩
    · simp at hl
    · simp only [needL]
      rw [ih g (L + A) (Multiset.mem_add.2 (Or.inl hL)) (fun B hB => hh B (by simp [hB]))
        (by simpa using hl)]
      have : needPile n A L G = 2 := by
        simp [needPile, hh A (by simp), hL]
      rw [this]; simp; ring

theorem need_start (n : ℕ) (hn : 2 ≤ n) : needL n 0 (start n) (goal n) = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨gt, hg, hgl⟩ := goal_succ' m
  rw [start_succ, hg, needL, need_all_two (m + 1) (start m) gt _ (by simp)
    (start_props m).2.2 (by simp [start, hgl])]
  have hne : ({m + 1, m + 1} : Multiset ℕ) ≠ {1, 1} := by
    intro e
    have : m + 1 ∈ ({1, 1} : Multiset ℕ) := e ▸ by simp
    simp at this; omega
  have : needPile (m + 1) {m + 1, m + 1} 0 {1, 1} = 2 := by
    have hh : IsHom ({m + 1, m + 1} : Multiset ℕ) := ⟨_, rfl⟩
    rw [needPile, if_pos hh, if_neg (fun hc => hne hc.1)]
  rw [this]; simp [start]; ring

/-- Theorem 3 (lower bound; Winkler): every solution for `n ≥ 2` piles has
at least `n(2n-1)/3` moves. -/
theorem lower_bound (n k : ℕ) (hn : 2 ≤ n) (h : ReachIn k (start n) (goal n)) :
    n * (2 * n - 1) ≤ 3 * k := by
  have key := reach_need n (goal n) h
  rw [need_start n hn, need_goal n n le_rfl] at key
  unfold Psi at key
  rw [sumSgn_start, sumSgn_goal] at key
  push_cast at key
  have h2 : ((2 * n - 1 : ℕ) : ℚ) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have : ((n * (2 * n - 1) : ℕ) : ℚ) ≤ ((3 * k : ℕ) : ℚ) := by
    push_cast [h2]; nlinarith
  exact_mod_cast this

end Strehler2026
namespace Strehler2026

/-! ### A computable simulator for standard moves, proved sound -/

/-- Standard move at the 0-based boundary `j` on sorted pairs; `none` if not allowed. -/
def stdStep : List (ℕ × ℕ) → ℕ → Option (List (ℕ × ℕ))
  | (l, h) :: (l', h') :: rest, 0 =>
      if l' < h then some ((min l l', max l l') :: (min h h', max h h') :: rest) else none
  | A :: rest, j + 1 => (stdStep rest j).map (A :: ·)
  | _, _ => none

/-- Run standard moves at the boundaries `js`. -/
def runStd : List ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], P => some P
  | j :: js, P => (stdStep P j).bind (runStd js)

def toPos (P : List (ℕ × ℕ)) : Position := P.map fun ab => ({ab.1, ab.2} : Multiset ℕ)

def startP (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (n - i, n - i)
def goalP (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i + 1, i + 1)

/-- Wave `W(a ← b)` (piles numbered from 1) as 0-based boundaries `b-2, …, a-1`. -/
def wv (a b : ℕ) : List ℕ := (List.range (b - a)).map fun t => b - 2 - t
/-- Wave `R(a → b)` as 0-based boundaries `a-1, …, b-2`. -/
def rv (a b : ℕ) : List ℕ := (List.range (b - a)).map fun t => a - 1 + t

theorem pair_minmax (a b : ℕ) : ({min a b, max a b} : Multiset ℕ) = {a, b} := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Multiset.pair_comm]

theorem stdStep_sound : ∀ (j : ℕ) (P Q : List (ℕ × ℕ)),
    stdStep P j = some Q → IsMove (toPos P) (toPos Q)
  | 0, [], Q, hs => by simp [stdStep] at hs
  | 0, [_], Q, hs => by simp [stdStep] at hs
  | 0, (l, h) :: (l', h') :: rest, Q, hs => by
      simp only [stdStep] at hs
      split_ifs at hs with hlt
      cases hs
      refine ⟨[], toPos rest, h, l', l, h', by omega, ?_, ?_⟩
      · show ({l, h} : Multiset ℕ) :: ({l', h'} : Multiset ℕ) :: toPos rest = _
        rw [Multiset.pair_comm l h]; rfl
      · show ({min l l', max l l'} : Multiset ℕ) :: ({min h h', max h h'} : Multiset ℕ) ::
          toPos rest = _
        rw [pair_minmax, pair_minmax, Multiset.pair_comm l l']; rfl
  | j + 1, [], Q, hs => by simp [stdStep] at hs
  | j + 1, A :: rest, Q, hs => by
      simp only [stdStep, Option.map_eq_some_iff] at hs
      obtain ⟨Q', hQ', rfl⟩ := hs
      obtain ⟨pre, post, x, y, z, w, hxy, h1, h2⟩ := stdStep_sound j rest Q' hQ'
      refine ⟨({A.1, A.2} : Multiset ℕ) :: pre, post, x, y, z, w, hxy, ?_, ?_⟩
      · show ({A.1, A.2} : Multiset ℕ) :: toPos rest = _
        rw [h1]; rfl
      · show ({A.1, A.2} : Multiset ℕ) :: toPos Q' = _
        rw [h2]; rfl

theorem runStd_sound : ∀ (js : List ℕ) (P Q : List (ℕ × ℕ)),
    runStd js P = some Q → ReachIn js.length (toPos P) (toPos Q)
  | [], P, Q, h => by
      simp only [runStd, Option.some.injEq] at h
      subst h; exact ReachIn.refl _
  | j :: js, P, Q, h => by
      simp only [runStd, Option.bind_eq_some_iff] at h
      obtain ⟨P', h1, h2⟩ := h
      exact ReachIn.step (stdStep_sound j P P' h1) (runStd_sound js P' Q h2)

theorem toPos_startP (n : ℕ) : toPos (startP n) = start n := by
  simp [toPos, startP, start]

theorem toPos_goalP (n : ℕ) : toPos (goalP n) = goal n := by
  simp [toPos, goalP, goal]

/-- An explicit standard-move solution of length `k` with `3k < n(2n-1) + 3`
pins down `a n = k` (the lower bound gives the rest). -/
theorem a_eq_of_run (n : ℕ) (hn : 2 ≤ n) (js : List ℕ)
    (h : runStd js (startP n) = some (goalP n)) (hk : 3 * js.length < n * (2 * n - 1) + 3) :
    a n = js.length := by
  have hw : ReachIn js.length (start n) (goal n) := by
    have := runStd_sound js _ _ h
    rwa [toPos_startP, toPos_goalP] at this
  refine le_antisymm (Nat.sInf_le hw) ?_
  unfold a
  refine le_csInf ⟨js.length, hw⟩ fun j hj => ?_
  have := lower_bound n j hn hj
  omega

theorem le_of_run (n : ℕ) (js : List ℕ) (h : runStd js (startP n) = some (goalP n)) :
    a n ≤ js.length := by
  have := runStd_sound js _ _ h
  rw [toPos_startP, toPos_goalP] at this
  exact Nat.sInf_le this

end Strehler2026
namespace Strehler2026

/-! ### Explicit solutions: small `n` (found by search) and `n = 9, …, 23, 25, 27`
(the wave lists printed in the paper). Boundaries are 0-based. -/

def sol2 : List ℕ := [0, 0]
def sol3 : List ℕ := [0, 1, 0, 1, 0]
def sol4 : List ℕ := [0, 0, 1, 2, 1, 0, 2, 1, 0, 1]
def sol5 : List ℕ := [0, 1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 2, 1]
def sol6 : List ℕ := [0, 0, 1, 2, 1, 0, 2, 3, 4, 3, 2, 1, 0, 2, 1, 4, 3, 2, 1, 0, 3, 2, 1]
def sol7 : List ℕ := [0, 0, 1, 2, 1, 0, 3, 2, 4, 3, 2, 1, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 3, 2, 4]
def sol8 : List ℕ := [0, 1, 0, 2, 1, 3, 2, 1, 0, 4, 3, 2, 5, 4, 3, 6, 5, 4, 3, 2, 1, 0, 2, 1, 3, 6, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 4, 3, 2]
def sol9 : List ℕ :=
  wv 1 9 ++
  wv 1 9 ++
  wv 2 8 ++
  wv 2 9 ++
  rv 5 9 ++
  rv 4 9 ++
  wv 3 5 ++
  wv 3 7 ++
  wv 4 6 ++
  wv 5 8 ++
  wv 6 8
def sol10 : List ℕ :=
  wv 1 10 ++
  wv 1 10 ++
  wv 2 10 ++
  wv 2 10 ++
  wv 3 8 ++
  rv 6 10 ++
  wv 4 6 ++
  wv 3 8 ++
  wv 4 9 ++
  wv 7 9 ++
  wv 8 10 ++
  rv 5 8 ++
  wv 5 7
def sol11 : List ℕ :=
  wv 1 11 ++
  wv 1 11 ++
  wv 2 10 ++
  rv 4 11 ++
  wv 2 10 ++
  wv 3 8 ++
  rv 5 11 ++
  rv 7 10 ++
  wv 3 9 ++
  rv 5 10 ++
  rv 4 9 ++
  rv 4 6 ++
  wv 6 8
def sol12 : List ℕ :=
  rv 1 12 ++
  rv 1 12 ++
  wv 1 10 ++
  wv 1 11 ++
  wv 2 9 ++
  wv 3 8 ++
  wv 4 7 ++
  wv 2 11 ++
  rv 8 11 ++
  rv 7 11 ++
  wv 3 8 ++
  wv 4 9 ++
  wv 8 10 ++
  rv 5 8 ++
  wv 5 7 ++
  wv 7 10
def sol13 : List ℕ :=
  wv 1 13 ++
  wv 1 13 ++
  rv 2 13 ++
  rv 2 13 ++
  wv 2 10 ++
  rv 5 12 ++
  rv 6 11 ++
  rv 4 12 ++
  rv 3 6 ++
  wv 2 8 ++
  wv 6 9 ++
  rv 8 11 ++
  wv 3 5 ++
  wv 3 6 ++
  wv 8 10 ++
  rv 5 10 ++
  wv 4 7 ++
  wv 5 8 ++
  wv 7 9
def sol14 : List ℕ :=
  wv 1 14 ++
  wv 1 14 ++
  wv 2 13 ++
  wv 2 14 ++
  wv 3 12 ++
  wv 3 14 ++
  rv 7 14 ++
  rv 8 13 ++
  rv 6 14 ++
  wv 9 10 ++
  wv 4 8 ++
  rv 6 9 ++
  wv 9 11 ++
  rv 10 13 ++
  wv 10 12 ++
  rv 7 9 ++
  rv 5 12 ++
  wv 4 6 ++
  wv 5 7 ++
  rv 6 11 ++
  rv 7 10 ++
  wv 6 7
def sol15 : List ℕ :=
  rv 1 15 ++
  rv 1 15 ++
  rv 2 14 ++
  rv 1 14 ++
  wv 1 11 ++
  wv 1 12 ++
  wv 2 10 ++
  rv 6 13 ++
  rv 7 12 ++
  wv 3 6 ++
  wv 3 7 ++
  wv 4 7 ++
  rv 8 11 ++
  rv 7 13 ++
  rv 7 12 ++
  rv 6 11 ++
  wv 8 10 ++
  rv 5 9 ++
  wv 2 6 ++
  wv 3 7 ++
  rv 6 8 ++
  rv 4 10
def sol16 : List ℕ :=
  rv 1 16 ++
  rv 1 16 ++
  rv 1 15 ++
  rv 1 15 ++
  wv 1 12 ++
  wv 1 13 ++
  wv 2 11 ++
  rv 6 14 ++
  rv 5 14 ++
  rv 7 13 ++
  wv 3 7 ++
  wv 8 11 ++
  wv 9 10 ++
  rv 5 9 ++
  wv 2 7 ++
  wv 7 12 ++
  rv 5 9 ++
  rv 4 8 ++
  rv 4 7 ++
  rv 3 6 ++
  rv 10 13 ++
  wv 6 12 ++
  wv 7 11 ++
  rv 8 10 ++
  wv 10 12
def sol17 : List ℕ :=
  rv 1 4 ++
  wv 2 3 ++
  wv 3 5 ++
  wv 3 6 ++
  wv 4 7 ++
  wv 4 8 ++
  wv 5 9 ++
  wv 5 10 ++
  wv 6 11 ++
  wv 6 12 ++
  wv 7 13 ++
  wv 7 14 ++
  wv 8 15 ++
  wv 1 16 ++
  wv 2 7 ++
  wv 3 6 ++
  wv 4 5 ++
  wv 5 8 ++
  rv 6 8 ++
  wv 8 17 ++
  rv 9 17 ++
  wv 5 8 ++
  rv 6 8 ++
  wv 3 5 ++
  rv 4 6 ++
  rv 2 7 ++
  rv 1 16 ++
  rv 8 15 ++
  rv 7 14 ++
  rv 7 13 ++
  rv 6 12 ++
  rv 6 11 ++
  rv 5 10 ++
  rv 5 9 ++
  rv 4 8 ++
  rv 4 7 ++
  rv 3 6 ++
  rv 3 5 ++
  rv 2 4 ++
  wv 1 3
def sol18 : List ℕ :=
  rv 1 18 ++
  rv 1 18 ++
  rv 2 17 ++
  rv 1 17 ++
  rv 3 16 ++
  rv 1 16 ++
  wv 1 12 ++
  wv 1 13 ++
  wv 2 11 ++
  wv 2 14 ++
  rv 8 15 ++
  wv 10 11 ++
  wv 11 12 ++
  rv 7 8 ++
  rv 13 14 ++
  rv 12 13 ++
  rv 6 15 ++
  rv 9 14 ++
  rv 5 14 ++
  rv 4 7 ++
  wv 3 6 ++
  wv 3 9 ++
  wv 6 7 ++
  wv 7 10 ++
  wv 4 12 ++
  rv 6 9 ++
  rv 5 8 ++
  wv 8 11 ++
  rv 11 13 ++
  wv 9 12
def sol19 : List ℕ :=
  rv 1 19 ++
  rv 1 19 ++
  rv 1 18 ++
  rv 1 18 ++
  wv 1 15 ++
  wv 1 16 ++
  wv 2 14 ++
  wv 2 17 ++
  wv 3 13 ++
  rv 8 17 ++
  rv 7 17 ++
  rv 9 16 ++
  rv 10 15 ++
  rv 11 14 ++
  wv 10 11 ++
  rv 8 9 ++
  rv 6 16 ++
  wv 4 7 ++
  wv 5 8 ++
  rv 7 15 ++
  rv 6 14 ++
  wv 3 9 ++
  wv 4 7 ++
  wv 5 8 ++
  wv 6 10 ++
  wv 11 13 ++
  rv 8 12 ++
  wv 7 10 ++
  wv 8 9 ++
  wv 9 11 ++
  rv 10 13
def sol20 : List ℕ :=
  wv 1 20 ++
  wv 1 20 ++
  wv 2 19 ++
  wv 2 20 ++
  wv 3 18 ++
  wv 3 20 ++
  wv 4 17 ++
  wv 4 19 ++
  wv 5 16 ++
  rv 10 20 ++
  rv 9 20 ++
  wv 5 18 ++
  wv 14 15 ++
  rv 12 14 ++
  wv 13 16 ++
  wv 14 19 ++
  rv 16 19 ++
  rv 10 12 ++
  rv 9 14 ++
  rv 8 13 ++
  wv 6 9 ++
  wv 7 10 ++
  wv 13 16 ++
  rv 9 13 ++
  wv 6 11 ++
  rv 15 19 ++
  wv 13 17 ++
  wv 7 10 ++
  wv 8 12 ++
  wv 9 13 ++
  wv 10 13 ++
  wv 11 16 ++
  wv 12 18 ++
  wv 15 18 ++
  rv 13 15
def sol21 : List ℕ :=
  wv 1 21 ++
  wv 1 21 ++
  wv 2 20 ++
  wv 2 21 ++
  wv 3 19 ++
  wv 3 21 ++
  wv 4 18 ++
  wv 4 20 ++
  wv 5 17 ++
  wv 5 21 ++
  rv 11 21 ++
  rv 12 20 ++
  rv 11 12 ++
  rv 10 21 ++
  wv 14 15 ++
  rv 9 14 ++
  rv 8 12 ++
  rv 10 11 ++
  rv 9 10 ++
  rv 7 11 ++
  wv 10 16 ++
  rv 15 20 ++
  wv 11 17 ++
  wv 12 16 ++
  rv 16 19 ++
  wv 14 18 ++
  rv 16 19 ++
  rv 15 18 ++
  wv 6 8 ++
  wv 7 9 ++
  wv 8 10 ++
  wv 6 11 ++
  wv 9 12 ++
  rv 11 17 ++
  wv 10 13 ++
  rv 7 10 ++
  wv 10 12 ++
  wv 11 14 ++
  wv 12 16 ++
  rv 13 16
def sol22 : List ℕ :=
  wv 1 22 ++
  wv 1 22 ++
  wv 2 22 ++
  wv 2 22 ++
  wv 3 20 ++
  wv 3 21 ++
  wv 4 19 ++
  wv 4 22 ++
  wv 5 18 ++
  wv 5 22 ++
  wv 6 17 ++
  rv 12 22 ++
  rv 11 22 ++
  rv 13 21 ++
  rv 14 20 ++
  rv 15 19 ++
  rv 11 13 ++
  rv 10 13 ++
  rv 9 12 ++
  wv 12 15 ++
  rv 14 21 ++
  rv 13 20 ++
  rv 8 19 ++
  rv 8 11 ++
  rv 7 15 ++
  wv 6 12 ++
  wv 10 13 ++
  wv 11 14 ++
  rv 8 11 ++
  wv 15 17 ++
  wv 14 18 ++
  rv 7 16 ++
  wv 11 13 ++
  wv 12 14 ++
  wv 16 18 ++
  rv 13 16
def sol23 : List ℕ :=
  wv 1 23 ++
  wv 1 23 ++
  wv 2 22 ++
  wv 2 23 ++
  wv 3 21 ++
  wv 3 23 ++
  wv 4 20 ++
  wv 4 22 ++
  wv 5 19 ++
  wv 5 23 ++
  wv 6 18 ++
  rv 12 23 ++
  rv 11 23 ++
  rv 13 22 ++
  rv 10 22 ++
  rv 14 21 ++
  wv 7 13 ++
  rv 15 20 ++
  wv 8 12 ++
  wv 9 13 ++
  rv 16 19 ++
  rv 14 16 ++
  wv 6 15 ++
  rv 13 21 ++
  rv 12 20 ++
  rv 11 19 ++
  wv 7 11 ++
  wv 8 13 ++
  rv 10 15 ++
  wv 9 13 ++
  wv 15 18 ++
  wv 12 14 ++
  wv 13 15 ++
  rv 10 13 ++
  wv 13 15 ++
  wv 14 17 ++
  rv 15 18
def sol25 : List ℕ :=
  rv 1 25 ++
  wv 1 25 ++
  rv 2 25 ++
  wv 1 23 ++
  rv 4 24 ++
  rv 2 24 ++
  rv 5 23 ++
  rv 3 23 ++
  rv 6 22 ++
  rv 2 22 ++
  wv 2 16 ++
  wv 2 18 ++
  wv 3 15 ++
  wv 3 19 ++
  rv 11 21 ++
  wv 4 13 ++
  wv 5 12 ++
  rv 13 20 ++
  rv 14 19 ++
  wv 6 11 ++
  wv 13 14 ++
  wv 7 12 ++
  wv 14 15 ++
  wv 4 13 ++
  wv 15 16 ++
  wv 11 14 ++
  wv 5 17 ++
  wv 6 18 ++
  wv 11 15 ++
  rv 8 11 ++
  wv 15 17 ++
  wv 15 18 ++
  wv 16 19 ++
  rv 13 16 ++
  rv 18 21 ++
  wv 16 20 ++
  wv 17 19 ++
  rv 14 17 ++
  rv 12 16 ++
  wv 7 14 ++
  rv 8 11 ++
  wv 8 15 ++
  rv 12 15 ++
  wv 11 12
def sol27 : List ℕ :=
  rv 1 4 ++
  wv 2 3 ++
  wv 3 5 ++
  wv 3 6 ++
  wv 4 7 ++
  wv 4 8 ++
  wv 5 9 ++
  wv 5 10 ++
  wv 6 11 ++
  wv 6 12 ++
  wv 7 13 ++
  wv 7 14 ++
  wv 8 15 ++
  wv 8 16 ++
  wv 9 17 ++
  wv 9 18 ++
  wv 10 19 ++
  wv 10 20 ++
  wv 11 21 ++
  wv 11 22 ++
  wv 12 23 ++
  wv 12 24 ++
  wv 13 25 ++
  wv 1 26 ++
  wv 14 27 ++
  rv 2 27 ++
  wv 5 6 ++
  wv 11 13 ++
  wv 9 10 ++
  wv 6 7 ++
  wv 2 4 ++
  wv 7 8 ++
  wv 10 11 ++
  rv 8 10 ++
  wv 4 5 ++
  rv 10 12 ++
  wv 5 9 ++
  wv 6 7 ++
  wv 2 5 ++
  wv 7 8 ++
  rv 5 7 ++
  rv 8 12 ++
  wv 4 5 ++
  wv 12 13 ++
  wv 5 6 ++
  wv 1 2 ++
  rv 7 10 ++
  wv 6 8 ++
  wv 8 9 ++
  wv 10 11 ++
  wv 7 8 ++
  wv 11 12 ++
  rv 5 7 ++
  wv 8 9 ++
  wv 4 5 ++
  wv 9 10 ++
  rv 3 5 ++
  wv 9 11 ++
  wv 5 6 ++
  wv 8 9 ++
  rv 2 5 ++
  wv 2 4 ++
  rv 5 10 ++
  wv 6 7 ++
  rv 10 12 ++
  wv 5 6 ++
  rv 7 10 ++
  wv 4 5 ++
  wv 11 13 ++
  wv 3 4 ++
  wv 10 11 ++
  wv 4 6 ++
  wv 5 7 ++
  rv 7 10 ++
  rv 6 9 ++
  wv 4 8 ++
  rv 13 26 ++
  rv 13 25 ++
  rv 12 24 ++
  rv 12 23 ++
  rv 11 22 ++
  rv 11 21 ++
  rv 10 20 ++
  rv 10 19 ++
  rv 9 18 ++
  rv 9 17 ++
  rv 8 16 ++
  rv 8 15 ++
  rv 7 14 ++
  rv 7 13 ++
  rv 6 12 ++
  rv 6 11 ++
  rv 5 10 ++
  rv 5 9 ++
  rv 4 8 ++
  rv 4 7 ++
  rv 3 6 ++
  rv 3 5 ++
  rv 2 4 ++
  wv 1 3

theorem run2 : runStd sol2 (startP 2) = some (goalP 2) := by decide +kernel
theorem len2 : sol2.length = 2 := by decide +kernel
theorem run3 : runStd sol3 (startP 3) = some (goalP 3) := by decide +kernel
theorem len3 : sol3.length = 5 := by decide +kernel
theorem run4 : runStd sol4 (startP 4) = some (goalP 4) := by decide +kernel
theorem len4 : sol4.length = 10 := by decide +kernel
theorem run5 : runStd sol5 (startP 5) = some (goalP 5) := by decide +kernel
theorem len5 : sol5.length = 15 := by decide +kernel
theorem run6 : runStd sol6 (startP 6) = some (goalP 6) := by decide +kernel
theorem len6 : sol6.length = 23 := by decide +kernel
theorem run7 : runStd sol7 (startP 7) = some (goalP 7) := by decide +kernel
theorem len7 : sol7.length = 31 := by decide +kernel
theorem run8 : runStd sol8 (startP 8) = some (goalP 8) := by decide +kernel
theorem len8 : sol8.length = 40 := by decide +kernel
theorem run9 : runStd sol9 (startP 9) = some (goalP 9) := by decide +kernel
theorem len9 : sol9.length = 51 := by decide +kernel
theorem run10 : runStd sol10 (startP 10) = some (goalP 10) := by decide +kernel
theorem len10 : sol10.length = 64 := by decide +kernel
theorem run11 : runStd sol11 (startP 11) = some (goalP 11) := by decide +kernel
theorem len11 : sol11.length = 77 := by decide +kernel
theorem run12 : runStd sol12 (startP 12) = some (goalP 12) := by decide +kernel
theorem len12 : sol12.length = 92 := by decide +kernel
theorem run13 : runStd sol13 (startP 13) = some (goalP 13) := by decide +kernel
theorem len13 : sol13.length = 109 := by decide +kernel
theorem run14 : runStd sol14 (startP 14) = some (goalP 14) := by decide +kernel
theorem len14 : sol14.length = 126 := by decide +kernel
theorem run15 : runStd sol15 (startP 15) = some (goalP 15) := by decide +kernel
theorem len15 : sol15.length = 145 := by decide +kernel
theorem run16 : runStd sol16 (startP 16) = some (goalP 16) := by decide +kernel
theorem len16 : sol16.length = 166 := by decide +kernel
theorem run17 : runStd sol17 (startP 17) = some (goalP 17) := by decide +kernel
theorem len17 : sol17.length = 187 := by decide +kernel
theorem run18 : runStd sol18 (startP 18) = some (goalP 18) := by decide +kernel
theorem len18 : sol18.length = 210 := by decide +kernel
theorem run19 : runStd sol19 (startP 19) = some (goalP 19) := by decide +kernel
theorem len19 : sol19.length = 235 := by decide +kernel
theorem run20 : runStd sol20 (startP 20) = some (goalP 20) := by decide +kernel
theorem len20 : sol20.length = 260 := by decide +kernel
theorem run21 : runStd sol21 (startP 21) = some (goalP 21) := by decide +kernel
theorem len21 : sol21.length = 287 := by decide +kernel
theorem run22 : runStd sol22 (startP 22) = some (goalP 22) := by decide +kernel
theorem len22 : sol22.length = 316 := by decide +kernel
theorem run23 : runStd sol23 (startP 23) = some (goalP 23) := by decide +kernel
theorem len23 : sol23.length = 345 := by decide +kernel
theorem run25 : runStd sol25 (startP 25) = some (goalP 25) := by decide +kernel
theorem len25 : sol25.length = 409 := by decide +kernel
theorem run27 : runStd sol27 (startP 27) = some (goalP 27) := by decide +kernel
theorem len27 : sol27.length = 477 := by decide +kernel

end Strehler2026
namespace Strehler2026

/-! ### The construction `H` of Definition 10 for `n = 2^m + 1`, `m ≥ 2` -/

/-- The waves `(a, b)` of `H` (each is `W(a ← b)`), in order (A), (B), (C), (D). -/
def hWaves (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ m + 1 - 3)).map (fun t => ((t + 3) / 2, t + 2)) ++ [(1, 2 ^ m)] ++
  (List.range (2 ^ (m - 1) / 2 - 1)).map (fun i => (2 + i, 2 ^ (m - 1) - 1 - i)) ++
  (List.range (m - 2)).flatMap (fun e =>
    (List.range (2 ^ (m - 2 - e) / 2)).map
      (fun i => (2 ^ (m - 1) - 2 ^ (m - 2 - e) + 1 + i, 2 ^ (m - 1) - i))) ++
  [(2 ^ (m - 1) + 1, 2 ^ m + 1)]

/-- `H`, the middle move at the boundary `N | N+1`, then `H` reversed (Lemma 9). -/
def hSol (m : ℕ) : List ℕ :=
  (hWaves m).flatMap (fun ab => wv ab.1 ab.2) ++ [2 ^ (m - 1) - 1] ++
    ((hWaves m).flatMap (fun ab => wv ab.1 ab.2)).reverse

theorem runH2 : runStd (hSol 2) (startP 5) = some (goalP 5) := by decide +kernel
theorem runH3 : runStd (hSol 3) (startP 9) = some (goalP 9) := by decide +kernel
theorem runH4 : runStd (hSol 4) (startP 17) = some (goalP 17) := by decide +kernel
theorem runH5 : runStd (hSol 5) (startP 33) = some (goalP 33) := by decide +kernel
theorem lenH5 : (hSol 5).length = 715 := by decide +kernel
theorem runH6 : runStd (hSol 6) (startP 65) = some (goalP 65) := by decide +kernel
theorem lenH6 : (hSol 6).length = 2795 := by decide +kernel

end Strehler2026
namespace Strehler2026

theorem a2 : a 2 = 2 := by
  rw [a_eq_of_run 2 (by norm_num) sol2 run2 (by rw [len2]; norm_num), len2]
theorem a3 : a 3 = 5 := by
  rw [a_eq_of_run 3 (by norm_num) sol3 run3 (by rw [len3]; norm_num), len3]
theorem a4 : a 4 = 10 := by
  rw [a_eq_of_run 4 (by norm_num) sol4 run4 (by rw [len4]; norm_num), len4]
theorem a5 : a 5 = 15 := by
  rw [a_eq_of_run 5 (by norm_num) sol5 run5 (by rw [len5]; norm_num), len5]
theorem a7 : a 7 = 31 := by
  rw [a_eq_of_run 7 (by norm_num) sol7 run7 (by rw [len7]; norm_num), len7]
theorem a8 : a 8 = 40 := by
  rw [a_eq_of_run 8 (by norm_num) sol8 run8 (by rw [len8]; norm_num), len8]
theorem a9 : a 9 = 51 := by
  rw [a_eq_of_run 9 (by norm_num) sol9 run9 (by rw [len9]; norm_num), len9]
theorem a10 : a 10 = 64 := by
  rw [a_eq_of_run 10 (by norm_num) sol10 run10 (by rw [len10]; norm_num), len10]
theorem a11 : a 11 = 77 := by
  rw [a_eq_of_run 11 (by norm_num) sol11 run11 (by rw [len11]; norm_num), len11]
theorem a12 : a 12 = 92 := by
  rw [a_eq_of_run 12 (by norm_num) sol12 run12 (by rw [len12]; norm_num), len12]
theorem a13 : a 13 = 109 := by
  rw [a_eq_of_run 13 (by norm_num) sol13 run13 (by rw [len13]; norm_num), len13]
theorem a14 : a 14 = 126 := by
  rw [a_eq_of_run 14 (by norm_num) sol14 run14 (by rw [len14]; norm_num), len14]
theorem a15 : a 15 = 145 := by
  rw [a_eq_of_run 15 (by norm_num) sol15 run15 (by rw [len15]; norm_num), len15]
theorem a16 : a 16 = 166 := by
  rw [a_eq_of_run 16 (by norm_num) sol16 run16 (by rw [len16]; norm_num), len16]
theorem a17 : a 17 = 187 := by
  rw [a_eq_of_run 17 (by norm_num) sol17 run17 (by rw [len17]; norm_num), len17]
theorem a18 : a 18 = 210 := by
  rw [a_eq_of_run 18 (by norm_num) sol18 run18 (by rw [len18]; norm_num), len18]
theorem a19 : a 19 = 235 := by
  rw [a_eq_of_run 19 (by norm_num) sol19 run19 (by rw [len19]; norm_num), len19]
theorem a20 : a 20 = 260 := by
  rw [a_eq_of_run 20 (by norm_num) sol20 run20 (by rw [len20]; norm_num), len20]
theorem a21 : a 21 = 287 := by
  rw [a_eq_of_run 21 (by norm_num) sol21 run21 (by rw [len21]; norm_num), len21]
theorem a22 : a 22 = 316 := by
  rw [a_eq_of_run 22 (by norm_num) sol22 run22 (by rw [len22]; norm_num), len22]
theorem a23 : a 23 = 345 := by
  rw [a_eq_of_run 23 (by norm_num) sol23 run23 (by rw [len23]; norm_num), len23]
theorem a25 : a 25 = 409 := by
  rw [a_eq_of_run 25 (by norm_num) sol25 run25 (by rw [len25]; norm_num), len25]
theorem a27 : a 27 = 477 := by
  rw [a_eq_of_run 27 (by norm_num) sol27 run27 (by rw [len27]; norm_num), len27]

end Strehler2026
namespace Strehler2026

/-! ### Potential values, σ, and time reversal -/

theorem psi_start_goal (n : ℕ) :
    Psi (start n) = n * ((n : ℚ) - 1) ∧ Psi (goal n) = -(n * ((n : ℚ) - 1)) := by
  unfold Psi
  rw [sumSgn_start, sumSgn_goal]
  push_cast
  constructor <;> ring

theorem map_pair (f : ℕ → ℕ) (a b : ℕ) :
    Multiset.map f ({a, b} : Multiset ℕ) = {f a, f b} := by
  simp

theorem sigma_start_goal (n : ℕ) : sigma n (start n) = goal n ∧ sigma n (goal n) = start n := by
  constructor
  · simp only [sigma, start, goal, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [Function.comp_apply, map_pair, show n + 1 - (n - i) = i + 1 by omega]
  · simp only [sigma, start, goal, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [Function.comp_apply, map_pair, show n + 1 - (i + 1) = n - i by omega]

/-- All cards of a position lie in `1, …, n`. -/
def Bounded (n : ℕ) (p : Position) : Prop := ∀ A ∈ p, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n

theorem sigma_append (n : ℕ) (p q : Position) : sigma n (p ++ q) = sigma n p ++ sigma n q := by
  simp [sigma]

theorem mono_step_reverse (n j : ℕ) (p q : Position) (hb : Bounded n p)
    (h : IsMonoStdMoveAt j p q) : IsStdMoveAt j (sigma n q) (sigma n p) ∧ Bounded n q := by
  obtain ⟨pre, post, l, hh, l', h', hj, hlh, hlh', hlt, hll, hhh, rfl, rfl⟩ := h
  have bl := hb {l, hh} (by simp) l (by simp)
  have bh := hb {l, hh} (by simp) hh (by simp)
  have bl' := hb {l', h'} (by simp) l' (by simp)
  have bh' := hb {l', h'} (by simp) h' (by simp)
  refine ⟨⟨sigma n pre, sigma n post, n + 1 - l, n + 1 - l', n + 1 - hh, n + 1 - h',
    by simp [sigma, hj], by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
  · simp only [sigma, List.map_append, List.map_cons, map_pair]
    rw [Multiset.pair_comm (n + 1 - l'), Multiset.pair_comm (n + 1 - h')]
  · simp only [sigma, List.map_append, List.map_cons, map_pair]
    rw [Multiset.pair_comm (n + 1 - l), Multiset.pair_comm (n + 1 - l')]
  · intro A hA v hv
    simp only [List.mem_append, List.mem_cons] at hA
    rcases hA with hA | rfl | rfl | hA
    · exact hb A (by simp [hA]) v hv
    · simp at hv; rcases hv with rfl | rfl <;> omega
    · simp at hv; rcases hv with rfl | rfl <;> omega
    · exact hb A (by simp [hA]) v hv

theorem stdRun_append {js : List ℕ} {p q : Position} (h1 : StdRun js p q) :
    ∀ {j : ℕ} {r : Position}, IsStdMoveAt j q r → StdRun (js ++ [j]) p r := by
  induction h1 with
  | nil p => intro j r h; exact StdRun.cons h (StdRun.nil r)
  | cons hm _ ih => intro j r h; exact StdRun.cons hm (ih h)

/-- Lemma 9 (time reversal), for standard moves as in its proof (`ℓ' ≤ ℓ`, `h' ≤ h`):
the reversed boundary sequence leads from `σ(T)` to `σ(S)`. -/
theorem time_reversal (n : ℕ) (js : List ℕ) (S T : Position) (hb : Bounded n S)
    (h : MonoStdRun js S T) : StdRun js.reverse (sigma n T) (sigma n S) := by
  induction h with
  | nil p => exact StdRun.nil _
  | @cons j js p q r hm _ ih =>
    obtain ⟨h1, h2⟩ := mono_step_reverse n j p q hb hm
    rw [List.reverse_cons]
    exact stdRun_append (ih h2) h1

theorem pair_eq_pair (a b c d : ℕ) :
    ({a, b} : Multiset ℕ) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro e
    have ha : a ∈ ({c, d} : Multiset ℕ) := e ▸ by simp
    simp at ha
    rcases ha with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at e
      exact e
    · right; refine ⟨rfl, ?_⟩
      rw [Multiset.pair_comm c a] at e
      simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at e
      exact e
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm _ _

theorem pair_eq_pair' (a b c d : ℕ) :
    a ::ₘ ({b} : Multiset ℕ) = c ::ₘ {d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  pair_eq_pair a b c d

/-- Lemma 9 as literally stated (any standard moves) is false: a counterexample with
`n = 3`, `S = [2,3],[1,2],[1,3]` and one standard move at the boundary `2 | 3`. -/
theorem time_reversal_literal_false :
    ¬ ∀ (n : ℕ) (js : List ℕ) (S T : Position), Bounded n S → StdRun js S T →
      StdRun js.reverse (sigma n T) (sigma n S) := by
  intro H
  have hrun : StdRun [1] [{2, 3}, {1, 2}, {1, 3}] [{2, 3}, {1, 1}, {3, 2}] :=
    StdRun.cons ⟨[{2, 3}], [], 1, 2, 1, 3, rfl, by norm_num, by norm_num, by norm_num, rfl, rfl⟩
      (StdRun.nil _)
  have hb : Bounded 3 [{2, 3}, {1, 2}, {1, 3}] := by
    intro A hA v hv
    simp at hA
    rcases hA with rfl | rfl | rfl <;> simp at hv <;> omega
  have h := H 3 [1] _ _ hb hrun
  simp only [List.reverse_singleton] at h
  cases h with
  | cons hm hr =>
    cases hr
    obtain ⟨pre, post, l, hh, l', h', hj, hlh, hlh', hlt, hp, hq⟩ := hm
    rcases pre with _ | ⟨A0, _ | ⟨A1, pre⟩⟩
    · simp at hj
    · simp only [sigma, List.map_cons, List.map_nil, map_pair, List.cons_append,
        List.nil_append, List.cons.injEq] at hp hq
      obtain ⟨-, e1, e2, -⟩ := hp
      obtain ⟨-, e3, e4, -⟩ := hq
      norm_num at e1 e2 e3 e4
      rw [pair_eq_pair'] at e1 e2 e3 e4
      omega
    · simp at hj

/-- Lower bound for `a n` itself, for any `n ≥ 2` that is solvable at all. -/
theorem lower_bound_a (n : ℕ) (hn : 2 ≤ n) (hs : ∃ k, ReachIn k (start n) (goal n)) :
    n * (2 * n - 1) ≤ 3 * a n :=
  lower_bound n (a n) hn (Nat.sInf_mem hs)

theorem a6_le : a 6 ≤ 23 := by
  have := le_of_run 6 sol6 run6
  rwa [len6] at this

theorem theorem_12_instances_arch : a 33 = 715 ∧ a 65 = 2795 := by
  constructor
  · rw [a_eq_of_run 33 (by norm_num) (hSol 5) runH5 (by rw [lenH5]; norm_num), lenH5]
  · rw [a_eq_of_run 65 (by norm_num) (hSol 6) runH6 (by rw [lenH6]; norm_num), lenH6]

end Strehler2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open Strehler2026 in
theorem solution : a 33 = 715 ∧ a 65 = 2795 := by
  apply Strehler2026.theorem_12_instances_arch <;> assumption
