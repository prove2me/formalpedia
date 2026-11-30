-- Prove2me | solution 1 for ArcKayles192.PSPACE.QBFH.qbfOf_holds_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:24:44.732515+00:00
-- url     : https://prove2.me/submissions/e9a1101f-3866-44b2-9b06-a216ac149e97

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

section
namespace ArcKayles192.PSPACE.QBFH.SemCore
open MDPComplexity.PartiallyObserved

variable {n m : ℕ} (φ : QBF n m)

def H (k : ℕ) (y : ℕ → Bool) : Prop := φ.holdsFrom k (fun j => y j.val)

theorem H_lt (k : ℕ) (y : ℕ → Bool) (hk : k < n) :
    H φ k y ↔ (if φ.q ⟨k, hk⟩ then ∃ b : Bool, H φ (k + 1) (Function.update y k b)
      else ∀ b : Bool, H φ (k + 1) (Function.update y k b)) := by
  unfold H
  rw [QBF.holdsFrom]
  rw [dif_pos hk]
  have hfun : ∀ b : Bool, (Function.update (fun j : Fin n => y j.val) ⟨k, hk⟩ b) =
      (fun j : Fin n => Function.update y k b j.val) := by
    intro b; funext j
    by_cases hj : j.val = k
    · have : j = ⟨k, hk⟩ := Fin.ext hj
      subst this; simp
    · have : j ≠ ⟨k, hk⟩ := fun h => hj (by rw [h])
      simp [Function.update, hj, this]
  split_ifs <;> simp only [hfun]

theorem H_end (y : ℕ → Bool) : H φ n y ↔ φ.Sat (fun j => y j.val) := by
  unfold H
  rw [QBF.holdsFrom]
  simp

theorem H_congr (k : ℕ) : ∀ (y y' : ℕ → Bool), (∀ j, j < k → y j = y' j) →
    (H φ k y ↔ H φ k y') := by
  induction h : n - k generalizing k with
  | zero =>
    intro y y' hyy
    have hk : n ≤ k := by omega
    unfold H
    rw [QBF.holdsFrom, QBF.holdsFrom, dif_neg (by omega), dif_neg (by omega)]
    have : (fun j : Fin n => y j.val) = (fun j => y' j.val) := by
      funext j; exact hyy _ (by omega)
    rw [this]
  | succ d ih =>
    intro y y' hyy
    have hk : k < n := by omega
    rw [H_lt φ k y hk, H_lt φ k y' hk]
    have key : ∀ b, (H φ (k + 1) (Function.update y k b) ↔ H φ (k + 1) (Function.update y' k b)) := by
      intro b
      apply ih (k + 1) (by omega)
      intro j hj
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Function.update, hjk, hyy j (by omega)]
    split_ifs
    · exact exists_congr key
    · exact forall_congr' key

def setB (y : ℕ → Bool) (k L : ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  fun j => if k ≤ j ∧ j < k + L then w j else y j

theorem H_exists_block (L : ℕ) : ∀ (k : ℕ) (y : ℕ → Bool), k + L ≤ n →
    (∀ j (h : j < n), k ≤ j → j < k + L → φ.q ⟨j, h⟩ = true) →
    (H φ k y ↔ ∃ w : ℕ → Bool, H φ (k + L) (setB y k L w)) := by
  induction L with
  | zero =>
    intro k y _ _
    have : ∀ w, setB y k 0 w = y := by
      intro w; funext j; simp [setB]
    simp [this]
  | succ L ih =>
    intro k y hkL hq
    have hk : k < n := by omega
    rw [H_lt φ k y hk, if_pos (hq k hk le_rfl (by omega))]
    constructor
    · rintro ⟨b, hb⟩
      rw [ih (k + 1) _ (by omega) (fun j h h1 h2 => hq j h (by omega) (by omega))] at hb
      obtain ⟨w, hw⟩ := hb
      refine ⟨fun j => if j = k then b else w j, ?_⟩
      have : setB (Function.update y k b) (k + 1) L w =
          setB y k (L + 1) (fun j => if j = k then b else w j) := by
        funext j; simp only [setB, Function.update]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [hjk, dite_false, if_false]
          split_ifs <;> first | rfl | omega
      rw [show k + (L + 1) = k + 1 + L by omega, ← this]; exact hw
    · rintro ⟨w, hw⟩
      refine ⟨w k, ?_⟩
      rw [ih (k + 1) _ (by omega) (fun j h h1 h2 => hq j h (by omega) (by omega))]
      refine ⟨w, ?_⟩
      have : setB (Function.update y k (w k)) (k + 1) L w = setB y k (L + 1) w := by
        funext j; simp only [setB, Function.update]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [hjk, dite_false]
          split_ifs <;> first | rfl | omega
      rw [this, show k + 1 + L = k + (L + 1) by omega]; exact hw

theorem H_forall (k : ℕ) (y : ℕ → Bool) (hk : k < n) (hq : φ.q ⟨k, hk⟩ = false) :
    H φ k y ↔ ∀ b : Bool, H φ (k + 1) (Function.update y k b) := by
  rw [H_lt φ k y hk, if_neg (by simp [hq])]

end ArcKayles192.PSPACE.QBFH.SemCore
end

section
namespace ArcKayles192.PSPACE.QBFH.SemCore
open MDPComplexity.PartiallyObserved AMRangeAvoid.Characterization

def CSat (y : ℕ → Bool) (cls : List (List (ℕ × Bool))) : Prop :=
  ∀ c ∈ cls, ∃ l ∈ c, y l.1 = l.2

def InRange (n : ℕ) (cls : List (List (ℕ × Bool))) : Prop :=
  ∀ c ∈ cls, ∀ l ∈ c, l.1 < n

theorem sat_ofLists (n : ℕ) (q : List Bool) (cls : List (List (ℕ × Bool))) (y : ℕ → Bool)
    (hr : InRange n cls) :
    (ofLists n q cls).φ.Sat (fun j => y j.val) ↔ CSat y cls := by
  unfold QBF.Sat CSat ofLists
  simp only
  constructor
  · intro h c hc
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    obtain ⟨l, hl, hy⟩ := h i
    rw [List.mem_toFinset, List.mem_filterMap] at hl
    obtain ⟨l', hl', hf⟩ := hl
    split_ifs at hf with hlt
    · cases hf
      exact ⟨l', hi ▸ hl', hy⟩
  · intro h i
    obtain ⟨l, hl, hy⟩ := h (cls.get i) (List.get_mem _ _)
    have hlt : l.1 < n := hr _ (List.get_mem _ _) l hl
    refine ⟨(⟨l.1, hlt⟩, l.2), ?_, hy⟩
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨l, hl, by simp [hlt]⟩

theorem CSat_append (y : ℕ → Bool) (a b : List (List (ℕ × Bool))) :
    CSat y (a ++ b) ↔ CSat y a ∧ CSat y b := by
  unfold CSat; simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    exacts [h1 c hc, h2 c hc]

theorem CSat_flatMap {α : Type} (y : ℕ → Bool) (l : List α) (f : α → List (List (ℕ × Bool))) :
    CSat y (l.flatMap f) ↔ ∀ a ∈ l, CSat y (f a) := by
  unfold CSat; simp only [List.mem_flatMap]
  constructor
  · intro h a ha c hc; exact h c ⟨a, ha, hc⟩
  · rintro h c ⟨a, ha, hc⟩; exact h a ha c hc

theorem CSat_map {α : Type} (y : ℕ → Bool) (l : List α) (f : α → List (ℕ × Bool)) :
    CSat y (l.map f) ↔ ∀ a ∈ l, ∃ x ∈ f a, y x.1 = x.2 := by
  unfold CSat; simp only [List.mem_map]
  constructor
  · intro h a ha; exact h _ ⟨a, ha, rfl⟩
  · rintro h c ⟨a, ha, rfl⟩; exact h a ha

theorem InRange_append (n : ℕ) (a b : List (List (ℕ × Bool))) :
    InRange n (a ++ b) ↔ InRange n a ∧ InRange n b := by
  unfold InRange; simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    exacts [h1 c hc, h2 c hc]

theorem InRange_flatMap {α : Type} (n : ℕ) (l : List α) (f : α → List (List (ℕ × Bool))) :
    InRange n (l.flatMap f) ↔ ∀ a ∈ l, InRange n (f a) := by
  unfold InRange; simp only [List.mem_flatMap]
  constructor
  · intro h a ha c hc; exact h c ⟨a, ha, hc⟩
  · rintro h c ⟨a, ha, hc⟩; exact h a ha c hc

theorem CSat_eq (y : ℕ → Bool) (a b : ℕ) : CSat y (eqClauses a b) ↔ y a = y b := by
  simp only [CSat, eqClauses, List.forall_mem_cons, List.exists_mem_cons, List.not_mem_nil,
    false_and, exists_false, or_false, IsEmpty.forall_iff, implies_true, and_true]
  cases ha : y a <;> cases hb : y b <;> simp_all

theorem CSat_guard (y : ℕ → Bool) (g : ℕ × Bool) (a b : ℕ) :
    CSat y (guardEq g a b) ↔ (y g.1 = g.2 ∨ y a = y b) := by
  obtain ⟨g1, g2⟩ := g
  simp only [CSat, guardEq, eqClauses, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.exists_mem_cons, List.not_mem_nil, false_and, exists_false, or_false,
    IsEmpty.forall_iff, implies_true, and_true]
  cases hg : y g1 <;> cases g2 <;> cases ha : y a <;> cases hb : y b <;> simp_all

theorem InRange_eq (n a b : ℕ) (ha : a < n) (hb : b < n) : InRange n (eqClauses a b) := by
  intro c hc l hl
  simp only [eqClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> assumption

theorem InRange_guard (n a b : ℕ) (g : ℕ × Bool) (hg : g.1 < n) (ha : a < n) (hb : b < n) :
    InRange n (guardEq g a b) := by
  intro c hc l hl
  simp only [guardEq, eqClauses, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hc
  rcases hc with rfl | rfl <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption

theorem lvlBase_one (N : ℕ) : lvlBase N 1 = 2 * N := by simp [lvlBase]

theorem lvlBase_succ (N i : ℕ) (hi : 1 ≤ i) : lvlBase N (i + 1) = lvlBase N i + (3 * N + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  simp [lvlBase]; ring

theorem lvlBase_ge (N i : ℕ) : 2 * N ≤ lvlBase N i := by simp [lvlBase]

theorem lvlBase_mono (N : ℕ) {l i : ℕ} (h : l ≤ i) : lvlBase N (l + 1) ≤ lvlBase N (i + 1) := by
  simp only [lvlBase, Nat.add_sub_cancel]
  have := Nat.mul_le_mul_right (3 * N + 1) h
  omega

theorem gBase_eq (N K : ℕ) : gBase N K = lvlBase N (K + 1) := by simp [gBase, lvlBase]

theorem uVar_pos (N i j : ℕ) (hi : 1 ≤ i) : uVar N i j = lvlBase N i + N + 1 + j := by
  simp [uVar]; omega

theorem vVar_pos (N i j : ℕ) (hi : 1 ≤ i) : vVar N i j = lvlBase N i + 2 * N + 1 + j := by
  simp [vVar]; omega

theorem uVar_lt (N i j : ℕ) (hj : j < N) : uVar N i j < lvlBase N (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [uVar, lvlBase_one]; omega
  · rw [uVar_pos N i j hi, lvlBase_succ N i hi]; omega

theorem vVar_lt (N i j : ℕ) (hj : j < N) : vVar N i j < lvlBase N (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [vVar, lvlBase_one]; omega
  · rw [vVar_pos N i j hi, lvlBase_succ N i hi]; omega

theorem mod_level (N i t : ℕ) (hi : 1 ≤ i) (ht : t ≤ 3 * N) :
    (lvlBase N i + t - 2 * N) % (3 * N + 1) = t := by
  have : lvlBase N i + t - 2 * N = (i - 1) * (3 * N + 1) + t := by simp [lvlBase]; omega
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem fold_spec (x : Bits) (gs : List Gate) : ∀ acc : Bits,
    (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).length = acc.length + gs.length ∧
    (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).take acc.length = acc ∧
    ∀ t (ht : t < gs.length),
      (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc)[acc.length + t]? =
        some (gs[t].eval x ((gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).take (acc.length + t))) := by
  induction gs with
  | nil => intro acc; simp
  | cons g gs ih =>
    intro acc
    obtain ⟨h1, h2, h3⟩ := ih (acc ++ [g.eval x acc])
    simp only [List.foldl_cons]
    set r := gs.foldl (fun vs g => vs ++ [g.eval x vs]) (acc ++ [g.eval x acc])
    simp only [List.length_append, List.length_singleton] at h1 h2 h3
    refine ⟨by simp [h1]; omega, ?_, ?_⟩
    · have : r.take acc.length = (r.take (acc.length + 1)).take acc.length := by
        rw [List.take_take]; congr 1; omega
      rw [this, h2]; simp
    · intro t ht
      rcases t with _ | t
      · have e1 : r[acc.length]? = (r.take (acc.length + 1))[acc.length]? := by
          rw [List.getElem?_take]; simp
        have e2 : r.take (acc.length + 0) = acc := by
          have : r.take acc.length = (r.take (acc.length + 1)).take acc.length := by
            rw [List.take_take]; congr 1; omega
          rw [Nat.add_zero, this, h2]; simp
        rw [Nat.add_zero] at e1 ⊢
        rw [e1, h2, Nat.add_zero] at *
        simp [e2]
      · have := h3 t (by simp at ht; omega)
        rw [show acc.length + (t + 1) = acc.length + 1 + t by omega]
        simpa using this

theorem getD_take (r : Bits) (t i : ℕ) (hi : i < t) : (r.take t).getD i false = r.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]

theorem eval_take (x r : Bits) (g : Gate) (I t : ℕ) (hv : g.valid I t = true) :
    g.eval x (r.take t) = g.eval x r := by
  cases g <;> simp_all [Gate.eval, Gate.valid, getD_take]

end ArcKayles192.PSPACE.QBFH.SemCore
end

section
namespace ArcKayles192.PSPACE.QBFH.SemCore
open MDPComplexity.PartiallyObserved AMRangeAvoid.Characterization

section
variable (N : ℕ)

def Uw (i : ℕ) (y : ℕ → Bool) : Bits := (List.range N).map (fun j => y (uVar N i j))

def Vw (i : ℕ) (y : ℕ → Bool) : Bits := (List.range N).map (fun j => y (vVar N i j))

def Zw (i : ℕ) (y : ℕ → Bool) : Bits := (List.range N).map (fun j => y (zVar N i j))

def MuxW (i : ℕ) (y : ℕ → Bool) : Prop :=
  (y (bVar N i) = false → Uw N i y = Uw N (i - 1) y ∧ Vw N i y = Zw N i y) ∧
  (y (bVar N i) = true → Uw N i y = Zw N i y ∧ Vw N i y = Vw N (i - 1) y)

end

theorem range_map_eq_iff (N : ℕ) (f g : ℕ → Bool) :
    (List.range N).map f = (List.range N).map g ↔ ∀ j < N, f j = g j := by
  constructor
  · intro h j hj
    have := congrArg (fun l => l[j]?) h
    simpa [List.getElem?_map, List.getElem?_range hj] using this
  · intro h
    apply List.map_congr_left
    intro j hj; exact h j (List.mem_range.mp hj)

theorem range_map_getD (N : ℕ) (l : Bits) (hl : l.length = N) :
    (List.range N).map (fun j => l.getD j false) = l := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem len_Uw (N i : ℕ) (y : ℕ → Bool) : (Uw N i y).length = N := by simp [Uw]
theorem len_Vw (N i : ℕ) (y : ℕ → Bool) : (Vw N i y).length = N := by simp [Vw]
theorem len_Zw (N i : ℕ) (y : ℕ → Bool) : (Zw N i y).length = N := by simp [Zw]

theorem word_eq_iff (N : ℕ) (f : ℕ → Bool) (l : Bits) (hl : l.length = N) :
    (List.range N).map f = l ↔ ∀ j < N, f j = l.getD j false := by
  conv_lhs => rw [← range_map_getD N l hl]
  exact range_map_eq_iff N _ _

theorem sem_unit (N : ℕ) (X Y : Bits) (hX : X.length = N) (hY : Y.length = N) (y : ℕ → Bool) :
    CSat y (unitClauses N X Y) ↔ Uw N 0 y = X ∧ Vw N 0 y = Y := by
  unfold unitClauses Uw Vw
  rw [CSat_append, CSat_map, CSat_map, word_eq_iff N _ X hX, word_eq_iff N _ Y hY]
  simp only [List.mem_range, List.mem_singleton, exists_eq_left]

theorem sem_mux (N i : ℕ) (y : ℕ → Bool) : CSat y (muxClauses N i) ↔ MuxW N i y := by
  unfold muxClauses MuxW Uw Vw Zw
  rw [CSat_flatMap]
  simp only [CSat_append, CSat_guard, List.mem_range, range_map_eq_iff]
  cases hb : y (bVar N i) <;> simp [forall_and]

theorem InRange_unit (N n : ℕ) (X Y : Bits) (hn : 2 * N ≤ n) : InRange n (unitClauses N X Y) := by
  intro c hc l hl
  simp only [unitClauses, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
  · simp only [List.mem_singleton] at hl; subst hl; simp [uVar, vVar]; omega

theorem InRange_mux (N n i : ℕ) (hi : 1 ≤ i) (hn : lvlBase N (i + 1) ≤ n) :
    InRange n (muxClauses N i) := by
  unfold muxClauses
  rw [InRange_flatMap]
  intro j hj
  rw [List.mem_range] at hj
  have hb : bVar N i < n := by
    have := lvlBase_succ N i hi; simp only [bVar]; omega
  have hz : zVar N i j < n := by
    have := lvlBase_succ N i hi; simp only [zVar]; omega
  have hu : uVar N i j < n := lt_of_lt_of_le (uVar_lt N i j hj) hn
  have hv : vVar N i j < n := lt_of_lt_of_le (vVar_lt N i j hj) hn
  have hmono : lvlBase N (i - 1 + 1) ≤ lvlBase N (i + 1) := lvlBase_mono N (by omega)
  have hu' : uVar N (i - 1) j < n := lt_of_lt_of_le (uVar_lt N (i - 1) j hj) (hmono.trans hn)
  have hv' : vVar N (i - 1) j < n := lt_of_lt_of_le (vVar_lt N (i - 1) j hj) (hmono.trans hn)
  simp only [InRange_append]
  exact ⟨⟨⟨InRange_guard _ _ _ _ hb hu hu', InRange_guard _ _ _ _ hb hv hz⟩,
    InRange_guard _ _ _ _ hb hu hz⟩, InRange_guard _ _ _ _ hb hv hv'⟩

def gval (N K gb : ℕ) (y : ℕ → Bool) : Gate → Bool
  | .const b => b
  | .input i => y (uVar N K i)
  | .neg i => !(y (gb + i))
  | .conj i j => y (gb + i) && y (gb + j)
  | .disj i j => y (gb + i) || y (gb + j)

theorem sem_gate (N K gb : ℕ) (y : ℕ → Bool) (g : Gate) (t : ℕ) :
    CSat y (gateClauses N K gb (g, t)) ↔ y (gb + t) = gval N K gb y g := by
  cases g with
  | input i => exact CSat_eq y _ _
  | const b =>
    simp only [gateClauses, gval, CSat, List.forall_mem_cons, List.exists_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    simp
  | neg i =>
    simp only [gateClauses, gval, CSat, List.forall_mem_cons, List.exists_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    cases h1 : y (gb + t) <;> cases h2 : y (gb + i) <;> simp_all
  | conj i j =>
    simp only [gateClauses, gval, CSat, List.forall_mem_cons, List.exists_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    cases h1 : y (gb + t) <;> cases h2 : y (gb + i) <;> cases h3 : y (gb + j) <;> simp_all
  | disj i j =>
    simp only [gateClauses, gval, CSat, List.forall_mem_cons, List.exists_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    cases h1 : y (gb + t) <;> cases h2 : y (gb + i) <;> cases h3 : y (gb + j) <;> simp_all

theorem sem_gates (N K gb : ℕ) (y : ℕ → Bool) (gs : List Gate) :
    CSat y (gs.zipIdx.flatMap (gateClauses N K gb)) ↔
      ∀ t (ht : t < gs.length), y (gb + t) = gval N K gb y gs[t] := by
  rw [CSat_flatMap]
  constructor
  · intro h t ht
    have hm : (gs[t], t) ∈ gs.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?]; simp [ht]
    exact (sem_gate N K gb y _ _).mp (h _ hm)
  · rintro h ⟨g, t⟩ hp
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
    obtain ⟨ht, rfl⟩ := hp
    exact (sem_gate N K gb y _ _).mpr (h t ht)

theorem sem_outs (N K gb : ℕ) (y : ℕ → Bool) (outs : List ℕ) :
    CSat y (outClauses N K gb outs) ↔
      ∀ j (hj : j < outs.length), y (vVar N K j) = y (gb + outs[j]) := by
  unfold outClauses
  rw [CSat_flatMap]
  constructor
  · intro h j hj
    have hm : (outs[j], j) ∈ outs.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?]; simp [hj]
    exact (CSat_eq y _ _).mp (h _ hm)
  · rintro h ⟨o, j⟩ hp
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
    obtain ⟨hj, rfl⟩ := hp
    exact (CSat_eq y _ _).mpr (h j hj)

theorem InRange_gates (N K gb n : ℕ) (C : Circuit) (hv : C.valid = true) (hin : C.inputs = N)
    (hu : ∀ i < N, uVar N K i < n) (hn : gb + C.gates.length ≤ n) :
    InRange n (C.gates.zipIdx.flatMap (gateClauses N K gb)) := by
  rw [InRange_flatMap]
  rintro ⟨g, t⟩ hp
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨ht, hg⟩ := hp
  have hvg : g.valid C.inputs t = true := by
    unfold Circuit.valid at hv
    rw [Bool.and_eq_true, List.all_eq_true] at hv
    have := hv.1 (g, t) (by rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]; exact ⟨ht, hg⟩)
    simpa using this
  rw [hin] at hvg
  intro c hc l hl
  cases g <;> simp only [Gate.valid, decide_eq_true_eq] at hvg <;>
    simp only [gateClauses, eqClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc <;>
    (rcases hc with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
      (rcases hl with rfl | rfl | rfl <;> simp <;> first | omega | exact hu _ hvg))

theorem InRange_outs (N K gb n : ℕ) (C : Circuit) (hv : C.valid = true) (hout : C.outputs.length = N)
    (hvv : ∀ j < N, vVar N K j < n) (hn : gb + C.gates.length ≤ n) :
    InRange n (outClauses N K gb C.outputs) := by
  unfold outClauses
  rw [InRange_flatMap]
  rintro ⟨o, j⟩ hp
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hj, ho⟩ := hp
  have hoG : o < C.gates.length := by
    unfold Circuit.valid at hv
    rw [Bool.and_eq_true, List.all_eq_true] at hv
    have := hv.2
    rw [List.all_eq_true] at this
    have h2 := this o (by rw [← ho]; exact List.getElem_mem _)
    simpa using h2
  exact InRange_eq _ _ _ (hvv j (by omega)) (by omega)

end ArcKayles192.PSPACE.QBFH.SemCore
end

section
namespace ArcKayles192.PSPACE.QBFH.SemCore
open MDPComplexity.PartiallyObserved AMRangeAvoid.Characterization

theorem setB_lt (y : ℕ → Bool) (k L : ℕ) (w : ℕ → Bool) (v : ℕ) (hv : v < k) :
    setB y k L w v = y v := by
  simp [setB]; omega

theorem setB_in (y : ℕ → Bool) (k L : ℕ) (w : ℕ → Bool) (t : ℕ) (ht : t < L) :
    setB y k L w (k + t) = w (k + t) := by
  simp [setB]; omega

theorem getD_Uw (N K : ℕ) (y : ℕ → Bool) (i : ℕ) (hi : i < N) :
    (Uw N K y).getD i false = y (uVar N K i) := by
  simp [Uw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

theorem circuit_eval_eq (C : Circuit) (x : Bits) :
    C.eval x = C.outputs.map (fun j =>
      (C.gates.foldl (fun vs g => vs ++ [g.eval x vs]) []).getD j false) := rfl

theorem tseitin (N K gb : ℕ) (C : Circuit) (hv : C.valid = true) (hin : C.inputs = N)
    (hout : C.outputs.length = N) (y : ℕ → Bool)
    (hlow : ∀ i < N, uVar N K i < gb) (hlowv : ∀ j < N, vVar N K j < gb) :
    (∃ w, CSat (setB y gb C.gates.length w) (C.gates.zipIdx.flatMap (gateClauses N K gb)) ∧
      CSat (setB y gb C.gates.length w) (outClauses N K gb C.outputs)) ↔
      Vw N K y = C.eval (Uw N K y) := by
  set G := C.gates.length with hG
  set x := Uw N K y with hx
  set r := C.gates.foldl (fun vs g => vs ++ [g.eval x vs]) [] with hr
  have hvg : ∀ t (ht : t < G), C.gates[t].valid N t = true := by
    intro t ht
    unfold Circuit.valid at hv
    rw [Bool.and_eq_true, List.all_eq_true] at hv
    have := hv.1 (C.gates[t], t) (by rw [List.mk_mem_zipIdx_iff_getElem?]; simp [ht])
    rw [← hin]; simpa using this
  have hvo : ∀ j (hj : j < C.outputs.length), C.outputs[j] < G := by
    intro j hj
    unfold Circuit.valid at hv
    rw [Bool.and_eq_true, List.all_eq_true] at hv
    have h2 := hv.2
    rw [List.all_eq_true] at h2
    simpa using h2 _ (List.getElem_mem hj)
  obtain ⟨hrlen, -, hrspec⟩ := fold_spec x C.gates []
  simp only [List.length_nil, Nat.zero_add] at hrlen hrspec
  rw [← hr] at hrlen hrspec
  have hrv : ∀ t (ht : t < G), r.getD t false = C.gates[t].eval x r := by
    intro t ht
    rw [List.getD_eq_getElem?_getD, hrspec t ht, eval_take x r _ N t (hvg t ht)]
    rfl

  have hgval : ∀ (y' : ℕ → Bool) t (ht : t < G), (∀ i < N, y' (uVar N K i) = y (uVar N K i)) →
      (∀ i < t, y' (gb + i) = r.getD i false) → gval N K gb y' C.gates[t] = r.getD t false := by
    intro y' t ht hU hpre
    rw [hrv t ht]
    have hv1 := hvg t ht
    generalize C.gates[t] = g at hv1 ⊢
    cases g <;> simp only [Gate.valid, decide_eq_true_eq] at hv1 <;>
      simp only [gval, Gate.eval]
    · rw [hU _ hv1, hx, getD_Uw N K y _ hv1]
    · rw [hpre _ hv1]
    · rw [hpre _ hv1.1, hpre _ hv1.2]
    · rw [hpre _ hv1.1, hpre _ hv1.2]
  have hevalD : ∀ j (hj : j < N), (C.eval x).getD j false = r.getD C.outputs[j] false := by
    intro j hj
    rw [circuit_eval_eq, ← hr]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hout ▸ hj)]
  have hevlen : (C.eval x).length = N := by rw [circuit_eval_eq]; simp [hout]
  have hVw : Vw N K y = C.eval x ↔ ∀ j (hj : j < N), y (vVar N K j) = r.getD C.outputs[j] false := by
    unfold Vw
    rw [word_eq_iff N _ _ hevlen]
    exact forall₂_congr fun j hj => by rw [hevalD j hj]
  rw [hVw]
  constructor
  · rintro ⟨w, hg, ho⟩
    rw [sem_gates] at hg
    rw [sem_outs] at ho
    set y' := setB y gb G w
    have hU : ∀ i < N, y' (uVar N K i) = y (uVar N K i) := fun i hi => setB_lt _ _ _ _ _ (hlow i hi)
    have hall : ∀ t (ht : t < G), y' (gb + t) = r.getD t false := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rw [hg t ht]
        exact hgval y' t ht hU (fun i hi => ih i hi (by omega))
    intro j hj
    have := ho j (by omega)
    rw [hall _ (hvo j (by omega))] at this
    rw [← this]
    exact (setB_lt _ _ _ _ _ (hlowv j hj)).symm
  · intro hV
    refine ⟨fun v => r.getD (v - gb) false, ?_, ?_⟩
    · rw [sem_gates]
      intro t ht
      have hin' : ∀ i < G, setB y gb G (fun v => r.getD (v - gb) false) (gb + i) = r.getD i false := by
        intro i hi; rw [setB_in _ _ _ _ _ hi]; simp
      rw [hin' t ht]
      exact (hgval _ t ht (fun i hi => setB_lt _ _ _ _ _ (hlow i hi))
        (fun i hi => hin' i (by omega))).symm
    · rw [sem_outs]
      intro j hj
      rw [setB_lt _ _ _ _ _ (hlowv j (by omega)), setB_in _ _ _ _ _ (hvo j hj)]
      simp only [Nat.add_sub_cancel_left]
      exact hV j (by omega)

end ArcKayles192.PSPACE.QBFH.SemCore
end

section
namespace ArcKayles192.PSPACE.QBFH.SemCore
open MDPComplexity.PartiallyObserved AMRangeAvoid.Characterization

theorem Uw_congr (N i : ℕ) (y y' : ℕ → Bool) (h : ∀ v < lvlBase N (i + 1), y v = y' v) :
    Uw N i y = Uw N i y' := by
  unfold Uw; rw [range_map_eq_iff]; intro j hj; exact h _ (uVar_lt N i j hj)

theorem Vw_congr (N i : ℕ) (y y' : ℕ → Bool) (h : ∀ v < lvlBase N (i + 1), y v = y' v) :
    Vw N i y = Vw N i y' := by
  unfold Vw; rw [range_map_eq_iff]; intro j hj; exact h _ (vVar_lt N i j hj)

theorem Zw_congr (N i : ℕ) (hi : 1 ≤ i) (y y' : ℕ → Bool) (h : ∀ v < lvlBase N (i + 1), y v = y' v) :
    Zw N i y = Zw N i y' := by
  unfold Zw; rw [range_map_eq_iff]; intro j hj
  exact h _ (by have := lvlBase_succ N i hi; simp only [zVar]; omega)

theorem MuxW_congr (N l : ℕ) (hl : 1 ≤ l) (y y' : ℕ → Bool) (h : ∀ v < lvlBase N (l + 1), y v = y' v) :
    MuxW N l y ↔ MuxW N l y' := by
  have hmono : lvlBase N (l - 1 + 1) ≤ lvlBase N (l + 1) := lvlBase_mono N (by omega)
  have hb : y (bVar N l) = y' (bVar N l) := h _ (by have := lvlBase_succ N l hl; simp only [bVar]; omega)
  unfold MuxW
  rw [hb, Uw_congr N l y y' h, Vw_congr N l y y' h, Zw_congr N l hl y y' h,
    Uw_congr N (l - 1) y y' (fun v hv => h v (by omega)),
    Vw_congr N (l - 1) y y' (fun v hv => h v (by omega))]

theorem iterate_len (C : Circuit) (N : ℕ) (hout : C.outputs.length = N) (m : ℕ) (hm : 1 ≤ m)
    (a : Bits) : (C.eval^[m] a).length = N := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  simp [Circuit.eval, hout]

theorem level_logic {α β : Type} (N : ℕ) (zOf : α → Bits) (uOf vOf : β → Bits)
    (hzs : ∀ z : Bits, z.length = N → ∃ a, zOf a = z)
    (huvs : ∀ u v : Bits, u.length = N → v.length = N → ∃ c, uOf c = u ∧ vOf c = v)
    (U V : Bits) (hU : U.length = N) (hV : V.length = N) (F : Bits → Bits)
    (hF : ∀ a, (F a).length = N) :
    (∃ a, ∀ b : Bool, ∃ c, (b = false → uOf c = U ∧ vOf c = zOf a) ∧
      (b = true → uOf c = zOf a ∧ vOf c = V) ∧ vOf c = F (uOf c)) ↔ V = F (F U) := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨c, h1, -, h3⟩ := h false
    obtain ⟨c', -, h2', h3'⟩ := h true
    obtain ⟨hu, hv⟩ := h1 rfl
    obtain ⟨hu', hv'⟩ := h2' rfl
    rw [← hv', h3', hu', ← hv, h3, hu]
  · intro hVF
    obtain ⟨a, ha⟩ := hzs (F U) (hF U)
    refine ⟨a, fun b => ?_⟩
    cases b
    · obtain ⟨c, hcu, hcv⟩ := huvs U (F U) hU (hF U)
      exact ⟨c, fun _ => ⟨hcu, by rw [hcv, ha]⟩, fun h => absurd h (by decide), by rw [hcv, hcu]⟩
    · obtain ⟨c, hcu, hcv⟩ := huvs (F U) V (hF U) hV
      exact ⟨c, fun h => absurd h (by decide), fun _ => ⟨by rw [hcu, ha], hcv⟩, by rw [hcv, hcu, hVF]⟩

def Y3 (N lb : ℕ) (y wz : ℕ → Bool) (b : Bool) (wuv : ℕ → Bool) : ℕ → Bool :=
  setB (Function.update (setB y lb N wz) (lb + N) b) (lb + N + 1) (2 * N) wuv

theorem Y3_lt (N lb : ℕ) (y wz : ℕ → Bool) (b : Bool) (wuv : ℕ → Bool) (v : ℕ) (hv : v < lb) :
    Y3 N lb y wz b wuv v = y v := by
  simp only [Y3, setB, Function.update]
  split_ifs <;> first | rfl | omega | (subst_vars; omega)

theorem Y3_z (N lb : ℕ) (y wz : ℕ → Bool) (b : Bool) (wuv : ℕ → Bool) (j : ℕ) (hj : j < N) :
    Y3 N lb y wz b wuv (lb + j) = wz (lb + j) := by
  simp only [Y3, setB, Function.update]
  split_ifs <;> first | rfl | omega | (subst_vars; omega)

theorem Y3_b (N lb : ℕ) (y wz : ℕ → Bool) (b : Bool) (wuv : ℕ → Bool) :
    Y3 N lb y wz b wuv (lb + N) = b := by
  simp only [Y3, setB, Function.update]
  split_ifs <;> first | rfl | omega | (subst_vars; omega) | simp_all

theorem Y3_uv (N lb : ℕ) (y wz : ℕ → Bool) (b : Bool) (wuv : ℕ → Bool) (j : ℕ) (hj : j < 2 * N) :
    Y3 N lb y wz b wuv (lb + N + 1 + j) = wuv (lb + N + 1 + j) := by
  simp only [Y3, setB, Function.update]
  split_ifs <;> first | rfl | omega | (subst_vars; omega)

end ArcKayles192.PSPACE.QBFH.SemCore
end

section
namespace ArcKayles192.PSPACE.QBFH
open AMRangeAvoid.Characterization MDPComplexity.PartiallyObserved

namespace SemCore

section
variable (N K : ℕ) (C : Circuit) (X Y : List Bool)

def allCls : List (List (ℕ × Bool)) :=
  unitClauses N X Y ++ (List.range K).flatMap (fun i => muxClauses N (i + 1)) ++
    C.gates.zipIdx.flatMap (gateClauses N K (gBase N K)) ++
    outClauses N K (gBase N K) C.outputs

theorem q_eq (j : ℕ) (hj : j < (qbfOf N K C X Y).n) :
    (qbfOf N K C X Y).φ.q ⟨j, hj⟩ =
      !(decide (2 * N ≤ j ∧ j < gBase N K ∧ (j - 2 * N) % (3 * N + 1) = N)) := by
  have hj' : j < nVars N K C.gates.length := hj
  show (prefixBits N K C.gates.length).getD j false = _
  simp [prefixBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']

theorem q_low (j : ℕ) (hj : j < (qbfOf N K C X Y).n) (hlo : j < 2 * N) :
    (qbfOf N K C X Y).φ.q ⟨j, hj⟩ = true := by
  rw [q_eq]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨h1, -⟩; omega

theorem q_high (j : ℕ) (hj : j < (qbfOf N K C X Y).n) (hhi : gBase N K ≤ j) :
    (qbfOf N K C X Y).φ.q ⟨j, hj⟩ = true := by
  rw [q_eq]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨-, h2, -⟩; omega

theorem q_level (i t j : ℕ) (hi : 1 ≤ i) (hiK : i ≤ K) (ht : t ≤ 3 * N)
    (hj : j < (qbfOf N K C X Y).n) (hjt : j = lvlBase N i + t) :
    (qbfOf N K C X Y).φ.q ⟨j, hj⟩ = !(decide (t = N)) := by
  rw [q_eq]
  have hmod := mod_level N i t hi ht
  have hlt : j < gBase N K := by
    have h1 := lvlBase_succ N i hi
    have h2 : lvlBase N (i + 1) ≤ lvlBase N (K + 1) := lvlBase_mono N hiK
    rw [gBase_eq]; omega
  have hge := lvlBase_ge N i
  congr 1
  subst hjt
  rw [hmod]
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨by omega, hlt, h⟩

theorem hsat (hv : C.valid = true) (hin : C.inputs = N) (hout : C.outputs.length = N)
    (y : ℕ → Bool) :
    (qbfOf N K C X Y).φ.Sat (fun j => y j.val) ↔ CSat y (allCls N K C X Y) := by
  apply sat_ofLists
  have hgb : gBase N K = lvlBase N (K + 1) := gBase_eq N K
  have hn : gBase N K + C.gates.length = nVars N K C.gates.length := rfl
  rw [InRange_append, InRange_append, InRange_append]
  refine ⟨⟨⟨InRange_unit N _ X Y ?_, ?_⟩, ?_⟩, ?_⟩
  · have := lvlBase_ge N (K + 1); simp only [nVars]; omega
  · rw [InRange_flatMap]
    intro i hi
    rw [List.mem_range] at hi
    apply InRange_mux N _ (i + 1) (by omega)
    have := lvlBase_mono N (show i + 1 ≤ K by omega)
    simp only [nVars]; omega
  · apply InRange_gates N K _ _ C hv hin _ (le_of_eq hn)
    intro i hi; have := uVar_lt N K i hi; simp only [nVars]; omega
  · apply InRange_outs N K _ _ C hv hout _ (le_of_eq hn)
    intro j hj; have := vVar_lt N K j hj; simp only [nVars]; omega

theorem CSat_all (hX : X.length = N) (hY : Y.length = N) (y : ℕ → Bool) :
    CSat y (allCls N K C X Y) ↔ (Uw N 0 y = X ∧ Vw N 0 y = Y) ∧ (∀ i < K, MuxW N (i + 1) y) ∧
      CSat y (C.gates.zipIdx.flatMap (gateClauses N K (gBase N K))) ∧
      CSat y (outClauses N K (gBase N K) C.outputs) := by
  unfold allCls
  simp only [CSat_append, sem_unit N X Y hX hY, CSat_flatMap, sem_mux, List.mem_range, and_assoc]

def Claim (i : ℕ) : Prop := ∀ y : ℕ → Bool, H (qbfOf N K C X Y).φ (lvlBase N (i + 1)) y ↔
  (Uw N 0 y = X ∧ Vw N 0 y = Y) ∧ (∀ l, 1 ≤ l → l ≤ i → MuxW N l y) ∧
  Vw N i y = C.eval^[2 ^ (K - i)] (Uw N i y)

theorem claim_K (hv : C.valid = true) (hin : C.inputs = N) (hout : C.outputs.length = N)
    (hX : X.length = N) (hY : Y.length = N) : Claim N K C X Y K := by
  intro y
  have hgb : lvlBase N (K + 1) = gBase N K := (gBase_eq N K).symm
  rw [hgb]
  rw [H_exists_block (qbfOf N K C X Y).φ C.gates.length (gBase N K) y (le_of_eq rfl)
    (fun j hj h1 _ => q_high N K C X Y j hj h1)]
  have hend : ∀ w, H (qbfOf N K C X Y).φ (gBase N K + C.gates.length) (setB y (gBase N K) C.gates.length w)
      ↔ CSat (setB y (gBase N K) C.gates.length w) (allCls N K C X Y) := by
    intro w
    rw [show gBase N K + C.gates.length = (qbfOf N K C X Y).n from rfl, H_end, hsat N K C X Y hv hin hout]
  simp only [hend, CSat_all N K C X Y hX hY]
  have hagree : ∀ w, ∀ v < gBase N K, setB y (gBase N K) C.gates.length w v = y v :=
    fun w v hv => setB_lt _ _ _ _ _ hv
  have hlow : ∀ i < N, uVar N K i < gBase N K := fun i hi => hgb ▸ uVar_lt N K i hi
  have hlowv : ∀ j < N, vVar N K j < gBase N K := fun j hj => hgb ▸ vVar_lt N K j hj
  have hU0 : ∀ w, Uw N 0 (setB y (gBase N K) C.gates.length w) = Uw N 0 y := fun w =>
    Uw_congr N 0 _ _ (fun v hv => hagree w v (by
      have := lvlBase_mono N (Nat.zero_le K); rw [hgb] at this; omega))
  have hV0 : ∀ w, Vw N 0 (setB y (gBase N K) C.gates.length w) = Vw N 0 y := fun w =>
    Vw_congr N 0 _ _ (fun v hv => hagree w v (by
      have := lvlBase_mono N (Nat.zero_le K); rw [hgb] at this; omega))
  have hmux : ∀ w, ((∀ i < K, MuxW N (i + 1) (setB y (gBase N K) C.gates.length w)) ↔
      ∀ l, 1 ≤ l → l ≤ K → MuxW N l y) := by
    intro w
    constructor
    · intro h l hl1 hl2
      have := h (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega] at this
      exact (MuxW_congr N l hl1 _ _ (fun v hv => hagree w v (by
        have := lvlBase_mono N hl2; rw [hgb] at this; omega))).mp this
    · intro h i hi
      exact (MuxW_congr N (i + 1) (by omega) _ _ (fun v hv => hagree w v (by
        have := lvlBase_mono N (show i + 1 ≤ K by omega); rw [hgb] at this; omega))).mpr
        (h (i + 1) (by omega) (by omega))
  simp only [hU0, hV0, hmux, Nat.sub_self, pow_zero, Function.iterate_one]
  have ht := tseitin N K (gBase N K) C hv hin hout y hlow hlowv
  constructor
  · rintro ⟨w, hUV, hM, hg, ho⟩
    exact ⟨hUV, hM, ht.mp ⟨w, hg, ho⟩⟩
  · rintro ⟨hUV, hM, hR⟩
    obtain ⟨w, hg, ho⟩ := ht.mpr hR
    exact ⟨w, hUV, hM, hg, ho⟩

theorem pull3 {α β : Type} [Nonempty β] (A : Prop) (Q : α → Bool → β → Prop) :
    (∃ a, ∀ b, ∃ c, A ∧ Q a b c) ↔ A ∧ ∃ a, ∀ b, ∃ c, Q a b c := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨c, hA, -⟩ := h true
    exact ⟨hA, a, fun b => let ⟨c, _, hq⟩ := h b; ⟨c, hq⟩⟩
  · rintro ⟨hA, a, h⟩
    exact ⟨a, fun b => let ⟨c, hq⟩ := h b; ⟨c, hA, hq⟩⟩

theorem claim_step (hv : C.valid = true) (hout : C.outputs.length = N)
    (i : ℕ) (hiK : i < K) (ih : Claim N K C X Y (i + 1)) : Claim N K C X Y i := by
  unfold Claim at ih
  intro y
  set lb := lvlBase N (i + 1) with hlb
  have hlb2 : lvlBase N (i + 1 + 1) = lb + N + 1 + 2 * N := by
    rw [lvlBase_succ N (i + 1) (by omega)]; omega
  have hgb : lvlBase N (i + 1 + 1) ≤ gBase N K := by
    rw [gBase_eq]; exact lvlBase_mono N (by omega)
  have hn : gBase N K ≤ (qbfOf N K C X Y).n := Nat.le_add_right _ _

  have e1 : ∀ wz, H (qbfOf N K C X Y).φ (lb + N) (setB y lb N wz) ↔
      ∀ b, ∃ wuv, H (qbfOf N K C X Y).φ (lvlBase N (i + 1 + 1)) (Y3 N lb y wz b wuv) := by
    intro wz
    rw [H_forall (qbfOf N K C X Y).φ (lb + N) _ (by omega)
      (by rw [q_level N K C X Y (i + 1) N (lb + N) (by omega) (by omega) (by omega) _ rfl]; simp)]
    refine forall_congr' fun b => ?_
    rw [H_exists_block (qbfOf N K C X Y).φ (2 * N) (lb + N + 1) _ (by omega)
      (fun j hj h1 h2 => by
        rw [q_level N K C X Y (i + 1) (j - lb) j (by omega) (by omega) (by omega) hj (by omega)]
        simp; omega), hlb2]
    rfl
  rw [H_exists_block (qbfOf N K C X Y).φ N lb y (by omega)
    (fun j hj h1 h2 => by
      rw [q_level N K C X Y (i + 1) (j - lb) j (by omega) (by omega) (by omega) hj (by omega)]
      simp; omega)]
  simp only [e1]

  let zOf : (ℕ → Bool) → Bits := fun wz => (List.range N).map (fun j => wz (lb + j))
  let uOf : (ℕ → Bool) → Bits := fun wuv => (List.range N).map (fun j => wuv (lb + N + 1 + j))
  let vOf : (ℕ → Bool) → Bits := fun wuv => (List.range N).map (fun j => wuv (lb + N + 1 + (N + j)))
  set F := C.eval^[2 ^ (K - (i + 1))] with hFdef
  have e2 : ∀ wz b wuv, H (qbfOf N K C X Y).φ (lvlBase N (i + 1 + 1)) (Y3 N lb y wz b wuv) ↔
      ((Uw N 0 y = X ∧ Vw N 0 y = Y) ∧ (∀ l, 1 ≤ l → l ≤ i → MuxW N l y)) ∧
      ((b = false → uOf wuv = Uw N i y ∧ vOf wuv = zOf wz) ∧
        (b = true → uOf wuv = zOf wz ∧ vOf wuv = Vw N i y) ∧ vOf wuv = F (uOf wuv)) := by
    intro wz b wuv
    rw [ih]
    set y3 := Y3 N lb y wz b wuv
    have hagree : ∀ v < lb, y3 v = y v := fun v hv => Y3_lt N lb y wz b wuv v hv
    have h1lb : lvlBase N (0 + 1) ≤ lb := lvlBase_mono N (Nat.zero_le i)
    have hU0 : Uw N 0 y3 = Uw N 0 y := Uw_congr N 0 _ _ (fun v hv => hagree v (by omega))
    have hV0 : Vw N 0 y3 = Vw N 0 y := Vw_congr N 0 _ _ (fun v hv => hagree v (by omega))
    have hUi : Uw N (i + 1) y3 = uOf wuv := by
      unfold Uw; rw [range_map_eq_iff]; intro j hj
      rw [uVar_pos N (i + 1) j (by omega)]
      exact Y3_uv N lb y wz b wuv j (by omega)
    have hVi : Vw N (i + 1) y3 = vOf wuv := by
      unfold Vw; rw [range_map_eq_iff]; intro j hj
      rw [vVar_pos N (i + 1) j (by omega), show lvlBase N (i + 1) + 2 * N + 1 + j =
        lb + N + 1 + (N + j) by omega]
      exact Y3_uv N lb y wz b wuv (N + j) (by omega)
    have hZi : Zw N (i + 1) y3 = zOf wz := by
      unfold Zw; rw [range_map_eq_iff]; intro j hj
      exact Y3_z N lb y wz b wuv j hj
    have hbv : y3 (bVar N (i + 1)) = b := Y3_b N lb y wz b wuv
    have hUp : Uw N (i + 1 - 1) y3 = Uw N i y := by
      rw [Nat.add_sub_cancel]; exact Uw_congr N i _ _ (fun v hv => hagree v hv)
    have hVp : Vw N (i + 1 - 1) y3 = Vw N i y := by
      rw [Nat.add_sub_cancel]; exact Vw_congr N i _ _ (fun v hv => hagree v hv)
    have hmuxi : MuxW N (i + 1) y3 ↔ (b = false → uOf wuv = Uw N i y ∧ vOf wuv = zOf wz) ∧
        (b = true → uOf wuv = zOf wz ∧ vOf wuv = Vw N i y) := by
      unfold MuxW; rw [hbv, hUi, hVi, hZi, hUp, hVp]
    have hmuxlt : ∀ l, 1 ≤ l → l ≤ i → (MuxW N l y3 ↔ MuxW N l y) := fun l hl1 hl2 =>
      MuxW_congr N l hl1 _ _ (fun v hv => hagree v (by have := lvlBase_mono N hl2; omega))
    rw [hU0, hV0, hUi, hVi]
    constructor
    · rintro ⟨hUV, hM, hR⟩
      refine ⟨⟨hUV, fun l hl1 hl2 => (hmuxlt l hl1 hl2).mp (hM l hl1 (by omega))⟩, ?_⟩
      have := (hmuxi).mp (hM (i + 1) (by omega) le_rfl)
      exact ⟨this.1, this.2, hR⟩
    · rintro ⟨⟨hUV, hM⟩, hb0, hb1, hR⟩
      refine ⟨hUV, fun l hl1 hl2 => ?_, hR⟩
      rcases Nat.lt_or_ge l (i + 1) with hl | hl
      · exact (hmuxlt l hl1 (by omega)).mpr (hM l hl1 (by omega))
      · rw [show l = i + 1 by omega]; exact hmuxi.mpr ⟨hb0, hb1⟩
  simp only [e2]
  rw [pull3]
  have hFlen : ∀ a, (F a).length = N := fun a => iterate_len C N hout _ (Nat.one_le_two_pow) a
  have hzs : ∀ z : Bits, z.length = N → ∃ wz, zOf wz = z := by
    intro z hz
    refine ⟨fun v => z.getD (v - lb) false, ?_⟩
    simp only [zOf, Nat.add_sub_cancel_left]
    exact range_map_getD N z hz
  have huvs : ∀ u v : Bits, u.length = N → v.length = N → ∃ c, uOf c = u ∧ vOf c = v := by
    intro u v hu hv'
    refine ⟨fun x => if x < lb + N + 1 + N then u.getD (x - (lb + N + 1)) false
      else v.getD (x - (lb + N + 1 + N)) false, ?_, ?_⟩
    · conv_rhs => rw [← range_map_getD N u hu]
      simp only [uOf]; rw [range_map_eq_iff]; intro j hj
      rw [if_pos (by omega)]; congr 1; omega
    · conv_rhs => rw [← range_map_getD N v hv']
      simp only [vOf]; rw [range_map_eq_iff]; intro j hj
      rw [if_neg (by omega)]; congr 1; omega
  rw [level_logic N zOf uOf vOf hzs huvs (Uw N i y) (Vw N i y) (len_Uw N i y) (len_Vw N i y) F hFlen]
  have hiter : C.eval^[2 ^ (K - i)] (Uw N i y) = F (F (Uw N i y)) := by
    rw [hFdef, ← Function.iterate_add_apply]
    congr 1
    rw [show K - i = K - (i + 1) + 1 by omega, pow_succ]; ring
  rw [hiter, and_assoc]

theorem claim_zero (hv : C.valid = true) (hin : C.inputs = N) (hout : C.outputs.length = N)
    (hX : X.length = N) (hY : Y.length = N) : Claim N K C X Y 0 := by
  have : ∀ d, d ≤ K → Claim N K C X Y (K - d) := by
    intro d
    induction d with
    | zero => intro _; exact claim_K N K C X Y hv hin hout hX hY
    | succ d ihd =>
      intro hd
      have := ihd (by omega)
      rw [show K - d = K - (d + 1) + 1 by omega] at this
      exact claim_step N K C X Y hv hout _ (by omega) this
  simpa using this K le_rfl

end

end SemCore

open SemCore in

theorem qbfOf_holds_iff (N K : ℕ) (C : Circuit) (X Y : List Bool) (hv : C.valid = true)
    (hin : C.inputs = N) (hout : C.outputs.length = N) (hX : X.length = N) (hY : Y.length = N) :
    (qbfOf N K C X Y).φ.holds ↔ C.eval^[2 ^ K] X = Y := by
  show H (qbfOf N K C X Y).φ 0 (fun _ => false) ↔ _
  have h2N : 0 + 2 * N ≤ (qbfOf N K C X Y).n := by
    have := lvlBase_ge N (K + 1); rw [← gBase_eq] at this
    show 0 + 2 * N ≤ gBase N K + C.gates.length; omega
  rw [H_exists_block (qbfOf N K C X Y).φ (2 * N) 0 _ h2N (fun j hj _ h2 => q_low N K C X Y j hj (by omega))]
  have hlb : 0 + 2 * N = lvlBase N (0 + 1) := by simp [lvlBase]
  have hc := claim_zero N K C X Y hv hin hout hX hY
  unfold Claim at hc
  simp only [hlb, hc, Nat.sub_zero]
  have hU : ∀ w, Uw N 0 (setB (fun _ => false) 0 (2 * N) w) = (List.range N).map w := by
    intro w; unfold Uw; rw [range_map_eq_iff]; intro j hj
    simp [setB, uVar]; omega
  have hV : ∀ w, Vw N 0 (setB (fun _ => false) 0 (2 * N) w) =
      (List.range N).map (fun j => w (N + j)) := by
    intro w; unfold Vw; rw [range_map_eq_iff]; intro j hj
    simp [setB, vVar]; omega
  simp only [hU, hV]
  constructor
  · rintro ⟨w, ⟨hUX, hVY⟩, -, hR⟩
    rw [← hUX, ← hVY, hR]
  · intro hR
    refine ⟨fun v => if v < N then X.getD v false else Y.getD (v - N) false, ⟨?_, ?_⟩,
      fun l hl1 hl2 => absurd hl2 (by omega), ?_⟩
    · conv_rhs => rw [← range_map_getD N X hX]
      rw [range_map_eq_iff]; intro j hj; simp [hj]
    · conv_rhs => rw [← range_map_getD N Y hY]
      rw [range_map_eq_iff]; intro j hj; simp
    · have e1 : (List.range N).map (fun v => if v < N then X.getD v false else Y.getD (v - N) false)
          = X := by
        conv_rhs => rw [← range_map_getD N X hX]
        rw [range_map_eq_iff]; intro j hj; simp [hj]
      have e2 : (List.range N).map (fun j => (fun v => if v < N then X.getD v false
          else Y.getD (v - N) false) (N + j)) = Y := by
        conv_rhs => rw [← range_map_getD N Y hY]
        rw [range_map_eq_iff]; intro j hj; simp
      rw [e1, e2, hR]

end ArcKayles192.PSPACE.QBFH
end


open ArcKayles192.PSPACE.QBFH AMRangeAvoid.Characterization MDPComplexity.PartiallyObserved

theorem solution (N K : ℕ) (C : Circuit) (X Y : List Bool) (hv : C.valid = true)
    (hin : C.inputs = N) (hout : C.outputs.length = N) (hX : X.length = N) (hY : Y.length = N) :
    (qbfOf N K C X Y).φ.holds ↔ C.eval^[2 ^ K] X = Y :=
  ArcKayles192.PSPACE.QBFH.qbfOf_holds_iff N K C X Y hv hin hout hX hY
