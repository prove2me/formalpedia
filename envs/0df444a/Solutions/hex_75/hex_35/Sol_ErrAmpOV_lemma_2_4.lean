-- Prove2me | solution 1 for ErrAmpOV.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:04:54.3149+00:00
-- url     : https://prove2.me/submissions/750900eb-7e36-442f-be55-36477718d3f7

import Mathlib
import Definitions.hex_79.hex_5a.Def_ErrAmpOV_Circuit

set_option autoImplicit false

namespace ErrAmpOV.SelLib

def V {ι : Type} (x : ι → Bool) (gs : List (Gate ι)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) []

variable {ι : Type} (x : ι → Bool)

lemma V_append (gs : List (Gate ι)) (g : Gate ι) :
    V x (gs ++ [g]) = V x gs ++ [g.eval x (V x gs)] := by
  simp [V, List.foldl_append]

lemma V_length (gs : List (Gate ι)) : (V x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [V_append, ih]

lemma V_prefix (l1 l2 : List (Gate ι)) : ∃ t, V x (l1 ++ l2) = V x l1 ++ t := by
  induction l2 using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton l2 g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.eval x (V x (l1 ++ l2))], ?_⟩
    rw [← List.append_assoc, V_append, ht]; simp [ht]

lemma V_get (gs : List (Gate ι)) : ∀ k (hk : k < gs.length),
    (V x gs).getD k false = gs[k].eval x (V x (gs.take k)) := by
  induction gs using List.reverseRecOn with
  | nil => intro k hk; simp at hk
  | append_singleton gs g ih =>
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [V_append]
    rcases Nat.lt_or_ge k gs.length with h | h
    · rw [List.getD_append _ _ _ _ (by rw [V_length]; exact h), ih k h,
        List.getElem_append_left h, List.take_append_of_le_length h.le]
    · have hk' : k = gs.length := by omega
      subst hk'
      rw [List.getD_append_right _ _ _ _ (by rw [V_length])]
      simp [V_length, List.take_append_of_le_length]

lemma V_take_get (gs : List (Gate ι)) (k j : ℕ) (hk : k ≤ gs.length) (hj : j < k) :
    (V x (gs.take k)).getD j false = (V x gs).getD j false := by
  obtain ⟨t, ht⟩ := V_prefix x (gs.take k) (gs.drop k)
  rw [List.take_append_drop] at ht
  rw [ht, List.getD_append]
  rw [V_length, List.length_take]; omega

/-- value of gate k -/
def val (gs : List (Gate ι)) (k : ℕ) : Bool := (V x gs).getD k false

lemma read_gate_lt (gs : List (Gate ι)) (k j : ℕ) (hk : k ≤ gs.length) (hj : j < k) :
    (Wire.gate j : Wire ι).read x (V x (gs.take k)) = val x gs j := by
  have := V_take_get x gs k j hk hj
  simp only [Wire.read, val]
  exact this

end ErrAmpOV.SelLib

namespace ErrAmpOV.SelLib

abbrev I (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Unit

def wx {n : ℕ} (i : Fin n) : Wire (I n) := .inp (.inl (.inl i))
def wy {n : ℕ} (i : Fin n) : Wire (I n) := .inp (.inl (.inr i))
def wb (n : ℕ) : Wire (I n) := .inp (.inr ())

def gates (n : ℕ) : List (Gate (I n)) :=
  [Gate.not (wb n)] ++ List.ofFn (fun i : Fin n => Gate.and (wx i) (.gate 0)) ++
    List.ofFn (fun i : Fin n => Gate.and (wy i) (wb n)) ++
    List.ofFn (fun i : Fin n => Gate.or (.gate (1 + i)) (.gate (1 + n + i)))

lemma gates_length (n : ℕ) : (gates n).length = 3 * n + 1 := by
  simp [gates]; ring

def SEL (n : ℕ) : Circuit (I n) :=
  ⟨gates n, List.ofFn (fun i : Fin n => Wire.gate (1 + 2 * n + i))⟩

section
variable {n : ℕ} (xx yy : Fin n → Bool) (b : Bool)

local notation "inp" => (Sum.elim (Sum.elim xx yy) (fun _ => b) : I n → Bool)

lemma val0 : val inp (gates n) 0 = !b := by
  unfold val
  rw [V_get _ _ 0 (by rw [gates_length]; omega)]
  simp [gates, Gate.eval, Wire.read, wb]

lemma val1 (i : Fin n) : val inp (gates n) (1 + i) = (xx i && !b) := by
  have hk : 1 + (i : ℕ) < (gates n).length := by rw [gates_length]; omega
  unfold val
  rw [V_get _ _ _ hk]
  have : (gates n)[1 + (i : ℕ)] = Gate.and (wx i) (.gate 0) := by
    simp only [gates]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp)]
    simp
  rw [this]
  simp only [Gate.eval]
  rw [read_gate_lt _ _ _ _ hk.le (by omega), val0]
  simp [Wire.read, wx]

lemma val2 (i : Fin n) : val inp (gates n) (1 + n + i) = (yy i && b) := by
  have hk : 1 + n + (i : ℕ) < (gates n).length := by rw [gates_length]; omega
  unfold val
  rw [V_get _ _ _ hk]
  have : (gates n)[1 + n + (i : ℕ)] = Gate.and (wy i) (wb n) := by
    simp only [gates]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_ofFn, List.length_append, List.length_singleton, List.length_ofFn]
    congr 2; ext; simp
  rw [this]
  simp [Gate.eval, Wire.read, wy, wb]

lemma val3 (i : Fin n) : val inp (gates n) (1 + 2 * n + i) = (if b then yy i else xx i) := by
  have hk : 1 + 2 * n + (i : ℕ) < (gates n).length := by rw [gates_length]; omega
  unfold val
  rw [V_get _ _ _ hk]
  have : (gates n)[1 + 2 * n + (i : ℕ)] = Gate.or (.gate (1 + i)) (.gate (1 + n + i)) := by
    simp only [gates]
    rw [List.getElem_append_right (by simp; omega)]
    simp; congr 1; omega
  rw [this]
  simp only [Gate.eval]
  rw [read_gate_lt _ _ _ _ hk.le (by omega), read_gate_lt _ _ _ _ hk.le (by omega), val1, val2]
  cases b <;> simp

lemma SEL_eval : (SEL n).eval inp = List.ofFn (fun i => if b then yy i else xx i) := by
  simp only [Circuit.eval, SEL, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp, Wire.read]
  rw [Circuit.values]
  exact val3 xx yy b i

end

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ SEL : Circuit ((Fin n ⊕ Fin n) ⊕ Unit),
      (SEL.size : ℝ) ≤ C * n ∧
      ∀ (x y : Fin n → Bool) (b : Bool),
        SEL.eval (Sum.elim (Sum.elim x y) (fun _ => b)) = List.ofFn (fun i => if b then y i else x i) := by
  refine ⟨4, by norm_num, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    refine ⟨⟨[], []⟩, by simp [Circuit.size], fun x y b => ?_⟩
    simp [Circuit.eval]
  · refine ⟨SEL n, ?_, fun x y b => SEL_eval x y b⟩
    simp only [Circuit.size, SEL, gates_length]
    have : (1 : ℝ) ≤ n := by exact_mod_cast h
    push_cast; linarith

end ErrAmpOV.SelLib

open ErrAmpOV in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ SEL : Circuit ((Fin n ⊕ Fin n) ⊕ Unit),
      (SEL.size : ℝ) ≤ C * n ∧
      ∀ (x y : Fin n → Bool) (b : Bool),
        SEL.eval (Sum.elim (Sum.elim x y) (fun _ => b)) = List.ofFn (fun i => if b then y i else x i) :=
  ErrAmpOV.SelLib.main
