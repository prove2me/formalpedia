-- Prove2me | solution 1 for ProperEqExtensive.Sec22.pl_bit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:38.799317+00:00
-- url     : https://prove2.me/submissions/d971aa19-cc3b-4ecc-a53f-d41058de813c

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_26.hex_32.Thm_ProperEqExtensive_Sec22_pl_value_bound

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem ml_foldl_len {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih => simp [List.foldl_cons, ih]; omega

theorem ml_foldl_prefix {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    ∃ r, l.foldl (fun vals g => vals ++ [f vals g]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [f acc g])
    exact ⟨[f acc g] ++ r, by simp [List.foldl_cons, hr]⟩

theorem ml_foldl_get {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α)
    (j : ℕ) (hj : j < l.length) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc)[acc.length + j]? =
      some (f ((l.foldl (fun vals g => vals ++ [f vals g]) acc).take (acc.length + j)) l[j]) := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons g l ih =>
    cases j with
    | zero =>
      obtain ⟨r, hr⟩ := ml_foldl_prefix f l (acc ++ [f acc g])
      rw [List.foldl_cons, hr]
      simp
    | succ j =>
      have := ih (acc ++ [f acc g]) j (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      have e : acc.length + (j + 1) = acc.length + 1 + j := by omega
      rw [List.foldl_cons, e, this]
      simp

theorem ml_values_get (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (C.values inp)[j]? = some (C.gates[j].eval inp ((C.values inp).take j)) := by
  have := ml_foldl_get (fun vals g => Gate.eval inp vals g) C.gates [] j hj
  simpa [Circuit.values] using this

theorem ml_supports_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.supports[j]? = some (C.gates[j].supp (C.supports.take j)) := by
  have := ml_foldl_get (fun acc g => Gate.supp acc g) C.gates [] j hj
  simpa [Circuit.supports] using this

theorem ml_vstep (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (C.values inp).getD j 0 = g.eval inp (C.values inp) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_values_get C inp j hj, hgj]
  cases g <;> simp_all [Gate.eval, Gate.args, List.getD_eq_getElem?_getD]

theorem ml_sstep (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.supports.getD j ∅ = g.supp C.supports := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_supports_get C j hj, hgj]
  cases g <;> simp_all [Gate.supp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]


theorem ml_len (C : Circuit) (inp : ℕ → ℝ) : (C.values inp).length = C.gates.length := by
  have := ml_foldl_len (fun vals g => Gate.eval inp vals g) C.gates []
  simpa [Circuit.values] using this


/-- `x · D^n` is an integer. -/
def IntAt (D : ℕ) (x : ℝ) (n : ℕ) : Prop := ∃ z : ℤ, x * (D : ℝ) ^ n = z

theorem IntAt.mono {D : ℕ} {x : ℝ} {n m : ℕ} (h : IntAt D x n) (hnm : n ≤ m) : IntAt D x m := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact ⟨z * D ^ k, by rw [pow_add, ← mul_assoc, hz]; push_cast; ring⟩

theorem IntAt.add {D : ℕ} {x y : ℝ} {n : ℕ} (h1 : IntAt D x n) (h2 : IntAt D y n) :
    IntAt D (x + y) n := by
  obtain ⟨z1, h1⟩ := h1; obtain ⟨z2, h2⟩ := h2
  exact ⟨z1 + z2, by rw [add_mul, h1, h2]; push_cast; ring⟩

theorem IntAt.mul {D : ℕ} {x y : ℝ} {n m : ℕ} (h1 : IntAt D x n) (h2 : IntAt D y m) :
    IntAt D (x * y) (n + m) := by
  obtain ⟨z1, h1⟩ := h1; obtain ⟨z2, h2⟩ := h2
  exact ⟨z1 * z2, by rw [pow_add]; push_cast; rw [← h1, ← h2]; ring⟩

theorem IntAt.zero (D n : ℕ) : IntAt D 0 n := ⟨0, by simp⟩

theorem intAt_of_rat (D : ℕ) (q : ℚ) (h : ∃ z : ℤ, (D : ℚ) * q = z) : IntAt D (q : ℝ) 1 := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [pow_one, mul_comm]
  exact_mod_cast hz

theorem gate_some (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj

theorem IntAt.neg {D : ℕ} {x : ℝ} {n : ℕ} (h : IntAt D x n) : IntAt D (-x) n := by
  obtain ⟨z, h⟩ := h
  exact ⟨-z, by rw [neg_mul, h]; push_cast; ring⟩

theorem IntAt.max {D : ℕ} {x y : ℝ} {n : ℕ} (h1 : IntAt D x n) (h2 : IntAt D y n) :
    IntAt D (max x y) n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

theorem IntAt.min {D : ℕ} {x y : ℝ} {n : ℕ} (h1 : IntAt D x n) (h2 : IntAt D y n) :
    IntAt D (min x y) n := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

theorem pl_bit_bound' (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) := by
  set inp : ℕ → ℝ := fun k => (r k : ℝ)
  have hconst : ∀ a q, C.gates[a]? = some (Gate.const q) →
      (C.values inp).getD a 0 = (q : ℝ) ∧ IntAt D (q : ℝ) 1 := by
    intro a q hq
    refine ⟨by rw [ml_vstep C inp a _ hq (by simp [Gate.args])]; rfl, intAt_of_rat D q (hQ q ?_).2⟩
    obtain ⟨ha, he⟩ := List.getElem?_eq_some_iff.1 hq
    exact he ▸ List.getElem_mem ha
  have key : ∀ j, j < C.gates.length → IntAt D ((C.values inp).getD j 0) (j + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hargs := (hW.1 j hj).2
      have hmulPL := hPL j hj
      rw [ml_vstep C inp j _ (gate_some C j hj) hargs]
      have hIa : ∀ a, a < j → IntAt D ((C.values inp).getD a 0) (j + 1) := fun a ha =>
        (ih a ha (by omega)).mono (by omega)
      cases hgj : C.gates[j] with
      | input k =>
        simp only [Gate.eval]; exact (intAt_of_rat D (r k) (hr k).2).mono (by omega)
      | const q =>
        have hmem : Gate.const q ∈ C.gates := hgj ▸ List.getElem_mem hj
        simp only [Gate.eval]; exact (intAt_of_rat D q (hQ q hmem).2).mono (by omega)
      | add a b =>
        rw [hgj] at hargs; simp only [Gate.eval]
        exact (hIa a (hargs a (by simp [Gate.args]))).add (hIa b (hargs b (by simp [Gate.args])))
      | sub a b =>
        rw [hgj] at hargs; simp only [Gate.eval, sub_eq_add_neg]
        exact (hIa a (hargs a (by simp [Gate.args]))).add (hIa b (hargs b (by simp [Gate.args]))).neg
      | max a b =>
        rw [hgj] at hargs; simp only [Gate.eval]
        exact (hIa a (hargs a (by simp [Gate.args]))).max (hIa b (hargs b (by simp [Gate.args])))
      | min a b =>
        rw [hgj] at hargs; simp only [Gate.eval]
        exact (hIa a (hargs a (by simp [Gate.args]))).min (hIa b (hargs b (by simp [Gate.args])))
      | mul a b =>
        rw [hgj] at hargs; simp only [Gate.eval]
        have ha : a < j := hargs a (by simp [Gate.args])
        have hb : b < j := hargs b (by simp [Gate.args])
        rcases hmulPL a b hgj with ⟨q, hq⟩ | ⟨q, hq⟩
        · obtain ⟨hv, hI⟩ := hconst a q hq
          rw [hv]
          exact (hI.mul (ih b hb (by omega))).mono (by omega)
        · obtain ⟨hv, hI⟩ := hconst b q hq
          rw [hv]
          exact ((ih a ha (by omega)).mul hI).mono (by omega)
  have hI : IntAt D ((C.values inp).getD j 0) (j + 1) := by
    by_cases hj : j < C.gates.length
    · exact key j hj
    · have : (C.values inp).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ml_len]; omega)]
        rfl
      rw [this]; exact IntAt.zero D _
  obtain ⟨z, hz⟩ := hI
  have hDp : (0 : ℝ) < (D : ℝ) ^ (j + 1) := by positivity
  refine ⟨z, by rw [eq_div_iff hDp.ne', hz], ?_⟩
  have hv := pl_value_bound C hW hPL Q hQ1 (fun q hq => (hQ q hq).1) inp (fun k => (hr k).1) j
  rw [← hz, abs_mul, abs_of_pos hDp, mul_pow]
  exact mul_le_mul_of_nonneg_right hv hDp.le

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) :=
  ProperEqExtensive.Sec22.pl_bit_bound' C hW hPL Q hQ1 D hD hQ r hr j
