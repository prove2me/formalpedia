-- Prove2me | solution 1 for ProperEqExtensive.Sec22.multilinear_bit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:38.856552+00:00
-- url     : https://prove2.me/submissions/88e8738c-fcc7-46bc-a761-f4bbe93cecb5

import Mathlib
import Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper
import Theorems.hex_6e.hex_90.Thm_ProperEqExtensive_Sec22_multilinear_value_bound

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


theorem lf_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.leafSupports[j]? = some (C.gates[j].leafSupp (C.leafSupports.take j) j) := by
  have h := ml_foldl_get (fun acc g => Gate.leafSupp acc acc.length g) C.gates [] j hj
  have hlen := ml_foldl_len (fun acc g => Gate.leafSupp acc acc.length g) C.gates []
  simp only [List.length_nil, zero_add] at h hlen
  rw [Circuit.leafSupports, h]
  congr 2
  rw [List.length_take]; omega

theorem lf_step (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.leafSupports.getD j ∅ = g.leafSupp C.leafSupports j := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, lf_get C j hj, hgj]
  cases g <;> simp_all [Gate.leafSupp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]

/-- Leaf set of gate `j`. -/
abbrev LT (C : Circuit) (j : ℕ) : Finset (ℕ ⊕ ℕ) := C.leafSupports.getD j ∅

theorem gate_some (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj

theorem lf_nonempty (C : Circuit) (hW : C.WellFormed) :
    ∀ j, j < C.gates.length → (LT C j).Nonempty := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hargs := (hW.1 j hj).2
    rw [LT, lf_step C j _ (gate_some C j hj) hargs]
    cases hgj : C.gates[j] with
    | input k => simp [Gate.leafSupp]
    | const q => simp [Gate.leafSupp]
    | add a b =>
      have : a < j := hargs a (by simp [hgj, Gate.args])
      obtain ⟨x, hx⟩ := ih a this (by omega)
      exact ⟨x, by simp [Gate.leafSupp, Gate.args]; left; exact hx⟩
    | sub a b =>
      have : a < j := hargs a (by simp [hgj, Gate.args])
      obtain ⟨x, hx⟩ := ih a this (by omega)
      exact ⟨x, by simp [Gate.leafSupp, Gate.args]; left; exact hx⟩
    | mul a b =>
      have : a < j := hargs a (by simp [hgj, Gate.args])
      obtain ⟨x, hx⟩ := ih a this (by omega)
      exact ⟨x, by simp [Gate.leafSupp, Gate.args]; left; exact hx⟩
    | max a b =>
      have : a < j := hargs a (by simp [hgj, Gate.args])
      obtain ⟨x, hx⟩ := ih a this (by omega)
      exact ⟨x, by simp [Gate.leafSupp, Gate.args]; left; exact hx⟩
    | min a b =>
      have : a < j := hargs a (by simp [hgj, Gate.args])
      obtain ⟨x, hx⟩ := ih a this (by omega)
      exact ⟨x, by simp [Gate.leafSupp, Gate.args]; left; exact hx⟩

/-- Number of gates `h ≤ j` whose leaves are among those of `j`. -/
noncomputable def mcount (C : Circuit) (j : ℕ) : ℕ :=
  ((Finset.range (j + 1)).filter (fun h => LT C h ⊆ LT C j)).card

theorem mcount_le (C : Circuit) (j : ℕ) : mcount C j ≤ j + 1 := by
  unfold mcount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem mcount_pos (C : Circuit) (j : ℕ) : 1 ≤ mcount C j := by
  unfold mcount
  apply Finset.card_pos.2
  exact ⟨j, by simp⟩

theorem lf_bin (C : Circuit) (hW : C.WellFormed) (j a b : ℕ) (hj : j < C.gates.length)
    (g : Gate) (hgj : C.gates[j] = g) (hab : g.args = [a, b]) :
    a < j ∧ b < j ∧ LT C j = LT C a ∪ LT C b := by
  have hargs := (hW.1 j hj).2
  rw [hgj] at hargs
  refine ⟨hargs a (by simp [hab]), hargs b (by simp [hab]), ?_⟩
  rw [LT, lf_step C j g (by rw [gate_some C j hj, hgj]) hargs]
  cases g <;> simp_all [Gate.leafSupp, Gate.args]

theorem mcount_sub (C : Circuit) (j a : ℕ) (ha : a < j) (hsub : LT C a ⊆ LT C j) :
    mcount C a + 1 ≤ mcount C j := by
  unfold mcount
  have hj : j ∉ (Finset.range (a + 1)).filter (fun h => LT C h ⊆ LT C a) := by
    simp; omega
  rw [← Finset.card_insert_of_notMem hj]
  apply Finset.card_le_card
  intro h hh
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hh ⊢
  rcases hh with rfl | ⟨h1, h2⟩
  · exact ⟨by omega, le_refl _⟩
  · exact ⟨by omega, h2.trans hsub⟩

theorem mcount_mul (C : Circuit) (hW : C.WellFormed) (j a b : ℕ) (hj : j < C.gates.length)
    (ha : a < j) (hb : b < j) (hT : LT C j = LT C a ∪ LT C b)
    (hd : Disjoint (LT C a) (LT C b)) :
    mcount C a + mcount C b + 1 ≤ mcount C j := by
  unfold mcount
  set Fa := (Finset.range (a + 1)).filter (fun h => LT C h ⊆ LT C a)
  set Fb := (Finset.range (b + 1)).filter (fun h => LT C h ⊆ LT C b)
  have hdis : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Fa, Fb, Finset.mem_filter, Finset.mem_range] at h1 h2
    obtain ⟨x, hx⟩ := lf_nonempty C hW h (by omega)
    exact Finset.disjoint_left.1 hd (h1.2 hx) (h2.2 hx)
  have hjn : j ∉ Fa ∪ Fb := by
    simp [Fa, Fb]; omega
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_insert_of_notMem hjn]
  apply Finset.card_le_card
  intro h hh
  simp only [Fa, Fb, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_range] at hh ⊢
  rcases hh with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, le_refl _⟩
  · exact ⟨by omega, h2.trans (hT ▸ Finset.subset_union_left)⟩
  · exact ⟨by omega, h2.trans (hT ▸ Finset.subset_union_right)⟩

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

theorem multilinear_bit_bound' (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) := by
  set inp : ℕ → ℝ := fun k => (r k : ℝ)
  have key : ∀ j, j < C.gates.length → IntAt D ((C.values inp).getD j 0) (mcount C j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hargs := (hW.1 j hj).2
      rw [ml_vstep C inp j _ (gate_some C j hj) hargs]
      have hm1 := mcount_pos C j
      rcases hML j hj with ⟨k, hk⟩ | ⟨q, hq⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab, hd⟩
      · rw [hk]; simp only [Gate.eval]
        exact (intAt_of_rat D (r k) (hr k).2).mono hm1
      · rw [hq]; simp only [Gate.eval]
        have hmem : Gate.const q ∈ C.gates := hq ▸ List.getElem_mem hj
        exact (intAt_of_rat D q (hQ q hmem).2).mono hm1
      · obtain ⟨ha, hb, hT⟩ := lf_bin C hW j a b hj _ hab rfl
        rw [hab]; simp only [Gate.eval]
        have m1 := mcount_sub C j a ha (hT ▸ Finset.subset_union_left)
        have m2 := mcount_sub C j b hb (hT ▸ Finset.subset_union_right)
        exact ((ih a ha (by omega)).mono (by omega)).add ((ih b hb (by omega)).mono (by omega))
      · obtain ⟨ha, hb, hT⟩ := lf_bin C hW j a b hj _ hab rfl
        rw [hab]; simp only [Gate.eval]
        have m := mcount_mul C hW j a b hj ha hb hT hd
        exact ((ih a ha (by omega)).mul (ih b hb (by omega))).mono (by omega)
  have hI : IntAt D ((C.values inp).getD j 0) (j + 1) := by
    by_cases hj : j < C.gates.length
    · exact (key j hj).mono (mcount_le C j)
    · have : (C.values inp).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ml_len]; omega)]
        rfl
      rw [this]; exact IntAt.zero D _
  obtain ⟨z, hz⟩ := hI
  have hDp : (0 : ℝ) < (D : ℝ) ^ (j + 1) := by positivity
  refine ⟨z, by rw [eq_div_iff hDp.ne', hz], ?_⟩
  have hv := multilinear_value_bound C hW hML Q hQ1 (fun q hq => (hQ q hq).1) inp
    (fun k => (hr k).1) j
  rw [← hz, abs_mul, abs_of_pos hDp, mul_pow]
  exact mul_le_mul_of_nonneg_right hv hDp.le

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (D : ℕ) (hD : 0 < D)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q ∧ ∃ z : ℤ, (D : ℚ) * q = z)
    (r : ℕ → ℚ) (hr : ∀ k, |(r k : ℝ)| ≤ 1 ∧ ∃ z : ℤ, (D : ℚ) * r k = z) (j : ℕ) :
    ∃ z : ℤ, (C.values (fun k => (r k : ℝ))).getD j 0 = z / (D : ℝ) ^ (j + 1) ∧
      |(z : ℝ)| ≤ (2 * Q * D) ^ (j + 1) :=
  ProperEqExtensive.Sec22.multilinear_bit_bound' C hW hML Q hQ1 D hD hQ r hr j
