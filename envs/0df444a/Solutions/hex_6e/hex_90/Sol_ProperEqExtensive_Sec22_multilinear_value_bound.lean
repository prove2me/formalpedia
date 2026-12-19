-- Prove2me | solution 1 for ProperEqExtensive.Sec22.multilinear_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:30.964549+00:00
-- url     : https://prove2.me/submissions/a30ad99d-f2f0-4cd8-b7fb-e996f1ac52c9

import Mathlib
import Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper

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

theorem multilinear_value_bound' (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q)
    (inp : ℕ → ℝ) (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) := by
  have h2Q : (1 : ℝ) ≤ 2 * Q := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → (2 * Q) ^ a ≤ (2 * Q) ^ b := fun a b h => pow_le_pow_right₀ h2Q h
  have hpos : ∀ a : ℕ, 0 ≤ (2 * Q) ^ a := fun a => by positivity
  have key : ∀ j, j < C.gates.length → |(C.values inp).getD j 0| ≤ (2 * Q) ^ mcount C j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hargs := (hW.1 j hj).2
      rw [ml_vstep C inp j _ (gate_some C j hj) hargs]
      have hm1 := mcount_pos C j
      rcases hML j hj with ⟨k, hk⟩ | ⟨q, hq⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab, hd⟩
      · rw [hk]; simp only [Gate.eval]
        calc |inp k| ≤ 1 := hinp k
          _ ≤ (2 * Q) ^ mcount C j := one_le_pow₀ h2Q
      · rw [hq]; simp only [Gate.eval]
        have hmem : Gate.const q ∈ C.gates := hq ▸ List.getElem_mem hj
        calc |(q : ℝ)| ≤ Q := hQ q hmem
          _ ≤ 2 * Q := by linarith
          _ = (2 * Q) ^ 1 := (pow_one _).symm
          _ ≤ (2 * Q) ^ mcount C j := hmono _ _ hm1
      · obtain ⟨ha, hb, hT⟩ := lf_bin C hW j a b hj _ hab rfl
        rw [hab]; simp only [Gate.eval]
        have h1 := ih a ha (by omega)
        have h2 := ih b hb (by omega)
        have m1 := mcount_sub C j a ha (hT ▸ Finset.subset_union_left)
        have m2 := mcount_sub C j b hb (hT ▸ Finset.subset_union_right)
        have e1 := hmono _ _ m1
        have e2 := hmono _ _ m2
        rw [pow_succ] at e1 e2
        have hp := hpos (mcount C a)
        have hp2 := hpos (mcount C b)
        calc |(C.values inp).getD a 0 + (C.values inp).getD b 0|
            ≤ |(C.values inp).getD a 0| + |(C.values inp).getD b 0| := abs_add_le _ _
          _ ≤ (2 * Q) ^ mcount C a + (2 * Q) ^ mcount C b := add_le_add h1 h2
          _ ≤ (2 * Q) ^ mcount C j := by
            have : (2 * Q) ^ mcount C a * 2 ≤ (2 * Q) ^ mcount C a * (2 * Q) :=
              mul_le_mul_of_nonneg_left (by linarith) hp
            have : (2 * Q) ^ mcount C b * 2 ≤ (2 * Q) ^ mcount C b * (2 * Q) :=
              mul_le_mul_of_nonneg_left (by linarith) hp2
            linarith
      · obtain ⟨ha, hb, hT⟩ := lf_bin C hW j a b hj _ hab rfl
        rw [hab]; simp only [Gate.eval]
        have h1 := ih a ha (by omega)
        have h2 := ih b hb (by omega)
        have m := mcount_mul C hW j a b hj ha hb hT hd
        rw [abs_mul]
        calc |(C.values inp).getD a 0| * |(C.values inp).getD b 0|
            ≤ (2 * Q) ^ mcount C a * (2 * Q) ^ mcount C b :=
              mul_le_mul h1 h2 (abs_nonneg _) (hpos _)
          _ = (2 * Q) ^ (mcount C a + mcount C b) := (pow_add _ _ _).symm
          _ ≤ (2 * Q) ^ mcount C j := hmono _ _ (by omega)
  by_cases hj : j < C.gates.length
  · exact (key j hj).trans (hmono _ _ (mcount_le C j))
  · have : (C.values inp).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ml_len]; omega)]
      rfl
    rw [this, abs_zero]; exact hpos _

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (hW : C.WellFormed) (hML : C.IsMultilinearPaper)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q)
    (inp : ℕ → ℝ) (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) :=
  ProperEqExtensive.Sec22.multilinear_value_bound' C hW hML Q hQ1 hQ inp hinp j
