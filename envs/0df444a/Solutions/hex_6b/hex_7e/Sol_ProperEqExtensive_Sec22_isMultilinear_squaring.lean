-- Prove2me | solution 1 for ProperEqExtensive.Sec22.isMultilinear_squaring
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:30.951132+00:00
-- url     : https://prove2.me/submissions/68de5936-2f1f-4147-9c44-7b9824eac761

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

/-- Repeated squaring of the constant `2`. -/
def sqC (n : ℕ) : Circuit :=
  ⟨0, Gate.const 2 :: (List.range n).map (fun i => Gate.mul i i), [n]⟩

theorem sqC_len (n : ℕ) : (sqC n).gates.length = n + 1 := by simp [sqC]

theorem sqC_get0 (n : ℕ) : (sqC n).gates[0]? = some (Gate.const 2) := by simp [sqC]

theorem sqC_getS (n i : ℕ) (hi : i < n) : (sqC n).gates[i + 1]? = some (Gate.mul i i) := by
  simp [sqC, List.getElem?_map, List.getElem?_range hi]

theorem sqC_cases (n j : ℕ) (hj : j < n + 1) :
    (j = 0 ∧ (sqC n).gates[j]? = some (Gate.const 2)) ∨
      ∃ i, i < n ∧ j = i + 1 ∧ (sqC n).gates[j]? = some (Gate.mul i i) := by
  rcases j with _ | i
  · exact Or.inl ⟨rfl, sqC_get0 n⟩
  · exact Or.inr ⟨i, by omega, rfl, sqC_getS n i (by omega)⟩

theorem sqC_wf (n : ℕ) : (sqC n).WellFormed := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' : j < n + 1 := by rwa [sqC_len] at hj
    have hg : (sqC n).gates[j]? = some (sqC n).gates[j] := List.getElem?_eq_getElem hj
    rcases sqC_cases n j hj' with ⟨-, h⟩ | ⟨i, -, rfl, h⟩
    · rw [← Option.some_inj.1 (h.symm.trans hg)]
      simp [Gate.args]
    · rw [← Option.some_inj.1 (h.symm.trans hg)]
      simp [Gate.args]
  · intro o ho; simp [sqC] at ho; subst ho; simp [sqC]

theorem sqC_args (n j : ℕ) (g : Gate) (hg : (sqC n).gates[j]? = some g) : ∀ a ∈ g.args, a < j := by
  have hj : j < n + 1 := by
    have := (List.getElem?_eq_some_iff.1 hg).1; rwa [sqC_len] at this
  rcases sqC_cases n j hj with ⟨-, h⟩ | ⟨i, -, rfl, h⟩
  · rw [h] at hg; cases hg; simp [Gate.args]
  · rw [h] at hg; cases hg; simp [Gate.args]

theorem sqC_supp (n j : ℕ) (hj : j < n + 1) : (sqC n).supports.getD j ∅ = ∅ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases sqC_cases n j hj with ⟨-, h⟩ | ⟨i, hi, rfl, h⟩
    · rw [ml_sstep _ j _ h (sqC_args n j _ h)]; rfl
    · rw [ml_sstep _ _ _ h (sqC_args n _ _ h)]
      have := ih i (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD] at this
      simp [Gate.supp, Gate.args, this]

theorem sqC_val (n : ℕ) (inp : ℕ → ℝ) (j : ℕ) (hj : j < n + 1) :
    ((sqC n).values inp).getD j 0 = 2 ^ 2 ^ j := by
  induction j with
  | zero => rw [ml_vstep _ inp 0 _ (sqC_get0 n) (sqC_args n 0 _ (sqC_get0 n))]; simp [Gate.eval]
  | succ i ih =>
    have h := sqC_getS n i (by omega)
    rw [ml_vstep _ inp _ _ h (sqC_args n _ _ h)]
    simp only [Gate.eval]
    rw [ih (by omega), ← pow_add, pow_succ]
    ring_nf

theorem isMultilinear_squaring' (n : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.nIn = 0 ∧ C.gates.length = n + 1 ∧
      (∀ q : ℚ, Gate.const q ∈ C.gates → q = 2) ∧ (∀ blk : ℕ → ℕ, C.IsMultilinear blk) ∧
      (n ≠ 0 → ¬ C.IsMultilinearPaper) ∧
      ∀ inp : ℕ → ℝ, (C.values inp).getD n 0 = 2 ^ 2 ^ n := by
  refine ⟨sqC n, sqC_wf n, rfl, sqC_len n, ?_, ?_, ?_, fun inp => sqC_val n inp n (by omega)⟩
  · intro q hq
    simp [sqC] at hq
    exact hq
  · intro blk j hj
    have hj' : j < n + 1 := by rwa [sqC_len] at hj
    rcases sqC_cases n j hj' with ⟨-, h⟩ | ⟨i, hi, rfl, h⟩
    · exact Or.inr (Or.inl ⟨2, Option.some_inj.1 ((List.getElem?_eq_getElem hj).symm.trans h)⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨i, i, Option.some_inj.1 ((List.getElem?_eq_getElem hj).symm.trans h), ?_⟩))
      rw [sqC_supp n i (by omega)]
      simp
  · intro hn hML
    have h1 := sqC_getS n 0 (by omega)
    have hj : 1 < (sqC n).gates.length := by rw [sqC_len]; omega
    have hg1 : (sqC n).gates[1] = Gate.mul 0 0 :=
      Option.some_inj.1 ((List.getElem?_eq_getElem hj).symm.trans h1)
    have hT : (sqC n).leafSupports.getD 0 ∅ = {Sum.inr 0} := by
      rw [lf_step _ 0 _ (sqC_get0 n) (sqC_args n 0 _ (sqC_get0 n))]; rfl
    rcases hML 1 hj with ⟨k, hk⟩ | ⟨q, hq⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab, hd⟩
    · rw [hg1] at hk; cases hk
    · rw [hg1] at hq; cases hq
    · rw [hg1] at hab; cases hab
    · rw [hg1] at hab; cases hab
      rw [hT] at hd
      simp at hd

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (n : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.nIn = 0 ∧ C.gates.length = n + 1 ∧
      (∀ q : ℚ, Gate.const q ∈ C.gates → q = 2) ∧ (∀ blk : ℕ → ℕ, C.IsMultilinear blk) ∧
      (n ≠ 0 → ¬ C.IsMultilinearPaper) ∧
      ∀ inp : ℕ → ℝ, (C.values inp).getD n 0 = 2 ^ 2 ^ n :=
  ProperEqExtensive.Sec22.isMultilinear_squaring' n
