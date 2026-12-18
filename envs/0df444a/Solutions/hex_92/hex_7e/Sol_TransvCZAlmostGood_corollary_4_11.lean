-- Prove2me | solution 1 for TransvCZAlmostGood.corollary_4_11
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T07:27:39.421255+00:00
-- url     : https://prove2.me/submissions/f7760460-f9c3-4871-891f-03673d151d24

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

open TransvCZAlmostGood

namespace TCZ411

open RandProdExp.TwoSided

lemma rs_zero {n : ℕ} (x : Fin n → ZMod 2) : rsCode x 0 = ⊥ := by
  unfold rsCode
  rw [Set.range_eq_empty, Submodule.span_empty]

lemma schur_bot {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : schur C ⊥ = ⊥ := by
  unfold schur
  rw [Submodule.span_eq_bot]
  rintro v ⟨c, _, d, hd, rfl⟩
  rw [Submodule.mem_bot] at hd
  subst hd
  funext a; simp

lemma schurPow_one_bot {n : ℕ} : schurPow (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) 1 = ⊥ := by
  show schur (schurPow ⊥ 0) ⊥ = ⊥
  exact schur_bot _

lemma pt_eq (y z : Fin 2 → Fin 1) : z = y := Subsingleton.elim z y

lemma hext_ok (M : Set (Fin 2 → Fin 1)) :
    Extendable M (fun _ : Fin 2 => rsCode (fun _ : Fin 1 => (0 : ZMod 2)) 0) := by
  intro f hf
  refine ⟨0, Submodule.zero_mem _, fun y hy => ?_⟩
  have hline : axisLine (0 : Fin 2) y ⊆ M := by
    intro z _; rw [pt_eq y z]; exact hy
  have h := hf.2 0 y hline
  rw [rs_zero, Submodule.mem_bot] at h
  have h2 := congrFun h (y 0)
  simp only [restrictLine, Function.update_eq_self, Pi.zero_apply] at h2
  rw [h2]; rfl

lemma dual_bot_top {n : ℕ} (v : Fin n → ZMod 2) :
    v ∈ GoodQLTC.dualCode (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  intro w hw
  rw [Submodule.mem_bot] at hw
  rw [hw, zero_dotProduct]

lemma lineWeight_pos (a : (Fin 2 → Fin 1) → ZMod 2) (i : Fin 2) (y : Fin 2 → Fin 1)
    (hy : a y ≠ 0) : 1 ≤ lineWeight a i := by
  unfold lineWeight
  have hne : {ℓ : Set (Fin 2 → Fin 1) | ∃ x, ℓ = axisLine i x ∧ ∃ y ∈ ℓ, a y ≠ 0}.Nonempty :=
    ⟨axisLine i y, y, rfl, y, fun k _ => rfl, hy⟩
  have := (Set.ncard_pos (Set.toFinite _)).mpr hne
  omega

lemma hw_one : hammingWeight (fun _ : Fin 2 → Fin 1 => (1 : ZMod 2)) = 1 := by
  unfold hammingWeight
  have : {y : Fin 2 → Fin 1 | (fun _ : Fin 2 → Fin 1 => (1 : ZMod 2)) y ≠ 0} = Set.univ := by
    ext y; simp
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

end TCZ411

open RandProdExp.TwoSided in
theorem solution : ¬ (∀ {F : Type} [Field F] [Fintype F] [CharP F 2] (t r n : ℕ) (ht : 2 ≤ t)
    (hr : 1 ≤ r) (x : Fin t → Fin n → F) (hx : ∀ i, Function.Injective (x i)) (m : Fin t → ℕ)
    (hm : ∀ i, 2 * r * m i ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hext : ∀ M : Set (Fin t → Fin n), EpsClosed ε M → Extendable M (fun i => rsCode (x i) (m i))),
    (∀ b : Fin t → Bool, IsProductExpanding (ε ^ t / (t * (2 * t + 1) ^ t))
      (fun i => codeOrDual (b i) (schurPow (rsCode (x i) (m i)) r))) ∧
    ∀ k : Fin t → Fin 4, IsProductExpanding (ε ^ t / (t * (2 * t + 1) ^ t))
      (fun i => ![rsCode (x i) (m i), GoodQLTC.dualCode (rsCode (x i) (m i)),
        schurPow (rsCode (x i) (m i)) r,
        GoodQLTC.dualCode (schurPow (rsCode (x i) (m i)) r)] (k i))) := by
  intro H
  have h := (H (F := ZMod 2) 2 1 1 le_rfl le_rfl (fun _ _ => (0 : ZMod 2))
    (fun _ a b _ => Subsingleton.elim a b) (fun _ => 0) (fun _ => by norm_num) 8 (by norm_num)
    (fun M _ => TCZ411.hext_ok M)).1 (fun _ => true)
  set x0 : (Fin 2 → Fin 1) → ZMod 2 := fun _ => 1 with hx0
  have hmem : x0 ∈ checkProduct (fun i : Fin 2 => codeOrDual ((fun _ => true) i)
      (schurPow (rsCode ((fun _ _ => (0 : ZMod 2)) i) ((fun _ => 0) i)) 1)) := by
    apply Submodule.mem_iSup_of_mem (0 : Fin 2)
    intro y
    simp only [codeOrDual, if_true]
    rw [TCZ411.rs_zero, TCZ411.schurPow_one_bot]
    exact TCZ411.dual_bot_top _
  obtain ⟨a, _, hsum, hineq⟩ := h x0 hmem
  have hw : hammingWeight x0 = 1 := TCZ411.hw_one
  rw [hw] at hineq
  set y : Fin 2 → Fin 1 := fun _ => 0
  have hy : a 0 y + a 1 y = 1 := by
    have := congrFun hsum y
    rw [Fin.sum_univ_two] at this
    simp only [Pi.add_apply] at this
    rw [← this]
  have hpos : 1 ≤ ∑ i, (lineWeight (a i) i : ℝ) := by
    rw [Fin.sum_univ_two]
    by_cases h0 : a 0 y = 0
    · have h1 : a 1 y ≠ 0 := by rw [h0, zero_add] at hy; rw [hy]; exact one_ne_zero
      have := TCZ411.lineWeight_pos (a 1) 1 y h1
      have : (1 : ℝ) ≤ (lineWeight (a 1) 1 : ℝ) := by exact_mod_cast this
      have : (0 : ℝ) ≤ (lineWeight (a 0) 0 : ℝ) := Nat.cast_nonneg _
      linarith
    · have := TCZ411.lineWeight_pos (a 0) 0 y h0
      have : (1 : ℝ) ≤ (lineWeight (a 0) 0 : ℝ) := by exact_mod_cast this
      have : (0 : ℝ) ≤ (lineWeight (a 1) 1 : ℝ) := Nat.cast_nonneg _
      linarith
  have hν : (8 : ℝ) ^ 2 / ((2 : ℕ) * (2 * (2 : ℕ) + 1) ^ 2) = 32 / 25 := by norm_num
  rw [hν] at hineq
  push_cast at hineq
  nlinarith
