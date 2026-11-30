-- Prove2me | solution 1 for av_perm_contract_av_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:11:15.695172+00:00
-- url     : https://prove2.me/submissions/dcf2697b-024a-4f17-aab3-18310e6832d4

module
public import Definitions.hex_2d.hex_1a.Def_ForbiddenMatrix_SmallPatterns
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Choose.Basic
public import Definitions.hex_90.hex_42.Def_ForbiddenMatrix_Mathlib_Data_ZMod_Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Qify
public import Definitions.hex_01.hex_f6.Def_ForbiddenMatrix_PermutationPatterns
public import Theorems.hex_43.hex_37.Thm_permPattern_one
public import Theorems.hex_38.hex_96.Thm_permPattern_refl
public import Theorems.hex_9a.hex_7c.Thm_Fin_natCast_val_eq_zmodFinEquiv
public import Theorems.hex_f1.hex_49.Thm_card_interval
public import Theorems.hex_aa.hex_f0.Thm_card_rectPtSet
public import Theorems.hex_91.hex_57.Thm_card_rectPtsetSubsetMatrix
public import Theorems.hex_52.hex_38.Thm_contains_of_isEmpty
public import Theorems.hex_1c.hex_46.Thm_ex_identityPattern_two
public import Theorems.hex_e6.hex_95.Thm_ex_zero
attribute [local simp] Fin.natCast_val_eq_zmodFinEquiv
attribute [local simp] card_rectPtSet
attribute [local simp] card_rectPtsetSubsetMatrix
attribute [local simp] contains_of_isEmpty
attribute [local simp] ex_identityPattern_two
attribute [local simp] ex_zero


attribute [local simp] permPattern_one
attribute [local simp] permPattern_refl
section
@[expose] public section
open Finset Set OrderDual Equiv
variable {k n q : ℕ}
@[simp] private lemma le_mul_div_add_one {n q : ℕ} (p : Fin n) (h : 0 < q) : p < q * (p / q + 1) := by
  rw [Nat.mul_comm]
  exact Nat.lt_mul_of_div_lt (Nat.lt_add_one _) h
@[simp] private lemma card_intervalq (n q i : ℕ) (hn : 0 < n) (hq : q ∣ n) (h : i < n / q) :
    #{a : Fin n | ↑a ∈ Finset.Ico (q * ↑i) (q * (↑i + 1))} = q := by
  have hy : q * (i + 1) ≤ n := by
    observe h1 : q * (n / q - 1) = q * (n / q) - q
    observe h2 : q * (n / q) = n
    observe : i ≤ n / q - 1
    observe h3 : q * i ≤ q * (n / q - 1)
    calc
          q * (i+1)
      _ = q * i + q := rfl
      _ ≤ q * (n / q -1) + q := Nat.add_le_add_right h3 q
      _ = (q * (n / q) - q) + q := Nat.add_right_cancel_iff.mpr h1
      _ = n := by
        rw [h2]
        have : n - q + q = n + q - q := by
          have := Nat.le_of_dvd hn hq
          lia
        rw [this]
        exact Eq.symm (Nat.eq_sub_of_add_eq rfl)
  calc
     #{a : Fin n | ↑a ∈ Finset.Ico (q * ↑i) (q * (↑i + 1))}
      = #(.Ico (q * ↑i) (q * (↑i + 1))) := card_interval (q * i) (q * (i + 1)) hy
     _ = (q * (↑i + 1)) - (q * ↑i) := Nat.card_Ico (q * i) (q * (i + 1))
     _ = q := Nat.sub_eq_of_eq_add' rfl
@[simp] private lemma card_rectPtsetq (n q i j : ℕ) (hq : q ∣ n) (h : i < n / q ∧ j < n / q) :
    #(rectPtsetq n q i j) = q * q := by
  simp only [rectPtsetq]
  convert card_rectPtSet n (q * i) (q * (i+1)) (q * j) (q * (j+1)) _
  · exact Nat.eq_sub_of_add_eq' rfl
  · exact Nat.eq_sub_of_add_eq' rfl
  obtain ⟨hi, hj⟩ := h
  constructor
  · calc
      q * (i+1) ≤ q * (n / q) := Nat.mul_le_mul_left q hi
      _     = n    := Nat.mul_div_cancel' hq
  · calc
      q * (j+1) ≤ q * (n / q) := Nat.mul_le_mul_left q hj
      _     = n    := Nat.mul_div_cancel' hq
set_option backward.isDefEq.respectTransparency false in
@[simp] private lemma card_rectPtsetqMatrix (M : Fin n → Fin n → Prop) (hq : q ∣ n) (i j : ℕ)
    (h : i < n / q ∧ j < n / q) : #(rectPtsetqMatrix M q i j) ≤ q * q := by
  calc
    #(rectPtsetqMatrix M q i j)
    _ ≤ #(rectPtsetq n q i j) := ?_
    _ = q * q := card_rectPtsetq n q i j hq h
  -- proof of the claim
  refine Finset.card_le_card ?_
  simp only [rectPtsetqMatrix, rectPtsetq, Prod.mk.eta]
  intro p h
  simp only [mem_filter, Finset.mem_univ, true_and] at h
  exact h.2
@[simp] private lemma p_to_pq {p : Fin n × Fin n} (hq : q ≠ 0) :
    p ∈ rectPtset n (q * (p.1 / q)) (q * (p.1 / q + 1)) (q * (p.2 / q)) (q * (p.2 / q + 1)) := by
  simp only [rectPtset, Finset.mem_Ico, mem_product, mem_filter, Finset.mem_univ, true_and]
  constructor <;> exact ⟨Nat.mul_div_le .., le_mul_div_add_one _ <| by lia⟩
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset Set OrderDual Equiv
variable {k n q : ℕ}
theorem _root_.solution (q : ℕ) (σ : Perm (Fin k)) (M : Fin n → Fin n → Prop)
    (hM : ¬ Contains (PermPattern σ) M) : ¬ Contains (PermPattern σ) (blkMatrix M q) := by
  by_contra H
  obtain ⟨f, hf, g, hg, h⟩ := H
  simp only [PermPattern, blkMatrix, rectPtsetq, rectPtset, Finset.mem_Ico, mem_product, mem_filter,
    Finset.mem_univ, true_and, forall_eq'] at h
  choose fg hfg using h
  --           . . g (i) . .  |    . . g (σ i) . .
  -- .                         | .
  -- .                         | .
  -- f (σ⁻¹ i)        1        | f i        1
  -- .                         | .
  -- .                         | .
  refine hM ⟨Prod.fst ∘ fg, ?_, Prod.snd ∘ fg ∘ ↑σ⁻¹, ?_, ?_⟩
  · intro a b hab
    obtain ⟨A, ⟨B, ca_ub⟩, C, D⟩ := hfg a
    obtain ⟨E, ⟨cb_lb, F⟩, G, H⟩ := hfg b
    calc
      (fg a).1 < q * (f a + 1) := ca_ub
      _  ≤ q * f b := by gcongr; exact hf hab
      _  ≤ (fg b).1 := cb_lb
  · intro a b hab
    obtain ⟨A, B, C, ca_ub⟩ := hfg (σ⁻¹ a)
    obtain ⟨D, E, cb_lb, F⟩ := hfg (σ⁻¹ b)
    calc
      (fg <| σ⁻¹ a).2 < q * (g a + 1) := by simpa using ca_ub
      _  ≤ q * g b := by gcongr; exact hg hab
      _  ≤ (fg <| σ⁻¹ b).2 := by simpa using cb_lb
  · rintro i j rfl
    simpa using (hfg i).1
