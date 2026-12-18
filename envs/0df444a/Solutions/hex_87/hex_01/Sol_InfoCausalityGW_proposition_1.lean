-- Prove2me | solution 1 for InfoCausalityGW.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:10:17.508182+00:00
-- url     : https://prove2.me/submissions/7b9ec9d3-cf75-4001-9215-5f99cadd4e04

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.Prop1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- The deterministic extension `E_{α,β}(a, b | x, y) = [∀ i, a_i = α(x_i)] [b = β(y)]`. -/
noncomputable def detExt (n : ℕ) (α : IA → OA) (β : IB → OB) : ExtBehavior n IA IB OA OB :=
  fun a b x y => (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0)

lemma sum_det {n : ℕ} (f : Fin (n + 1) → IA) (α : IA → OA) (g : (Fin (n + 1) → OA) → ℝ) :
    ∑ a : Fin (n + 1) → OA, (if ∀ i, a i = α (f i) then (1 : ℝ) else 0) * g a =
      g (fun i => α (f i)) := by
  have h : ∀ a : Fin (n + 1) → OA, (∀ i, a i = α (f i)) ↔ a = fun i => α (f i) :=
    fun a => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma det_ext (n : ℕ) (α : IA → OA) (β : IB → OB) :
    IsSymNSExtension (detExt n α β) (detBehavior α β) := by
  unfold detExt
  refine ⟨⟨fun a b x y => ?_, fun x y => ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_det x α (fun _ => (1 : ℝ))]
  · intro S x x' hxx' a₀ b y
    have hrw : ∀ (z : Fin (n + 1) → IA) (a : Fin (n + 1) → OA),
        (if ∀ i ∈ S, a i = a₀ i then
          (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0) else 0) =
        (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) *
          ((if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0)) := by
      intro z a
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => (if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0)),
      sum_det x' α (fun a => (if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0))]
    have : (∀ i ∈ S, α (x i) = a₀ i) ↔ (∀ i ∈ S, α (x' i) = a₀ i) := by
      constructor
      · intro h i hi; rw [← hxx' i hi]; exact h i hi
      · intro h i hi; rw [hxx' i hi]; exact h i hi
    simp only [this]
  · intro S x x' hxx' a₀ y y'
    have hrw : ∀ (z : Fin (n + 1) → IA) (w : IB) (a : Fin (n + 1) → OA),
        (if ∀ i ∈ S, a i = a₀ i then ∑ b : OB,
          (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if b = β w then 1 else 0) else 0) =
        (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if ∀ i ∈ S, a i = a₀ i then 1 else 0) := by
      intro z w a
      simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => if ∀ i ∈ S, a i = a₀ i then 1 else 0),
      sum_det x' α (fun a => if ∀ i ∈ S, a i = a₀ i then 1 else 0)]
    have : (∀ i ∈ S, α (x i) = a₀ i) ↔ (∀ i ∈ S, α (x' i) = a₀ i) := by
      constructor
      · intro h i hi; rw [← hxx' i hi]; exact h i hi
      · intro h i hi; rw [hxx' i hi]; exact h i hi
    simp only [this]
  · intro σ a b x y
    have : (∀ i, (a ∘ σ) i = α ((x ∘ σ) i)) ↔ ∀ i, a i = α (x i) := by
      constructor
      · intro h j
        have := h (σ.symm j)
        simpa using this
      · intro h i
        exact h (σ i)
    simp only [this]
  · intro a₀ b x y
    have hrw : ∀ a : Fin (n + 1) → OA,
        (if a 0 = a₀ then
          (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0) else 0) =
        (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) *
          ((if a 0 = a₀ then 1 else 0) * (if b = β y then 1 else 0)) := by
      intro a
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => (if a 0 = a₀ then 1 else 0) * (if b = β y then 1 else 0))]
    simp only [detBehavior, eq_comm]

lemma ite_sum_zero {K : Type} [Fintype K] (p : Prop) [Decidable p] (f : K → ℝ) :
    (if p then ∑ k, f k else 0) = ∑ k, (if p then f k else 0) := by
  split_ifs <;> simp

lemma ite_mul_zero' (p : Prop) [Decidable p] (c e : ℝ) :
    (if p then c * e else 0) = c * (if p then e else 0) := by
  split_ifs <;> simp

/-- A signed combination `∑ c_k E_{α_k, β_k}` with `∑ c_k = 1` which is nonnegative is a
symmetric non-signalling extension of `∑ c_k D_{α_k, β_k}`. -/
lemma signed_ext {K : Type} [Fintype K] (n : ℕ) (c : K → ℝ) (hc : ∑ k, c k = 1)
    (α : K → IA → OA) (β : K → IB → OB)
    (hnn : ∀ a b x y, 0 ≤ ∑ k, c k * detExt n (α k) (β k) a b x y) :
    IsSymNSExtension (fun a b x y => ∑ k, c k * detExt n (α k) (β k) a b x y)
      (fun a b x y => ∑ k, c k * detBehavior (α k) (β k) a b x y) := by
  have hE := fun k => det_ext n (α k) (β k)
  refine ⟨⟨hnn, fun x y => ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : ∀ k, ∑ a, ∑ b, detExt n (α k) (β k) a b x y = 1 := fun k => (hE k).1.2.1 x y
    calc ∑ a, ∑ b, ∑ k, c k * detExt n (α k) (β k) a b x y
        = ∑ k, c k * ∑ a, ∑ b, detExt n (α k) (β k) a b x y := by
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = 1 := by simp only [h1, mul_one, hc]
  · intro S x x' hxx' a₀ b y
    simp only [ite_sum_zero, ite_mul_zero']
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a k => c k * if ∀ i ∈ S, a i = a₀ i then detExt n (α k) (β k) a b x' y else 0)]
    simp only [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hE k).1.2.2.1 S x x' hxx' a₀ b y]
  · intro S x x' hxx' a₀ y y'
    have key : ∀ (z : Fin (n + 1) → IA) (w : IB),
        (∑ a, if ∀ i ∈ S, a i = a₀ i then ∑ b, ∑ k, c k * detExt n (α k) (β k) a b z w else 0) =
          ∑ k, c k * ∑ a, if ∀ i ∈ S, a i = a₀ i then ∑ b, detExt n (α k) (β k) a b z w
            else 0 := by
      intro z w
      calc (∑ a, if ∀ i ∈ S, a i = a₀ i then ∑ b, ∑ k, c k * detExt n (α k) (β k) a b z w
            else 0)
          = ∑ a, ∑ k, c k * (if ∀ i ∈ S, a i = a₀ i then ∑ b, detExt n (α k) (β k) a b z w
              else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs
            · rw [Finset.sum_comm]
              simp only [Finset.mul_sum]
            · simp
        _ = _ := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
    rw [key x y, key x' y']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hE k).1.2.2.2 S x x' hxx' a₀ y y']
  · intro σ a b x y
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hE k).2.1 σ a b x y]
  · intro a₀ b x y
    simp only [ite_sum_zero, ite_mul_zero']
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hE k).2.2 a₀ b x y]


/-! ### The behaviour `P_m` -/

/-- Pigeonhole: some label in `{0, …, m}` avoids `k + 1 ≤ m` given values. -/
lemma exists_absent (m k : ℕ) (hk : k + 1 ≤ m) (f : Fin k → ℕ) (z : ℕ) :
    ∃ l : Fin (m + 1), (∀ i, l.val ≠ f i) ∧ l.val ≠ z := by
  have hT : (Finset.univ.image f ∪ {z}).card < (Finset.range (m + 1)).card := by
    have h1 := Finset.card_union_le (Finset.univ.image f) {z}
    have h2 : (Finset.univ.image f).card ≤ k := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f)
      simpa using this
    simp only [Finset.card_singleton, Finset.card_range] at h1 ⊢
    omega
  obtain ⟨e, he, heT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  refine ⟨⟨e, Finset.mem_range.mp he⟩, fun i h => heT ?_, fun h => heT ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact Or.inl ⟨i, h.symm⟩
  · simp only [Finset.mem_union, Finset.mem_singleton]
    exact Or.inr h

/-- The weights of the decomposition: `+1/m` for each label, `-1/m` for the absent-label
correction. -/
noncomputable def cw (m : ℕ) : Option (Fin (m + 1)) → ℝ
  | none => -(1 / (m : ℝ))
  | some _ => 1 / (m : ℝ)

/-- Alice's responses `a_λ(x) = [λ = x]` (labels `0, …, m`; Alice's input `x` has label `x`). -/
def aw (m : ℕ) : Option (Fin (m + 1)) → Fin m → Fin 2
  | none => fun _ => 0
  | some l => fun x => if l.val = x.val then 1 else 0

/-- Bob's responses `b_λ(y) = [λ ≠ m - y]` (Bob's input `y` has label `m - y`). -/
def bw (m : ℕ) : Option (Fin (m + 1)) → Fin m → Fin 2
  | none => fun _ => 1
  | some l => fun y => if l.val = m - y.val then 0 else 1

lemma cw_sum (m : ℕ) (hm : 2 ≤ m) : ∑ k, cw m k = 1 := by
  rw [Fintype.sum_option]
  simp only [cw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

lemma i1 (c : Prop) [Decidable c] :
    (if (1 : Fin 2) = (if c then 1 else 0) then (1 : ℝ) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp_all
lemma i0 (c : Prop) [Decidable c] :
    (if (0 : Fin 2) = (if c then 1 else 0) then (1 : ℝ) else 0) = if c then 0 else 1 := by
  split_ifs <;> simp_all
lemma j0 (c : Prop) [Decidable c] :
    (if (0 : Fin 2) = (if c then 0 else 1) then (1 : ℝ) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp_all
lemma j1 (c : Prop) [Decidable c] :
    (if (1 : Fin 2) = (if c then 0 else 1) then (1 : ℝ) else 0) = if c then 0 else 1 := by
  split_ifs <;> simp_all

lemma sum_pp {N : ℕ} (X Y : Fin N) :
    ∑ l : Fin N, (if l = X then (1 : ℝ) else 0) * (if l = Y then 1 else 0) =
      if X = Y then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sum_pn {N : ℕ} (X Y : Fin N) :
    ∑ l : Fin N, (if l = X then (1 : ℝ) else 0) * (if l = Y then 0 else 1) =
      if X = Y then 0 else 1 := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sum_np {N : ℕ} (X Y : Fin N) :
    ∑ l : Fin N, (if l = X then (0 : ℝ) else 1) * (if l = Y then 1 else 0) =
      if X = Y then 0 else 1 := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : X = Y
  · simp [h]
  · simp [Ne.symm h, h]

lemma sum_nn {N : ℕ} (X Y : Fin N) :
    ∑ l : Fin N, (if l = X then (0 : ℝ) else 1) * (if l = Y then 0 else 1) =
      (N : ℝ) - 2 + (if X = Y then 1 else 0) := by
  have h : ∀ l : Fin N, (if l = X then (0 : ℝ) else 1) * (if l = Y then 0 else 1) =
      1 - (if l = X then 1 else 0) - (if l = Y then 1 else 0) +
        (if l = X then (1 : ℝ) else 0) * (if l = Y then 1 else 0) := by
    intro l
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pp, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- `P_m = (1/m) ∑_λ D_{a_λ, b_λ} - (1/m) D_{0,1}`. -/
lemma Pm_decomp (m : ℕ) (hm : 2 ≤ m) (a b : Fin 2) (x y : Fin m) :
    Pm m a b x y = ∑ k, cw m k * detBehavior (aw m k) (bw m k) a b x y := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set X : Fin (m + 1) := ⟨x.val, by omega⟩ with hXdef
  set Y : Fin (m + 1) := ⟨m - y.val, by omega⟩ with hYdef
  have hX : ∀ l : Fin (m + 1), l.val = x.val ↔ l = X := fun l => by rw [Fin.ext_iff]
  have hY : ∀ l : Fin (m + 1), l.val = m - y.val ↔ l = Y := fun l => by rw [Fin.ext_iff]
  have hc : (x.val + 1) + (y.val + 1) = m + 2 ↔ X = Y := by
    rw [Fin.ext_iff]
    simp only [hXdef, hYdef]
    omega
  rw [Fintype.sum_option]
  simp only [cw, aw, bw, detBehavior, hX, hY]
  rw [← Finset.mul_sum]
  unfold Pm
  simp only [hc]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, i0, j0, sum_np]
    by_cases h : X = Y
    · simp only [h, if_true]; norm_num
    · simp only [h, if_false]; norm_num
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, i0, j1, sum_nn, Fintype.card_fin]
    by_cases h : X = Y
    · simp only [h, if_true]; norm_num; field_simp; push_cast; ring
    · simp only [h, if_false]; norm_num; field_simp; push_cast; ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, i1, j0, sum_pp]
    by_cases h : X = Y
    · simp only [h, if_true]; norm_num
    · simp only [h, if_false]; norm_num
  · simp only [Fin.mk_one, Fin.isValue, i1, j1, sum_pn]
    by_cases h : X = Y
    · simp only [h, if_true]; norm_num
    · simp only [h, if_false]; norm_num


/-! ### Nonnegativity of the two extensions -/

lemma detExt_nonneg {n : ℕ} (α : IA → OA) (β : IB → OB) (a : Fin (n + 1) → OA) (b : OB)
    (x : Fin (n + 1) → IA) (y : IB) : 0 ≤ detExt n α β a b x y := by
  unfold detExt
  split_ifs <;> norm_num

lemma nonneg_of_absent {m n : ℕ} {I1 I2 O1 O2 : Type} [Fintype I1] [Fintype I2] [Fintype O1]
    [Fintype O2] (α : Option (Fin (m + 1)) → I1 → O1) (β : Option (Fin (m + 1)) → I2 → O2)
    (a : Fin (n + 1) → O1) (b : O2) (x : Fin (n + 1) → I1) (y : I2) (l : Fin (m + 1))
    (hl : detExt n (α (some l)) (β (some l)) a b x y = detExt n (α none) (β none) a b x y) :
    0 ≤ ∑ k, cw m k * detExt n (α k) (β k) a b x y := by
  rw [Fintype.sum_option]
  have hle : (1 / (m : ℝ)) * detExt n (α (some l)) (β (some l)) a b x y ≤
      ∑ l' : Fin (m + 1), cw m (some l') * detExt n (α (some l')) (β (some l')) a b x y := by
    refine Finset.single_le_sum (f := fun l' : Fin (m + 1) =>
      cw m (some l') * detExt n (α (some l')) (β (some l')) a b x y) (fun l' _ => ?_)
      (Finset.mem_univ l)
    exact mul_nonneg (by simp only [cw]; positivity) (detExt_nonneg _ _ _ _ _ _)
  rw [hl] at hle
  simp only [cw] at hle ⊢
  linarith

lemma nnA (m : ℕ) (hm : 2 ≤ m) (a : Fin (m - 2 + 1) → Fin 2) (b : Fin 2)
    (x : Fin (m - 2 + 1) → Fin m) (y : Fin m) :
    0 ≤ ∑ k, cw m k * detExt (m - 2) (aw m k) (bw m k) a b x y := by
  obtain ⟨l, hl1, hl2⟩ := exists_absent m (m - 2 + 1) (by omega) (fun i => (x i).val) (m - y.val)
  refine nonneg_of_absent (aw m) (bw m) a b x y l ?_
  have h1 : ∀ i, aw m (some l) (x i) = 0 := fun i => by simp [aw, hl1 i]
  have h2 : bw m (some l) y = 1 := by simp [bw, hl2]
  unfold detExt
  simp only [h1, h2]
  congr

lemma nnB (m : ℕ) (hm : 2 ≤ m) (b : Fin (m - 2 + 1) → Fin 2) (a : Fin 2)
    (y : Fin (m - 2 + 1) → Fin m) (x : Fin m) :
    0 ≤ ∑ k, cw m k * detExt (m - 2) (bw m k) (aw m k) b a y x := by
  obtain ⟨l, hl1, hl2⟩ :=
    exists_absent m (m - 2 + 1) (by omega) (fun j => m - (y j).val) x.val
  refine nonneg_of_absent (bw m) (aw m) b a y x l ?_
  have h1 : ∀ j, bw m (some l) (y j) = 1 := fun j => by simp [bw, hl1 j]
  have h2 : aw m (some l) x = 0 := by simp [aw, hl2]
  unfold detExt
  simp only [h1, h2]
  congr

lemma Pm_mem_GW (m : ℕ) (hm : 2 ≤ m) :
    Pm m ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))) := by
  have hA := signed_ext (m - 2) (cw m) (cw_sum m hm) (aw m) (bw m) (nnA m hm)
  have hB := signed_ext (m - 2) (cw m) (cw_sum m hm) (bw m) (aw m) (nnB m hm)
  have hPA : (fun a b x y => ∑ k, cw m k * detBehavior (aw m k) (bw m k) a b x y :
      Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) = Pm m := by
    funext a b x y
    exact (Pm_decomp m hm a b x y).symm
  have hPB : (fun b a y x => ∑ k, cw m k * detBehavior (bw m k) (aw m k) b a y x :
      Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) = (Pm m).swap := by
    funext b a y x
    simp only [Behavior.swap]
    rw [Pm_decomp m hm a b x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [detBehavior, mul_comm]
  rw [hPA] at hA
  rw [hPB] at hB
  exact ⟨⟨_, hA⟩, ⟨_, hB⟩⟩

/-! ### The value `I_mm22(P_m) = 1/m` -/

lemma PmB' (m : ℕ) (x y : Fin m) : ∑ a, Pm m a 0 x y = 1 / (m : ℝ) := by
  rw [Fin.sum_univ_two]
  unfold Pm
  by_cases h : (x.val + 1) + (y.val + 1) = m + 2
  · simp [h]
  · simp [h]

lemma PmA0 (m : ℕ) (x y : Fin m) : ∑ b, Pm m 0 b x y = ((m : ℝ) - 1) / m := by
  rw [Fin.sum_univ_two]
  unfold Pm
  by_cases h : (x.val + 1) + (y.val + 1) = m + 2
  · simp [h]
  · simp [h]
    ring

lemma coeff_P00 (m : ℕ) (x y : Fin m) :
    coeffM m (x.val + 1) (y.val + 1) * Pm m 0 0 x y =
      if x.val + y.val + 1 ≤ m then 1 / (m : ℝ) else 0 := by
  unfold coeffM Pm
  by_cases h1 : x.val + 1 + (y.val + 1) ≤ m + 1
  · have h2 : ¬ (x.val + 1 + (y.val + 1) = m + 2) := by omega
    have h3 : x.val + y.val + 1 ≤ m := by omega
    simp only [h1, h2, h3, if_true, if_false]
    simp
  · by_cases h2 : x.val + 1 + (y.val + 1) = m + 2
    · have h3 : ¬ (x.val + y.val + 1 ≤ m) := by omega
      simp only [h1, h2, h3, if_true, if_false]
      simp
    · have h3 : ¬ (x.val + y.val + 1 ≤ m) := by omega
      simp only [h1, h2, h3, if_true, if_false]
      simp

lemma inner_count (m : ℕ) (y : Fin m) :
    ∑ x : Fin m, (if x.val + y.val + 1 ≤ m then 1 / (m : ℝ) else 0) =
      ((m : ℝ) - y.val) * (1 / m) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + y.val + 1 ≤ m then 1 / (m : ℝ) else 0) m]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.range m).filter (fun i => i + y.val + 1 ≤ m) = Finset.range (m - y.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := y.isLt
    omega
  rw [this, Finset.card_range, Nat.cast_sub y.isLt.le]

lemma Imm22_Pm (m : ℕ) (hm : 2 ≤ m) : Imm22 m (Pm m) = 1 / m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hpos : 0 < m := by omega
  unfold Imm22
  rw [dif_pos hpos]
  simp only [coeff_P00]
  rw [Finset.sum_comm]
  simp only [inner_count]
  have hB : ∀ y : Fin m, margB (Pm m) 0 y = 1 / m := by
    intro y
    unfold margB
    simp only [PmB', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hA : margA (Pm m) 0 ⟨0, hpos⟩ = ((m : ℝ) - 1) / m := by
    unfold margA
    simp only [PmA0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [hB, hA]
  rw [← Finset.sum_sub_distrib]
  have : ∀ y : Fin m, ((m : ℝ) - y.val) * (1 / m) - ((m : ℝ) - (y.val + 1)) * (1 / m) =
      1 / m := by
    intro y
    ring
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end InfoCausalityGW.Prop1

open InfoCausalityGW.Prop1

/-- **Proposition 1** (arXiv:2610.06604v1, p. 8). For every `m ≥ 2`, the behaviour `P_m` of (40) in
the `(m, m, 2, 2)` Bell scenario belongs to `GW_{m−2}` and attains `I_mm22(P_m) = 1/m`. -/
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    Pm m ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))) ∧
    Imm22 m (Pm m) = 1 / m :=
  ⟨Pm_mem_GW m hm, Imm22_Pm m hm⟩
