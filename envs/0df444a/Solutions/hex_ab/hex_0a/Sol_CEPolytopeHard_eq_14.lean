-- Prove2me | solution 1 for CEPolytopeHard.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:58:42.915968+00:00
-- url     : https://prove2.me/submissions/caf773f4-7f54-4f46-8714-48b0caa327d2

import Mathlib
import Definitions.hex_99.hex_46.Def_CEPolytopeHard_bern
import Definitions.hex_21.hex_e3.Def_CEPolytopeHard_GCircuit
import Definitions.hex_fb.hex_7a.Def_CEPolytopeHard_gateMap
import Definitions.hex_2c.hex_dd.Def_CEPolytopeHard_circuitMap
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_95.hex_67.Def_CEPolytopeHard_liftG
import Definitions.hex_52.hex_89.Def_CEPolytopeHard_gtilde
set_option autoImplicit false
namespace CEPolytopeHard.E14
open Finset
noncomputable def ML {n : ℕ} (q : Fin n → ℝ) (G : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ξ : Fin n → Bool, (∏ j, (if ξ j then q j else 1 - q j)) * G ξ
lemma ML_zero (q : Fin 0 → ℝ) (G : (Fin 0 → Bool) → ℝ) : ML q G = G Fin.elim0 := by
  simp only [ML, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
lemma ML_succ {n : ℕ} (q : Fin (n + 1) → ℝ) (G : (Fin (n + 1) → Bool) → ℝ) :
    ML q G = q 0 * ML (Fin.tail q) (fun ξ => G (Fin.cons true ξ)) +
      (1 - q 0) * ML (Fin.tail q) (fun ξ => G (Fin.cons false ξ)) := by
  unfold ML
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    if_true, Bool.false_eq_true, if_false, mul_sum, Fin.tail]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring
lemma ML_mem {n : ℕ} (q : Fin n → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) (G : (Fin n → Bool) → ℝ)
    (hG : ∀ ξ, G ξ ∈ Set.Icc (0 : ℝ) 1) : ML q G ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => rw [ML_zero]; exact hG _
  | succ n ih =>
    rw [ML_succ]
    have h1 := ih (Fin.tail q) (fun j => hq j.succ) _ (fun ξ => hG (Fin.cons true ξ))
    have h2 := ih (Fin.tail q) (fun j => hq j.succ) _ (fun ξ => hG (Fin.cons false ξ))
    obtain ⟨a0, a1⟩ := hq 0
    obtain ⟨b0, b1⟩ := h1; obtain ⟨c0, c1⟩ := h2
    constructor <;> nlinarith
lemma ML_lip {n : ℕ} (q q' : Fin n → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    (hq' : ∀ j, q' j ∈ Set.Icc (0 : ℝ) 1) (G : (Fin n → Bool) → ℝ)
    (hG : ∀ ξ, G ξ ∈ Set.Icc (0 : ℝ) 1) : |ML q G - ML q' G| ≤ ∑ j, |q j - q' j| := by
  induction n with
  | zero => simp [ML_zero]
  | succ n ih =>
    rw [ML_succ, ML_succ, Fin.sum_univ_succ]
    set A := ML (Fin.tail q) (fun ξ => G (Fin.cons true ξ))
    set A' := ML (Fin.tail q') (fun ξ => G (Fin.cons true ξ))
    set B := ML (Fin.tail q) (fun ξ => G (Fin.cons false ξ))
    set B' := ML (Fin.tail q') (fun ξ => G (Fin.cons false ξ))
    have hA := ih (Fin.tail q) (Fin.tail q') (fun j => hq j.succ) (fun j => hq' j.succ) _
      (fun ξ => hG (Fin.cons true ξ))
    have hB := ih (Fin.tail q) (Fin.tail q') (fun j => hq j.succ) (fun j => hq' j.succ) _
      (fun ξ => hG (Fin.cons false ξ))
    have mA' := ML_mem (Fin.tail q') (fun j => hq' j.succ) _ (fun ξ => hG (Fin.cons true ξ))
    have mB' := ML_mem (Fin.tail q') (fun j => hq' j.succ) _ (fun ξ => hG (Fin.cons false ξ))
    simp only [Fin.tail] at hA hB
    obtain ⟨a0, a1⟩ := hq 0
    have e : q 0 * A + (1 - q 0) * B - (q' 0 * A' + (1 - q' 0) * B') =
        q 0 * (A - A') + (1 - q 0) * (B - B') + (q 0 - q' 0) * (A' - B') := by ring
    rw [e]
    have hAB : |A' - B'| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [mA'.1, mA'.2, mB'.1, mB'.2]
    calc |q 0 * (A - A') + (1 - q 0) * (B - B') + (q 0 - q' 0) * (A' - B')|
        ≤ |q 0 * (A - A')| + |(1 - q 0) * (B - B')| + |(q 0 - q' 0) * (A' - B')| := abs_add_three _ _ _
      _ = q 0 * |A - A'| + (1 - q 0) * |B - B'| + |q 0 - q' 0| * |A' - B'| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - q 0)]
      _ ≤ q 0 * (∑ j : Fin n, |q j.succ - q' j.succ|) + (1 - q 0) * (∑ j : Fin n, |q j.succ - q' j.succ|)
            + |q 0 - q' 0| * 1 := by
          gcongr
      _ = |q 0 - q' 0| + ∑ j : Fin n, |q j.succ - q' j.succ| := by ring
lemma half (m : ℕ) (a : ℝ) (Φ : ℕ → ℝ) :
    ∑ α : Fin m → Bool, (∏ i, (if α i then a else 1 - a)) * Φ (univ.filter (fun i => α i = true)).card =
      ∑ u ∈ range (m + 1), (m.choose u : ℝ) * a ^ u * (1 - a) ^ (m - u) * Φ u := by
  let e : Finset (Fin m) ≃ (Fin m → Bool) :=
    { toFun := fun S i => decide (i ∈ S)
      invFun := fun α => univ.filter (fun i => α i = true)
      left_inv := fun S => by ext i; simp
      right_inv := fun α => by funext i; simp }
  rw [← e.sum_comp]
  have : ∀ S : Finset (Fin m), (∏ i, (if e S i then a else 1 - a)) *
      Φ (univ.filter (fun i => e S i = true)).card = a ^ S.card * (1 - a) ^ (m - S.card) * Φ S.card := by
    intro S
    have hf : univ.filter (fun i => e S i = true) = S := by ext i; simp [e]
    rw [hf]
    congr 1
    simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq]
    rw [prod_ite, prod_const, prod_const]
    congr 2
    · congr 1; ext i; simp
    · rw [Finset.filter_not, card_sdiff_of_subset (by intro i hi; simp at hi ⊢)]
      simp
  rw [Fintype.sum_congr _ _ this]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun u => a ^ u * (1 - a) ^ (m - u) * Φ u)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring
end CEPolytopeHard.E14
namespace CEPolytopeHard.E14
open Finset CEPolytopeHard
noncomputable def eSplit (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
  finSumFinEquiv.trans (finCongr (two_mul p).symm)
lemma eSplit_inl (p : ℕ) (i : Fin p) : ((eSplit p) (Sum.inl i)).val = i.val := by
  simp [eSplit]
lemma eSplit_inr (p : ℕ) (i : Fin p) : ((eSplit p) (Sum.inr i)).val = p + i.val := by
  simp [eSplit]; omega
noncomputable def ESplit (p : ℕ) : (Fin p → Bool) × (Fin p → Bool) ≃ (Fin (2 * p) → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((eSplit p).arrowCongr (Equiv.refl Bool))
lemma ESplit_e (p : ℕ) (αβ : (Fin p → Bool) × (Fin p → Bool)) (k : Fin p ⊕ Fin p) :
    ESplit p αβ (eSplit p k) = Sum.elim αβ.1 αβ.2 k := by
  rcases αβ with ⟨α, β⟩
  cases k <;> simp [ESplit, Equiv.arrowCongr_apply]
lemma split (p : ℕ) (a b : ℝ) (F : ℝ → ℝ → ℝ) :
    ∑ ξ : Fin (2 * p) → Bool,
      (∏ j : Fin (2 * p), (if ξ j then (if j.val < p then a else b) else 1 - (if j.val < p then a else b))) *
      F (((univ.filter fun j : Fin (2 * p) => j.val < p ∧ ξ j = true).card : ℝ) / p)
        (((univ.filter fun j : Fin (2 * p) => p ≤ j.val ∧ ξ j = true).card : ℝ) / p) = bern p F a b := by
  rw [← (ESplit p).sum_comp, Fintype.sum_prod_type]
  have hprod : ∀ (α β : Fin p → Bool), (∏ j : Fin (2 * p), (if ESplit p (α, β) j then (if j.val < p then a else b)
      else 1 - (if j.val < p then a else b))) =
      (∏ i, (if α i then a else 1 - a)) * (∏ i, (if β i then b else 1 - b)) := by
    intro α β
    rw [← (eSplit p).prod_comp, Fintype.prod_sum_type]
    simp only [ESplit_e, Sum.elim_inl, Sum.elim_inr, eSplit_inl, eSplit_inr, Fin.is_lt, if_true]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [show ¬ (p + (i : ℕ) < p) by omega, if_false]
  have hc1 : ∀ (α β : Fin p → Bool),
      (univ.filter fun j : Fin (2 * p) => j.val < p ∧ ESplit p (α, β) j = true).card =
      (univ.filter fun i => α i = true).card := by
    intro α β
    rw [card_filter, card_filter, ← (eSplit p).sum_comp, Fintype.sum_sum_type]
    have hz : ∑ i : Fin p, (if ((eSplit p) (Sum.inr i)).val < p ∧ ESplit p (α, β) (eSplit p (Sum.inr i)) = true
        then 1 else 0) = 0 :=
      sum_eq_zero fun i _ => if_neg fun h => by have := h.1; rw [eSplit_inr] at this; omega
    rw [hz, add_zero]
    refine sum_congr rfl fun i _ => ?_
    simp [ESplit_e, eSplit_inl]
  have hc2 : ∀ (α β : Fin p → Bool),
      (univ.filter fun j : Fin (2 * p) => p ≤ j.val ∧ ESplit p (α, β) j = true).card =
      (univ.filter fun i => β i = true).card := by
    intro α β
    rw [card_filter, card_filter, ← (eSplit p).sum_comp, Fintype.sum_sum_type]
    have hz : ∑ i : Fin p, (if p ≤ ((eSplit p) (Sum.inl i)).val ∧ ESplit p (α, β) (eSplit p (Sum.inl i)) = true
        then 1 else 0) = 0 :=
      sum_eq_zero fun i _ => if_neg fun h => by have := h.1; rw [eSplit_inl] at this; omega
    rw [hz, zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp [ESplit_e, eSplit_inr]
  simp only [hprod, hc1, hc2]
  have : ∀ α : Fin p → Bool, ∑ β : Fin p → Bool, (∏ i, (if α i then a else 1 - a)) * (∏ i, (if β i then b else 1 - b)) *
      F (((univ.filter fun i => α i = true).card : ℝ) / p) (((univ.filter fun i => β i = true).card : ℝ) / p) =
      (∏ i, (if α i then a else 1 - a)) * ∑ v ∈ range (p + 1), (p.choose v : ℝ) * b ^ v * (1 - b) ^ (p - v) *
        F (((univ.filter fun i => α i = true).card : ℝ) / p) ((v : ℝ) / p) := by
    intro α
    rw [← half p b (fun v => F (((univ.filter fun i => α i = true).card : ℝ) / p) ((v : ℝ) / p)), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [half p a (fun u => ∑ v ∈ range (p + 1), (p.choose v : ℝ) * b ^ v * (1 - b) ^ (p - v) * F ((u : ℝ) / p) ((v : ℝ) / p))]
  unfold bern
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end CEPolytopeHard.E14
namespace CEPolytopeHard.E14
open CEPolytopeHard Finset
lemma clip_mem (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma gateMap_mem (τ : ℝ) (g : GGate) (a b : ℝ) : gateMap τ g a b ∈ Set.Icc (0 : ℝ) 1 := by
  cases g <;> exact clip_mem _
lemma valO_mem (C : GCircuit) (v : Fin C.d → ℝ) (hv : v ∈ Set.Icc (0 : Fin C.d → ℝ) 1) (o : Option ℕ) :
    C.valO v o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [GCircuit.valO]
  | some a =>
    simp only [GCircuit.valO, GCircuit.val]
    split_ifs with h
    · exact ⟨hv.1 _, hv.2 _⟩
    · simp
lemma valO_sub (C : GCircuit) (u v : Fin C.d → ℝ) (o : Option ℕ) :
    C.valO u o - C.valO v o = C.valO (u - v) o := by
  cases o with
  | none => simp [GCircuit.valO]
  | some a =>
    simp only [GCircuit.valO, GCircuit.val]
    split_ifs <;> simp
lemma ftilde_eq (τ : ℝ) (p : ℕ) (C : GCircuit) (z : Fin (2 * p) → Fin C.d → ℝ) (i : Fin C.d) :
    ftilde τ p C z i = ML (fun j => if j.val < p then C.valO (z j) (C.gates.get i).argA
        else C.valO (z j) (C.gates.get i).argB)
      (fun ξ => gateMap τ (C.gates.get i)
        (((univ.filter fun j : Fin (2 * p) => j.val < p ∧ ξ j = true).card : ℝ) / p)
        (((univ.filter fun j : Fin (2 * p) => p ≤ j.val ∧ ξ j = true).card : ℝ) / p)) := rfl
lemma ftilde_mem (τ : ℝ) (p : ℕ) (C : GCircuit) (z : Fin (2 * p) → Fin C.d → ℝ)
    (hz : ∀ j, z j ∈ Set.Icc (0 : Fin C.d → ℝ) 1) (i : Fin C.d) : ftilde τ p C z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ftilde_eq]
  exact ML_mem _ (fun j => by split_ifs <;> exact valO_mem C _ (hz j) _) _ (fun ξ => gateMap_mem _ _ _ _)
lemma ftilde_const (τ : ℝ) (p : ℕ) (C : GCircuit) (x : Fin C.d → ℝ) (i : Fin C.d) :
    ftilde τ p C (fun _ => x) i = circuitMap τ p C x i := by
  unfold ftilde circuitMap
  exact split p _ _ _
lemma beta_bounds (b : ℕ) (hb : 1 ≤ b) (ℓ : ℕ) :
    0 < (b : ℝ) ^ (-((ℓ : ℤ) + 1)) ∧ (b : ℝ) ^ (-((ℓ : ℤ) + 1)) ≤ 1 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨zpow_pos (by linarith) _, zpow_le_one_of_nonpos₀ hb' (by omega)⟩
lemma opt_sq (C : GCircuit) (v : Fin C.d → ℝ) (o : Option ℕ) :
    (C.valO v o) ^ 2 ≤ ∑ k : Fin C.d, ((o.toList.count k.val : ℕ) : ℝ) * v k ^ 2 := by
  cases o with
  | none => simp [GCircuit.valO]
  | some a =>
    simp only [GCircuit.valO, GCircuit.val, Option.toList_some, List.count_singleton]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨a, h⟩]
      · simp
      · intro k _ hk
        have : (a == k.val) = false := by
          simp only [beq_eq_false_iff_ne]; intro e; exact hk (Fin.ext e.symm)
        simp [this]
      · simp
    · rw [sq, zero_mul]
      exact sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)
lemma gate_sq (C : GCircuit) (v : Fin C.d → ℝ) (g : GGate) :
    (C.valO v g.argA) ^ 2 + (C.valO v g.argB) ^ 2 ≤
      ∑ k : Fin C.d, ((g.inputs.count k.val : ℕ) : ℝ) * v k ^ 2 := by
  have h1 := opt_sq C v g.argA
  have h2 := opt_sq C v g.argB
  have : ∀ k : Fin C.d, ((g.inputs.count k.val : ℕ) : ℝ) * v k ^ 2 =
      ((g.argA.toList.count k.val : ℕ) : ℝ) * v k ^ 2 + ((g.argB.toList.count k.val : ℕ) : ℝ) * v k ^ 2 := by
    intro k; simp only [GGate.inputs, List.count_append]; push_cast; ring
  rw [Fintype.sum_congr _ _ this, sum_add_distrib]
  linarith
lemma list_sq (C : GCircuit) (v : Fin C.d → ℝ) (l : List GGate) :
    (l.map fun g => (C.valO v g.argA) ^ 2 + (C.valO v g.argB) ^ 2).sum ≤
      ∑ k : Fin C.d, (((l.flatMap GGate.inputs).count k.val : ℕ) : ℝ) * v k ^ 2 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons]
    have : ∀ k : Fin C.d, ((((g.inputs ++ l.flatMap GGate.inputs)).count k.val : ℕ) : ℝ) * v k ^ 2 =
        ((g.inputs.count k.val : ℕ) : ℝ) * v k ^ 2 + (((l.flatMap GGate.inputs).count k.val : ℕ) : ℝ) * v k ^ 2 := by
      intro k; rw [List.count_append]; push_cast; ring
    rw [Fintype.sum_congr _ _ this, sum_add_distrib]
    linarith [gate_sq C v g]
lemma count_sq (C : GCircuit) (hfo : C.FanOutTwo) (v : Fin C.d → ℝ) :
    ∑ i : Fin C.d, ((C.valO v (C.gates.get i).argA) ^ 2 + (C.valO v (C.gates.get i).argB) ^ 2) ≤
      2 * ∑ k : Fin C.d, v k ^ 2 := by
  have e : ∑ i : Fin C.d, ((C.valO v (C.gates.get i).argA) ^ 2 + (C.valO v (C.gates.get i).argB) ^ 2) =
      (C.gates.map fun g => (C.valO v g.argA) ^ 2 + (C.valO v g.argB) ^ 2).sum := by
    rw [← List.sum_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get C.gates]
    rw [List.map_ofFn]; rfl
  rw [e]
  refine (list_sq C v C.gates).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast hfo k.val
lemma sel_sq (C : GCircuit) (hfo : C.FanOutTwo) (v : Fin C.d → ℝ) (c : Prop) [Decidable c] :
    ∑ i : Fin C.d, (C.valO v (if c then (C.gates.get i).argA else (C.gates.get i).argB)) ^ 2 ≤
      2 * ∑ k : Fin C.d, v k ^ 2 := by
  refine le_trans ?_ (count_sq C hfo v)
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · linarith [sq_nonneg (C.valO v (C.gates.get i).argB)]
  · linarith [sq_nonneg (C.valO v (C.gates.get i).argA)]
lemma layer_sub {r d : ℕ} (u v : Fin r × Fin d → ℝ) (ℓ : Fin r) : layer u ℓ - layer v ℓ = layer (u - v) ℓ := rfl
lemma nnorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    nnorm v ^ 2 = (1 / (Fintype.card ι : ℝ)) * ∑ i, v i ^ 2 := by
  unfold nnorm
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _))]
theorem e14 (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (τ : ℝ) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / 4) (p : ℕ) (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (b : ℕ) (hb : 1 ≤ b) (r : ℕ) :
    (∀ z : Fin (2 * p) → Fin C.d → ℝ, (∀ j, z j ∈ Set.Icc (0 : Fin C.d → ℝ) 1) → ∀ i,
      ftilde τ p C z i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : Fin C.d → ℝ) 1, ∀ i, ftilde τ p C (fun _ => x) i = circuitMap τ p C x i) ∧
    (∀ z : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ,
      (∀ j, z j ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) →
        gtilde τ p C b z ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1,
      gtilde τ p C b (fun _ => x) = liftG b (circuitMap τ p C) x) ∧
    ∀ (z : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ) (x : Fin r × Fin C.d → ℝ),
      (∀ j, z j ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) → x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1 →
        nnorm (gtilde τ p C b z - liftG b (circuitMap τ p C) x) ≤
          3 * ((2 * p + 1 : ℕ) : ℝ) * Real.sqrt (∑ j, nnorm (z j - x) ^ 2) := by
  have hlay : ∀ (u : Fin r × Fin C.d → ℝ), u ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1 → ∀ ℓ,
      layer u ℓ ∈ Set.Icc (0 : Fin C.d → ℝ) 1 := fun u hu ℓ => ⟨fun k => hu.1 (ℓ, k), fun k => hu.2 (ℓ, k)⟩
  refine ⟨fun z hz i => ftilde_mem τ p C z hz i, fun x _ i => ftilde_const τ p C x i, ?_, ?_, ?_⟩
  · intro z hz
    constructor
    · intro ℓi
      obtain ⟨β0, β1⟩ := beta_bounds b hb ℓi.1.val
      have h1 := hz (Fin.last (2 * p))
      have h2 := ftilde_mem τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1)
        (fun j => hlay _ (hz _) _) ℓi.2
      show 0 ≤ gtilde τ p C b z ℓi
      unfold gtilde
      have := h1.1 ℓi
      simp only [Pi.zero_apply] at this
      nlinarith [h2.1]
    · intro ℓi
      obtain ⟨β0, β1⟩ := beta_bounds b hb ℓi.1.val
      have h1 := hz (Fin.last (2 * p))
      have h2 := ftilde_mem τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1)
        (fun j => hlay _ (hz _) _) ℓi.2
      show gtilde τ p C b z ℓi ≤ 1
      unfold gtilde
      have := h1.2 ℓi
      simp only [Pi.one_apply] at this
      nlinarith [h2.2]
  · intro x _
    funext ℓi
    unfold gtilde liftG
    rw [ftilde_const]
  · intro z x hz hx
    set D : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ := fun k => z k - x with hD
    set T : Fin r × Fin C.d → Fin (2 * p + 1) → ℝ := fun ℓi => Fin.lastCases (|D (Fin.last (2 * p)) ℓi|)
      (fun j => |C.valO (layer (D (Fin.castSucc j)) ℓi.1)
        (if j.val < p then (C.gates.get ℓi.2).argA else (C.gates.get ℓi.2).argB)|) with hT
    have hpt : ∀ ℓi, |(gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi| ≤ ∑ k, T ℓi k := by
      intro ℓi
      obtain ⟨β0, β1⟩ := beta_bounds b hb ℓi.1.val
      set β := (b : ℝ) ^ (-((ℓi.1.val : ℤ) + 1))
      have hlip := ML_lip
        (fun j : Fin (2 * p) => if j.val < p then C.valO (layer (z (Fin.castSucc j)) ℓi.1) (C.gates.get ℓi.2).argA
          else C.valO (layer (z (Fin.castSucc j)) ℓi.1) (C.gates.get ℓi.2).argB)
        (fun j : Fin (2 * p) => if j.val < p then C.valO (layer x ℓi.1) (C.gates.get ℓi.2).argA
          else C.valO (layer x ℓi.1) (C.gates.get ℓi.2).argB)
        (fun j => by split_ifs <;> exact valO_mem C _ (hlay _ (hz _) _) _)
        (fun j => by split_ifs <;> exact valO_mem C _ (hlay _ hx _) _)
        (fun ξ => gateMap τ (C.gates.get ℓi.2)
          (((univ.filter fun j : Fin (2 * p) => j.val < p ∧ ξ j = true).card : ℝ) / p)
          (((univ.filter fun j : Fin (2 * p) => p ≤ j.val ∧ ξ j = true).card : ℝ) / p))
        (fun ξ => gateMap_mem _ _ _ _)
      rw [← ftilde_eq, ← ftilde_eq, ftilde_const] at hlip
      have hsum : ∑ j : Fin (2 * p), |(if j.val < p then C.valO (layer (z (Fin.castSucc j)) ℓi.1) (C.gates.get ℓi.2).argA
          else C.valO (layer (z (Fin.castSucc j)) ℓi.1) (C.gates.get ℓi.2).argB) -
          (if j.val < p then C.valO (layer x ℓi.1) (C.gates.get ℓi.2).argA
          else C.valO (layer x ℓi.1) (C.gates.get ℓi.2).argB)| = ∑ j : Fin (2 * p), T ℓi (Fin.castSucc j) := by
        refine Fintype.sum_congr _ _ fun j => ?_
        simp only [hT, Fin.lastCases_castSucc, hD]
        split_ifs <;> rw [valO_sub, layer_sub]
      rw [hsum] at hlip
      rw [Fin.sum_univ_castSucc]
      have hl : T ℓi (Fin.last (2 * p)) = |z (Fin.last (2 * p)) ℓi - x ℓi| := by
        simp only [hT, Fin.lastCases_last, hD, Pi.sub_apply]
      rw [hl]
      have e : (gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi =
          (1 - β) * (z (Fin.last (2 * p)) ℓi - x ℓi) +
            β * (ftilde τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1) ℓi.2 -
              circuitMap τ p C (layer x ℓi.1) ℓi.2) := by
        simp only [Pi.sub_apply, gtilde, liftG, β]; ring
      rw [e]
      have hs0 : 0 ≤ ∑ j : Fin (2 * p), T ℓi (Fin.castSucc j) := sum_nonneg fun j _ => by
        simp only [hT, Fin.lastCases_castSucc]; exact abs_nonneg _
      calc |(1 - β) * (z (Fin.last (2 * p)) ℓi - x ℓi) +
            β * (ftilde τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1) ℓi.2 - circuitMap τ p C (layer x ℓi.1) ℓi.2)|
          ≤ |(1 - β) * (z (Fin.last (2 * p)) ℓi - x ℓi)| +
            |β * (ftilde τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1) ℓi.2 - circuitMap τ p C (layer x ℓi.1) ℓi.2)| :=
            abs_add_le _ _
        _ = (1 - β) * |z (Fin.last (2 * p)) ℓi - x ℓi| +
            β * |ftilde τ p C (fun j => layer (z (Fin.castSucc j)) ℓi.1) ℓi.2 - circuitMap τ p C (layer x ℓi.1) ℓi.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - β), abs_of_pos β0]
        _ ≤ 1 * |z (Fin.last (2 * p)) ℓi - x ℓi| + 1 * ∑ j : Fin (2 * p), T ℓi (Fin.castSucc j) := by
            exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (mul_le_mul β1 hlip (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hsq : ∀ ℓi, ((gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi) ^ 2 ≤ ((2 * p + 1 : ℕ) : ℝ) * ∑ k, T ℓi k ^ 2 := by
      intro ℓi
      have h0 : 0 ≤ ∑ k, T ℓi k := sum_nonneg fun k _ => by
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp only [hT, Fin.lastCases_last]; exact abs_nonneg _
        · simp only [hT, Fin.lastCases_castSucc]; exact abs_nonneg _
      calc _ = |(gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ k, T ℓi k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hpt ℓi) 2
        _ ≤ (univ : Finset (Fin (2 * p + 1))).card * ∑ k, T ℓi k ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = _ := by rw [card_univ, Fintype.card_fin]
    have hTlast : ∑ ℓi, T ℓi (Fin.last (2 * p)) ^ 2 = ∑ ℓi, D (Fin.last (2 * p)) ℓi ^ 2 := by
      refine Fintype.sum_congr _ _ fun ℓi => ?_
      simp only [hT, Fin.lastCases_last, sq_abs]
    have hTj : ∀ j : Fin (2 * p), ∑ ℓi, T ℓi (Fin.castSucc j) ^ 2 ≤ 2 * ∑ ℓi, D (Fin.castSucc j) ℓi ^ 2 := by
      intro j
      simp only [hT, Fin.lastCases_castSucc, sq_abs]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
      exact sum_le_sum fun ℓ _ => sel_sq C hfo (layer (D (Fin.castSucc j)) ℓ) (j.val < p)
    have hbig : ∑ ℓi, ((gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi) ^ 2 ≤
        2 * ((2 * p + 1 : ℕ) : ℝ) * ∑ k, ∑ ℓi, D k ℓi ^ 2 := by
      calc _ ≤ ∑ ℓi, ((2 * p + 1 : ℕ) : ℝ) * ∑ k, T ℓi k ^ 2 := sum_le_sum fun ℓi _ => hsq ℓi
        _ = ((2 * p + 1 : ℕ) : ℝ) * ∑ k, ∑ ℓi, T ℓi k ^ 2 := by rw [← mul_sum, sum_comm]
        _ ≤ ((2 * p + 1 : ℕ) : ℝ) * (2 * ∑ k, ∑ ℓi, D k ℓi ^ 2) := by
          gcongr
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hTlast, mul_add, mul_sum]
          have : 0 ≤ ∑ ℓi, D (Fin.last (2 * p)) ℓi ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          linarith [sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * p)))) => hTj j]
        _ = _ := by ring
    set N := (Fintype.card (Fin r × Fin C.d) : ℝ)
    have hN : 0 ≤ 1 / N := by positivity
    have hR : ∑ j, nnorm (z j - x) ^ 2 = (1 / N) * ∑ k, ∑ ℓi, D k ℓi ^ 2 := by
      simp only [nnorm_sq, hD, mul_sum]; rfl
    rw [hR]
    have hq1 : (1 : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have hX : 0 ≤ (1 / N) * ∑ k, ∑ ℓi, D k ℓi ^ 2 :=
      mul_nonneg hN (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    unfold nnorm
    rw [show (3 : ℝ) * ((2 * p + 1 : ℕ) : ℝ) = Real.sqrt ((3 * ((2 * p + 1 : ℕ) : ℝ)) ^ 2) by rw [Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc (1 / N) * ∑ ℓi, ((gtilde τ p C b z - liftG b (circuitMap τ p C) x) ℓi) ^ 2
        ≤ (1 / N) * (2 * ((2 * p + 1 : ℕ) : ℝ) * ∑ k, ∑ ℓi, D k ℓi ^ 2) := mul_le_mul_of_nonneg_left hbig hN
      _ = 2 * ((2 * p + 1 : ℕ) : ℝ) * ((1 / N) * ∑ k, ∑ ℓi, D k ℓi ^ 2) := by ring
      _ ≤ (3 * ((2 * p + 1 : ℕ) : ℝ)) ^ 2 * ((1 / N) * ∑ k, ∑ ℓi, D k ℓi ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hX; nlinarith
end CEPolytopeHard.E14
open CEPolytopeHard in
theorem solution (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (τ : ℝ) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / 4) (p : ℕ) (hp : (4 * lam τ / τ) ^ 2 ≤ (p : ℝ)) (b : ℕ) (hb : 1 ≤ b) (r : ℕ) :
    (∀ z : Fin (2 * p) → Fin C.d → ℝ, (∀ j, z j ∈ Set.Icc (0 : Fin C.d → ℝ) 1) → ∀ i,
      ftilde τ p C z i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : Fin C.d → ℝ) 1, ∀ i, ftilde τ p C (fun _ => x) i = circuitMap τ p C x i) ∧
    (∀ z : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ,
      (∀ j, z j ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) →
        gtilde τ p C b z ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1,
      gtilde τ p C b (fun _ => x) = liftG b (circuitMap τ p C) x) ∧
    ∀ (z : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ) (x : Fin r × Fin C.d → ℝ),
      (∀ j, z j ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1) → x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1 →
        nnorm (gtilde τ p C b z - liftG b (circuitMap τ p C) x) ≤
          3 * ((2 * p + 1 : ℕ) : ℝ) * Real.sqrt (∑ j, nnorm (z j - x) ^ 2) :=
  CEPolytopeHard.E14.e14 C hwf hfo τ hτ0 hτ1 p hp b hb r
