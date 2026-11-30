-- Prove2me | solution 1 for BinaryCubeEnvelope.one_maximum_exponential_envelope
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:25:49.883365+00:00
-- url     : https://prove2.me/submissions/5f18bdaa-b33c-47d5-ba71-cdbcc13b6fb2

import Definitions.hex_3d.hex_76.Def_B66P0620
open BinaryCubeEnvelope

private theorem prod_size {α : Type} (xs : List α) : nodes (product xs) = 4 * xs.length + 1 ∧ degree (product xs) = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => simp only [product, nodes, degree, ih.1, ih.2, List.length_cons]; omega

private theorem prod_value {α R : Type} [Lean.Grind.CommRing R] (v : Option α → R) (xs : List α) : value v (product xs) = value (fun i => i.elim 0 (fun x => v (some x))) (product xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [product,value]; rw [ih]; rfl

private theorem at_zero {α R : Type} [Lean.Grind.CommRing R] (xs : List α) : value (fun _ : Option α => (0:R)) (product xs) = 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [product,value,ih]; grind

private theorem box (n : Nat) (e : Fin n → Nat) : e ∈ productEnvelope n ↔ ∀ i, e i ≤ 1 := by
  induction n with
  | zero => simp [productEnvelope]
  | succ n ih =>
    change ((_ ∨ _) ∧ _) ↔ _; rw [ih]; constructor
    · rintro ⟨h,t⟩ i; refine Fin.cases ?_ t i; omega
    · intro h; exact ⟨by have := h 0; omega,fun i => h i.succ⟩

private theorem whole (n : Nat) (e : Fin n → Nat) : e ∈ gateEnvelope n ↔ ∀ i, e i ≤ 1 := by
  have hz : (fun _ : Fin n => 0) ∈ productEnvelope n := (box _ _).mpr (by simp)
  simpa [gateEnvelope,Set.union_singleton,Set.insert_eq_of_mem hz] using box n e

private def equivalentBits (n : Nat) : (Fin n → Fin 2) ≃ {e // e ∈ gateEnvelope n} where
  toFun b := ⟨fun i => (b i).val,(whole _ _).mpr (fun i => Nat.le_of_lt_succ (b i).isLt)⟩
  invFun e i := ⟨e.val i,Nat.lt_succ_of_le ((whole _ _).mp e.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem solution (n : Nat) {R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] (v : Fin n → R) :
    BinaryCubeEnvelope.nodes (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 4*n+5 ∧
    BinaryCubeEnvelope.degree (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = max 1 n ∧
    BinaryCubeEnvelope.value (fun _ : Option (Fin n) => (0:R)) (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 0 ∧
    BinaryCubeEnvelope.value (fun o => o.elim (BinaryCubeEnvelope.positiveAxiom (BinaryCubeEnvelope.listVars n) v) v) (BinaryCubeEnvelope.certificate (BinaryCubeEnvelope.listVars n)) = 1 ∧
    (∀ e : Fin n → Nat, e ∈ BinaryCubeEnvelope.gateEnvelope n ↔ ∀ i, e i ≤ 1) ∧
    Nat.card {e // e ∈ BinaryCubeEnvelope.gateEnvelope n} = 2^n := by
  have hlen : (listVars n).length = n := by simp [listVars]
  have ⟨hc,hd⟩ := prod_size (listVars n)
  have hval := prod_value (fun o => o.elim (positiveAxiom (listVars n) v) v) (listVars n)
  refine ⟨?_,?_,?_,?_,whole n,?_⟩
  · simp only [certificate,nodes,hc,hlen]; omega
  · simp [certificate,degree,hd,hlen]
  · simp only [certificate,value,at_zero]; grind
  · change (positiveAxiom (listVars n) v + _) + 1 = 1
    rw [hval]
    change (positiveAxiom (listVars n) v + positiveAxiom (listVars n) v) + 1 = 1
    grind
  · rw [← Nat.card_congr (equivalentBits n)]; simp [Nat.card_eq_fintype_card]
