-- Prove2me | solution 1 for SimpleOmega94.compression_stream_pack
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:57:29.943167+00:00
-- url     : https://prove2.me/submissions/d42c6833-7b1f-4255-bc07-9b9fdd839ccc

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_48.hex_db.Thm_SimpleOmega94_compression_batcher
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.StreamPack

/-! ## Section 1: Core Modular Compilation, Bit Utilities, and Arithmetic Gadgets -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin d =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hv ⊢
      exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq hv)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ => f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet; simp

private lemma singleVertNet_triv {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ} {U : (Fin n → Bool) → K}
    (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = U) : netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, hT, hE, rfl⟩

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type} [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i : ι, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i : ι, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : f i = 0 := (h01 i).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

private lemma sum_ite_eq_val {K : Type} [Field K] {α : Type} {inst : Fintype α}
    (a₀ : α) {dec : ∀ a : α, Decidable (a = a₀)} (v : K) :
    (@Finset.univ α inst).sum (fun a => @ite K (a = a₀) (dec a) v 0) = v := by
  let : Fintype α := inst
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x =
          ∑ assign : IntVar → Bool,
            ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  have hMod := SimpleOmega94.compression_prep.2.2.1 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  obtain ⟨N, hDeg, hEval, hSize⟩ := hMod
  refine ⟨N, fun v => (hDeg v).elim id (fun ⟨r, _⟩ => r.elim0), ?_, ?_⟩
  · intro x
    rw [hEval x]
    refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun m _ => ?_
    rfl
  · refine le_trans hSize ?_
    dsimp only
    have hsum : (∑ m : Mod, ((net m).numVerts + (net m).numIntEdges + 3 * arity m)) ≤
        ∑ m : Mod, 3 * (net m).size := by
      refine Finset.sum_le_sum fun m _ => ?_
      change (net m).numVerts + (net m).numIntEdges + 3 * arity m ≤
        3 * ((net m).numVerts + (net m).numIntEdges + arity m)
      omega
    omega

private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), Fin k.1 → Bool
  let rootNode : Node := ⟨⟨0, by omega⟩, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 1
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) =>
        singleVertNet 1 (fun a => if a 0 = true then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t
    | Sum.inl () => fun _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩) => fun p =>
        if p.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if p.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z) => fun _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hT, funext fun x => ?_⟩
  rw [hE x]
  let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, w i = x ⟨i.1, by omega⟩)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hmid : (∏ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
        (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h01 : ∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 0 ∨
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1 := by
        rintro ⟨k, w, bit⟩
        have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
            if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
            then 1 else 0 := singleVertNet_eval 3 _ _
        rw [hstep]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hiff : (∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1) ↔
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        constructor
        · intro hall k w bit
          have h1 := hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep] at h1
          by_contra hne; rw [if_neg hne] at h1; exact zero_ne_one h1
        · rintro hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep, if_pos (hall k w bit)]
      by_cases hp : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    rw [hroot, hmid]
    by_cases hgood : assign = good
    · subst hgood
      have h1 : good rootNode = true := by simp [good, rootNode]
      have h2 : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit; dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h; refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
          · simpa [Fin.snoc] using (h ⟨k.1, by omega⟩).symm
        · rintro ⟨hw, hb⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq; simpa [Fin.snoc] using hb.symm
      rw [if_pos h1, if_pos h2, one_mul, one_mul, if_pos rfl]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by
          simp [good, funext_iff]
        have hstep : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := singleVertNet_eval 1 _ _
        rw [hstep]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos (hgz.mpr rfl), if_pos rfl]
        · rw [if_neg (mt hgz.mp hzx), if_neg hzx]
      simp_rw [hleaf]
      rw [Finset.prod_eq_single x]
      · rw [if_pos rfl]
      · intro z _ hzx; rw [if_neg hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · rw [if_neg hgood]
      by_cases hcond : assign rootNode = true ∧
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · exfalso; apply hgood; funext ⟨⟨kv, hkv⟩, w⟩
        induction kv with
        | zero =>
          have hw : w = Fin.elim0 := funext fun i => i.elim0
          subst hw; exact hcond.1.trans (by simp [good])
        | succ k ih =>
          let w0 : Fin k → Bool := fun i => w ⟨i.1, by dsimp only; omega⟩
          let bit : Bool := w ⟨k, by dsimp only; omega⟩
          have hw : w = Fin.snoc w0 bit := by
            funext ⟨i, hi⟩
            by_cases hlt : i < k
            · simp [Fin.snoc, hlt, w0]
            · have heq : i = k := by dsimp only at hi; omega
              subst heq; simp [Fin.snoc, bit]
          have hch : (⟨⟨k + 1, hkv⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ w0 bit := by
            simp [childNode, hw]
          rw [hch, hcond.2 ⟨k, by omega⟩ w0 bit, ih (by omega) w0]
          dsimp only [good, childNode]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨hw', hb'⟩ ⟨i, hi⟩
            by_cases hlt : i < k
            · simpa [Fin.snoc, hlt] using hw' ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; simpa [Fin.snoc] using hb'.symm
          · intro h
            refine ⟨fun i => ?_, ?_⟩
            · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
            · simpa [Fin.snoc] using (h ⟨k, by omega⟩).symm
      · by_cases h1 : assign rootNode = true
        · have h2 : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h => hcond ⟨h1, h⟩
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  obtain ⟨N₀, hT₀, hE₀⟩ := exists_trivalent_any n U
  exact Nat.sInf_mem (s := { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s })
    ⟨N₀.size, N₀, hT₀, hE₀, rfl⟩

private lemma bitsToNat_natToBits {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNat (fun b : Fin B => Nat.testBit n b.1) = n := by
  induction B generalizing n with
  | zero => simp [bitsToNat]; omega
  | succ B ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hlt : n / 2 < 2 ^ B := by rw [pow_succ, mul_comm] at hn; omega
    have hsum : (∑ i : Fin B, (if Nat.testBit n (i.1 + 1) then 2 ^ (i.1 + 1) else 0)) =
        2 * bitsToNat (fun i : Fin B => Nat.testBit (n / 2) i.1) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; rw [← Nat.testBit_div_two, pow_succ, mul_comm (2 ^ i.1) 2]; split_ifs <;> simp
    rw [hsum, ih hlt]
    have h0 : (if Nat.testBit n 0 = true then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]; omega

private lemma bitsToNat_testBit {B : ℕ} (a : Fin B → Bool) (i : Fin B) :
    Nat.testBit (bitsToNat a) i.1 = a i := by
  induction B with
  | zero => exact i.elim0
  | succ B ih =>
    have hstep : bitsToNat a = (if a 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin B => a j.succ) := by
      unfold bitsToNat; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]; split_ifs <;> ring
    rw [hstep]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : a 0 <;> simp [Nat.add_mul_mod_self_left]
    | succ j =>
      simp only [Fin.val_succ, ← Nat.testBit_div_two]
      have hdiv : ((if a 0 = true then 1 else 0) + 2 * bitsToNat (fun k : Fin B => a k.succ)) / 2 =
          bitsToNat (fun k : Fin B => a k.succ) := by
        cases a 0 <;> (simp; try omega)
      rw [hdiv, ih (fun k : Fin B => a k.succ) j]

private lemma bitsToNat_injective {B : ℕ} : Function.Injective (bitsToNat (m := B)) := by
  intro a b h; funext i; rw [← bitsToNat_testBit a i, ← bitsToNat_testBit b i, h]

private lemma bitsToNat_eq_zero_iff {B : ℕ} (a : Fin B → Bool) :
    bitsToNat a = 0 ↔ ∀ i : Fin B, a i = false := by
  constructor
  · intro h i
    have ht := bitsToNat_testBit a i
    rw [h, Nat.zero_testBit] at ht; exact ht.symm
  · intro h; unfold bitsToNat; exact Finset.sum_eq_zero fun i _ => by simp [h i]

private lemma bitsToNat_zero {m : ℕ} : bitsToNat (fun _ : Fin m => false) = 0 :=
  (bitsToNat_eq_zero_iff _).mpr fun _ => rfl

private lemma bitsToNat_concat {B1 B2 : ℕ} (f : Fin (B1 + B2) → Bool) :
    bitsToNat f =
      bitsToNat (fun i : Fin B1 => f ⟨i.1, by omega⟩) +
      2 ^ B1 * bitsToNat (fun j : Fin B2 => f ⟨B1 + j.1, by omega⟩) := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.natAdd, pow_add]
  split_ifs <;> ring

private lemma div_mod_pair_eq {M a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M)
    (heq : a₁ + M * b₁ = a₂ + M * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have hm := congrArg (· % M) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hm
  have hd := congrArg (· / M) heq
  rw [Nat.add_mul_div_left _ _ hM, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂,
      zero_add, zero_add] at hd
  exact ⟨hm, hd⟩

private lemma condZeroPinNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
          then 1 else 0) ∧
      N.size ≤ 12 * (B + 1) := by
  let net : Fin B → TensorNet K 2 := fun _ =>
    singleVertNet 2 (fun a => if a 0 = false → a 1 = false then 1 else 0)
  let wire : ∀ i : Fin B, Fin 2 → Empty ⊕ Fin (1 + B) := fun i q =>
    if q.1 = 0 then Sum.inr ⟨0, by omega⟩ else Sum.inr ⟨1 + i.1, by omega⟩
  obtain ⟨N, hT, hE, hS⟩ :=
    compileTrivModNet Empty (Fin B) (fun _ => 2) net
      (fun _ => singleVertNet_triv (by omega) _) wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x, Fintype.sum_unique]
    have hf : ∀ (a : Empty → Bool) (i : Fin B),
        (net i).eval (fun p => Sum.elim a x (wire i p)) =
        if x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false then 1 else 0 := fun _ _ =>
      singleVertNet_eval 2 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B, ¬ (x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 9 := fun _ => rfl
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_empty]
    omega

/-- Conditional equality of two `B`-bit vectors: `flag = true → a = b`. -/
private lemma condEqVecNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + B + B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + B + B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = true →
              ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
          then 1 else 0) ∧
      N.size ≤ 16 * (B + 1) := by
  let net : Fin B → TensorNet K 3 := fun _ =>
    singleVertNet 3 (fun a => if a 0 = true → a 1 = a 2 then 1 else 0)
  let wire : ∀ i : Fin B, Fin 3 → Empty ⊕ Fin (1 + B + B) := fun i q =>
    if q.1 = 0 then Sum.inr ⟨0, by omega⟩
    else if q.1 = 1 then Sum.inr ⟨1 + i.1, by omega⟩
    else Sum.inr ⟨1 + B + i.1, by omega⟩
  obtain ⟨N, hT, hE, hS⟩ :=
    compileTrivModNet Empty (Fin B) (fun _ => 3) net
      (fun _ => singleVertNet_triv (by omega) _) wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x, Fintype.sum_unique]
    have hf : ∀ (a : Empty → Bool) (i : Fin B),
        (net i).eval (fun p => Sum.elim a x (wire i p)) =
        if x ⟨0, by omega⟩ = true → x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
        then 1 else 0 := fun _ _ => singleVertNet_eval 3 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = true →
        ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B,
          ¬ (x ⟨0, by omega⟩ = true → x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 12 := fun _ => rfl
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_empty]
    omega

/-- Zero-test indicator on a `B`-bit vector: `out = decide (bitsToNat a = 0)`. -/
private lemma isZeroNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (B + 1),
      N.isTrivalent ∧
      (∀ x : Fin (B + 1) → Bool,
        N.eval x =
          if x ⟨B, by omega⟩ = decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) = 0)
          then 1 else 0) ∧
      N.size ≤ 24 * (B + 1) := by
  let IntVar := Fin (B + 1)
  let Mod := Fin (B + 1) ⊕ Unit
  let arity : Mod → ℕ
    | Sum.inl _ => 3
    | Sum.inr () => 2
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl i =>
        if i.1 = 0 then singleVertNet 3 (fun a => if a 0 = true then 1 else 0)
        else singleVertNet 3 (fun a => if a 2 = (a 0 && !a 1) then 1 else 0)
    | Sum.inr () => singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (B + 1)
    | Sum.inl i => fun q =>
        if h0 : i.1 = 0 then Sum.inl i
        else if q.1 = 0 then Sum.inl ⟨i.1 - 1, by omega⟩
        else if q.1 = 1 then Sum.inr ⟨i.1 - 1, by omega⟩
        else Sum.inl i
    | Sum.inr () => fun q =>
        if q.1 = 0 then Sum.inl ⟨B, by omega⟩ else Sum.inr ⟨B, by omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with i | ⟨⟩
    · dsimp only [net, arity]; by_cases h0 : i.1 = 0 <;> simp only [h0, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x; rw [hE x]
    let good (i : Fin (B + 1)) : Bool :=
      decide (∀ j : Fin B, j.1 < i.1 → x ⟨j.1, by omega⟩ = false)
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if x ⟨B, by omega⟩ = decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) = 0)
          then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with i | ⟨⟩
        · dsimp only [net, arity]; by_cases h0 : i.1 = 0 <;>
            simp only [h0, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hGoodB : good ⟨B, by omega⟩ = decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) = 0) := by
        rw [Bool.eq_iff_iff]; dsimp only [good]
        simp only [decide_eq_true_eq, bitsToNat_eq_zero_iff]
        exact ⟨fun h j => h j j.2, fun h j _ => h j⟩
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ x ⟨B, by omega⟩ = decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) = 0)) := by
        constructor
        · intro hall
          have hAss : assign = good := by
            funext ⟨iv, hiv⟩
            induction iv with
            | zero =>
              have h1 := hall (Sum.inl ⟨0, hiv⟩); dsimp only [net, wire] at h1
              simp only [↓reduceIte, ↓reduceDIte] at h1
              rw [singleVertNet_eval, hite1] at h1; dsimp only [Sum.elim] at h1
              rw [h1]; symm; dsimp only [good]; exact decide_eq_true (fun j hj => absurd hj (Nat.not_lt_zero j.1))
            | succ m ih =>
              have h1 := hall (Sum.inl ⟨m + 1, hiv⟩); dsimp only [net, wire] at h1
              have hne : m + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceIte, ↓reduceDIte] at h1
              rw [singleVertNet_eval, hite1] at h1
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel] at h1
              rw [h1, ih (by omega)]
              rw [Bool.eq_iff_iff]; dsimp only [good]
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              constructor
              · rintro ⟨hm, hxm⟩ j hj
                by_cases hlt : j.1 < m
                · exact hm j hlt
                · have hjEq : j = ⟨m, by omega⟩ := Fin.ext (show j.1 = m by omega)
                  rw [hjEq]; exact hxm
              · intro h
                exact ⟨fun j hj => h j (by omega), h ⟨m, by omega⟩ (by show m < m + 1; omega)⟩
          have hOut := hall (Sum.inr ()); dsimp only [net, wire] at hOut
          rw [singleVertNet_eval, hite1] at hOut
          simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
            Sum.elim_inr, hAss, hGoodB] at hOut
          exact ⟨hAss, hOut.symm⟩
        · rintro ⟨rfl, hout⟩ m
          rcases m with i | ⟨⟩
          · dsimp only [net, wire]
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              dsimp only [good]; exact decide_eq_true (fun j hj => by omega)
            · simp only [h0, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
              rw [Bool.eq_iff_iff]; dsimp only [good]
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              constructor
              · intro h
                exact ⟨fun j hj => h j (by omega), h ⟨i.1 - 1, by omega⟩ (by show i.1 - 1 < i.1; omega)⟩
              · rintro ⟨hm, hxm⟩ j hj
                by_cases hlt : j.1 < i.1 - 1
                · exact hm j hlt
                · have hjEq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (show j.1 = i.1 - 1 by omega)
                  rw [hjEq]; exact hxm
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
              Sum.elim_inr, hGoodB, hout]
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : x ⟨B, by omega⟩ = decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) = 0)
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type]
    have s1 : (∑ i : Fin (B + 1), 3 * (net (Sum.inl i)).size) = 12 * (B + 1) := by
      have : ∀ i : Fin (B + 1), 3 * (net (Sum.inl i)).size = 12 := fun i => by
        dsimp only [net, arity]; by_cases h0 : i.1 = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s2 : (∑ u : Unit, 3 * (net (Sum.inr u)).size) = 9 := by rw [Fintype.sum_unique]; rfl
    have hcard : Fintype.card IntVar = B + 1 := Fintype.card_fin (B + 1)
    rw [s1, s2, hcard]; omega

/-- Constant multiplication indicator on `B`-bit vectors: `bitsToNat a * c = bitsToNat prod`
    (exact equality in `ℕ`, no wraparound). Size `O((B + 1)^2)`. -/
private lemma mulConstNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (B c : ℕ) :
    ∃ N : TensorNet K (2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (2 * B) → Bool,
        N.eval x =
          if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) * c =
             bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩)
          then 1 else 0) ∧
      N.size ≤ (3 * C_arith + 40) * (B + 1) ^ 2 := by
  let addFunB : (Fin (3 * B) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B => y ⟨2 * B + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let IntVar := (Fin (B + 1) × Fin B) ⊕ (Fin B × Fin B)
  let vAcc (k : Fin (B + 1)) (j : Fin B) : IntVar := Sum.inl (k, j)
  let vTerm (k j : Fin B) : IntVar := Sum.inr (k, j)
  let Mod := Fin B ⊕ (Fin B × Fin B) ⊕ Fin B ⊕ Fin B ⊕ Fin B
  let arity : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr (Sum.inl _)) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl _ => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl (k, j)) =>
        if c * 2 ^ k.1 < 2 ^ B then
          singleVertNet 2 (fun a => if a 1 = (a 0 && Nat.testBit (c * 2 ^ k.1) j.1) then 1 else 0)
        else
          singleVertNet 2 (fun a => if a 1 = false then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl k)) =>
        if c * 2 ^ k.1 < 2 ^ B then singleVertNet 1 (fun _ => 1)
        else singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => N_add
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
        singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (2 * B)
    | Sum.inl j => fun _ => Sum.inl (vAcc ⟨0, by omega⟩ j)
    | Sum.inr (Sum.inl (k, j)) => fun q =>
        if q.1 = 0 then Sum.inr ⟨k.1, by omega⟩ else Sum.inl (vTerm k j)
    | Sum.inr (Sum.inr (Sum.inl k)) => fun _ => Sum.inr ⟨k.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fun q =>
        if h1 : q.1 < B then Sum.inl (vAcc ⟨k.1, by omega⟩ ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B then Sum.inl (vTerm k ⟨q.1 - B, by omega⟩)
        else Sum.inl (vAcc ⟨k.1 + 1, by omega⟩ ⟨q.1 - 2 * B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => fun q =>
        if q.1 = 0 then Sum.inl (vAcc ⟨B, by omega⟩ j) else Sum.inr ⟨B + j.1, by omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with j | ⟨k, j⟩ | k | k | j
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    · exact hAddT
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x; rw [hE x]
    let aBits (i : Fin B) : Bool := x ⟨i.1, by omega⟩
    let pBits (i : Fin B) : Bool := x ⟨B + i.1, by omega⟩
    let termVal (k : Fin B) : ℕ := if aBits k = true ∧ c * 2 ^ k.1 < 2 ^ B then c * 2 ^ k.1 else 0
    let prefVal (k : ℕ) : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin B => i.1 < k), termVal i
    have hMulExpand : bitsToNat aBits * c = ∑ i : Fin B, (if aBits i then c * 2 ^ i.1 else 0) := by
      unfold bitsToNat; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
    let good : IntVar → Bool
      | Sum.inl (k, j) => Nat.testBit (prefVal k.1) j.1
      | Sum.inr (k, j) => if c * 2 ^ k.1 < 2 ^ B then aBits k && Nat.testBit (c * 2 ^ k.1) j.1 else false
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hTermBits : ∀ k : Fin B,
        bitsToNat (fun j : Fin B => good (vTerm k j)) = termVal k := by
      intro k; dsimp only [good, vTerm, termVal]
      by_cases hlt : c * 2 ^ k.1 < 2 ^ B
      · simp only [hlt, ↓reduceIte]
        cases ha : aBits k
        · simp [bitsToNat_zero]
        · simp [bitsToNat_natToBits hlt]
      · simp only [hlt, ↓reduceIte, bitsToNat_zero, and_false]
    have hPrefStep : ∀ k : Fin B, prefVal (k.1 + 1) = prefVal k.1 + termVal k := by
      intro k; dsimp only [prefVal]
      have hfs : Finset.univ.filter (fun i : Fin B => i.1 < k.1 + 1) =
          insert k (Finset.univ.filter (fun i : Fin B => i.1 < k.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi; by_cases he : i.1 = k.1
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> omega
      rw [hfs, Finset.sum_insert (by simp), add_comm]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if bitsToNat aBits * c = bitsToNat pBits then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with j | ⟨k, j⟩ | k | k | j
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;>
            simp only [h, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        · dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;>
            simp only [h, ↓reduceIte, singleVertNet_eval] <;> (try split_ifs) <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ bitsToNat aBits * c = bitsToNat pBits) := by
        constructor
        · intro hall
          have hNoOvf : ∀ k : Fin B, ¬ (c * 2 ^ k.1 < 2 ^ B) → aBits k = false := by
            intro k hge
            have h1 := hall (Sum.inr (Sum.inr (Sum.inl k))); dsimp only [net, wire] at h1
            simp only [hge, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
            exact h1
          have hTermEq : ∀ k j : Fin B, assign (vTerm k j) = good (vTerm k j) := by
            intro k j
            have h1 := hall (Sum.inr (Sum.inl (k, j))); dsimp only [net, wire, arity] at h1
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · simp only [hlt, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simpa [good, vTerm, hlt, aBits] using h1
            · simp only [hlt, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simpa [good, vTerm, hlt] using h1
          have hAccVal : ∀ (kv : ℕ) (hkv : kv ≤ B),
              bitsToNat (fun j : Fin B => assign (vAcc ⟨kv, by omega⟩ j)) = prefVal kv := by
            intro kv
            induction kv with
            | zero =>
              intro _
              have h0 : ∀ j : Fin B, assign (vAcc ⟨0, by omega⟩ j) = false := fun j => by
                have h1 := hall (Sum.inl j); dsimp only [net, wire] at h1
                rw [singleVertNet_eval, hite1] at h1; exact h1
              rw [(bitsToNat_eq_zero_iff _).mpr h0]; dsimp only [prefVal]; simp
            | succ k ih =>
              intro hk
              have h1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
              change N_add.eval _ = 1 at h1; rw [hAddE] at h1; dsimp only [addFunB] at h1
              rw [hite1] at h1
              have ha : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨j.1, by dsimp only [arity]; omega⟩)) = prefVal k := by
                rw [← ih (by omega)]; congr 1; funext j; dsimp only [wire]; simp [j.2]
              have hb : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨B + j.1, by dsimp only [arity]; omega⟩)) = termVal ⟨k, by omega⟩ := by
                rw [← hTermBits ⟨k, by omega⟩]; congr 1; funext j; dsimp only [wire]
                have h1' : ¬ (B + j.1 < B) := by omega
                have h2' : B + j.1 < 2 * B := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, hTermEq]
              have hc : bitsToNat (fun j : Fin B =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, by omega⟩))))
                    ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun j : Fin B => assign (vAcc ⟨k + 1, by omega⟩ j)) := by
                congr 1; funext j; dsimp only [wire]
                have h1' : ¬ (2 * B + j.1 < B) := by omega
                have h2' : ¬ (2 * B + j.1 < 2 * B) := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
              rw [ha, hb, hc] at h1
              rw [← h1, hPrefStep ⟨k, by omega⟩]
          have hAccEq : ∀ (k : Fin (B + 1)) (j : Fin B), assign (vAcc k j) = good (vAcc k j) := by
            intro k j
            have hv := hAccVal k.1 (by omega)
            have hlt : prefVal k.1 < 2 ^ B := hv ▸ bitsToNat_lt _
            have hbi : (fun j' : Fin B => assign (vAcc k j')) =
                (fun j' : Fin B => Nat.testBit (prefVal k.1) j'.1) :=
              bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)
            exact congrFun hbi j
          have hAss : assign = good := by
            funext u; rcases u with ⟨k, j⟩ | ⟨k, j⟩
            · exact hAccEq k j
            · exact hTermEq k j
          have hProd : bitsToNat (fun j : Fin B => assign (vAcc ⟨B, by omega⟩ j)) = bitsToNat pBits := by
            congr 1; funext j
            have h1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1; exact h1
          have hEqMul : bitsToNat aBits * c = prefVal B := by
            rw [hMulExpand]; dsimp only [prefVal]
            have hallB : Finset.univ.filter (fun i : Fin B => i.1 < B) = Finset.univ :=
              Finset.filter_true_of_mem fun i _ => i.2
            rw [hallB]; refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [termVal]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · cases ha : aBits k <;> simp [hlt]
            · simp [hlt, hNoOvf k hlt]
          exact ⟨hAss, hEqMul.trans ((hAccVal B le_rfl).symm.trans hProd)⟩
        · rintro ⟨rfl, hmul⟩ m
          have hPlt : bitsToNat aBits * c < 2 ^ B := hmul ▸ bitsToNat_lt pBits
          have hNoOvf : ∀ k : Fin B, ¬ (c * 2 ^ k.1 < 2 ^ B) → aBits k = false := by
            intro k hge
            cases ha : aBits k
            · rfl
            · exfalso
              have h1 := Finset.single_le_sum (f := fun i : Fin B => if aBits i then c * 2 ^ i.1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              rw [if_pos ha, ← hMulExpand] at h1; omega
          have hPrefLe : ∀ k : Fin (B + 1), prefVal k.1 < 2 ^ B := by
            intro k
            have h1 : prefVal k.1 ≤ bitsToNat aBits * c := by
              rw [hMulExpand]; dsimp only [prefVal]
              refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [termVal]
              by_cases h1 : aBits i = true <;> by_cases h2 : c * 2 ^ i.1 < 2 ^ B <;> simp [h1, h2]
            omega
          have hPrefB : prefVal B = bitsToNat aBits * c := by
            rw [hMulExpand]; dsimp only [prefVal]
            have hallB : Finset.univ.filter (fun i : Fin B => i.1 < B) = Finset.univ :=
              Finset.filter_true_of_mem fun i _ => i.2
            rw [hallB]; refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [termVal]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · cases ha : aBits k <;> simp [hlt]
            · simp [hlt, hNoOvf k hlt]
          rcases m with j | ⟨k, j⟩ | k | k | j
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            dsimp only [good, vAcc, prefVal]; simp
          · dsimp only [net, wire, arity]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B <;>
              simp only [hlt, ↓reduceIte, singleVertNet_eval, Fin.val_zero, Fin.val_one,
                Nat.one_ne_zero, Sum.elim_inl, Sum.elim_inr, good, vTerm, aBits]
          · dsimp only [net, wire, arity]
            by_cases hlt : c * 2 ^ k.1 < 2 ^ B
            · simp only [hlt, ↓reduceIte, singleVertNet_eval]
            · simp only [hlt, ↓reduceIte, singleVertNet_eval, hite1, Sum.elim_inr]
              exact hNoOvf k hlt
          · change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            have ha : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨j.1, by dsimp only [arity]; omega⟩)) = prefVal k.1 := by
              have hfun : (fun j : Fin B => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨j.1, by dsimp only [arity]; omega⟩)) =
                  (fun j : Fin B => Nat.testBit (prefVal k.1) j.1) := by
                funext j; dsimp only [wire]; simp [j.2, good, vAcc]
              rw [hfun, bitsToNat_natToBits (hPrefLe ⟨k.1, by omega⟩)]
            have hb : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨B + j.1, by dsimp only [arity]; omega⟩)) = termVal k := by
              rw [← hTermBits k]; congr 1; funext j; dsimp only [wire]
              have h1' : ¬ (B + j.1 < B) := by omega
              have h2' : B + j.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            have hc : bitsToNat (fun j : Fin B =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) = prefVal (k.1 + 1) := by
              have hfun : (fun j : Fin B => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  ⟨2 * B + j.1, by dsimp only [arity]; omega⟩)) =
                  (fun j : Fin B => Nat.testBit (prefVal (k.1 + 1)) j.1) := by
                funext j; dsimp only [wire]
                have h1' : ¬ (2 * B + j.1 < B) := by omega
                have h2' : ¬ (2 * B + j.1 < 2 * B) := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl, good, vAcc]
              rw [hfun, bitsToNat_natToBits (hPrefLe ⟨k.1 + 1, by omega⟩)]
            rw [ha, hb, hc, hPrefStep k]
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
              Sum.elim_inr, good, vAcc, hPrefB, hmul]
            exact bitsToNat_testBit pBits j
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : bitsToNat aBits * c = bitsToNat pBits
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ j : Fin B, 3 * (net (Sum.inl j)).size) = 6 * B := by
      have : ∀ j : Fin B, 3 * (net (Sum.inl j)).size = 6 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s2 : (∑ p : Fin B × Fin B, 3 * (net (Sum.inr (Sum.inl p))).size) = 9 * (B * B) := by
      have : ∀ p : Fin B × Fin B, 3 * (net (Sum.inr (Sum.inl p))).size = 9 := fun ⟨k, j⟩ => by
        dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s3 : (∑ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inl k)))).size) = 6 * B := by
      have : ∀ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inl k)))).size = 6 := fun k => by
        dsimp only [net, arity]; by_cases h : c * 2 ^ k.1 < 2 ^ B <;> simp only [h, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s4 : (∑ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).size) ≤
        3 * C_arith * (B + 1) ^ 2 := by
      have : ∀ k : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).size = 3 * N_add.size :=
        fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hA : N_add.size ≤ C_arith * (B + 1) := by rw [hAddSz]; exact hAdd B
      calc B * (3 * N_add.size) ≤ (B + 1) * (3 * (C_arith * (B + 1))) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3 hA)
        _ = 3 * C_arith * (B + 1) ^ 2 := by ring
    have s5 : (∑ j : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))).size) = 9 * B := by
      have : ∀ j : Fin B, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have hcard : Fintype.card IntVar = (B + 1) * B + B * B := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hB2 : B ≤ (B + 1) ^ 2 := by nlinarith
    have hBB : B * B ≤ (B + 1) ^ 2 := by nlinarith
    have hB1B : (B + 1) * B ≤ (B + 1) ^ 2 := by nlinarith
    rw [s1, s2, s3, s5, hcard]
    nlinarith

/-- Ceiling-division-by-constant indicator on `B`-bit vectors:
    `q * w = L + rem ∧ rem < w` (which equals `q = (L + w - 1) / w` whenever `L + w < 2 ^ B`). -/
private lemma divCeilConstNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (B w : ℕ) (hw : 1 ≤ w) :
    ∃ N : TensorNet K (2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (2 * B) → Bool,
        let L := bitsToNat fun i : Fin B => x ⟨i.1, by omega⟩
        let q := bitsToNat fun i : Fin B => x ⟨B + i.1, by omega⟩
        N.eval x = if q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w then 1 else 0) ∧
      N.size ≤ (15 * C_arith + 150) * (B + 1) ^ 2 := by
  obtain ⟨N_mul, hMulT, hMulE, hMulSz⟩ := mulConstNet_exists (K := K) C_arith hAdd B w
  let addFunB : (Fin (3 * B) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B => y ⟨2 * B + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let leFunB : (Fin (2 * B + 1) → Bool) → K := fun y =>
    if y ⟨2 * B, by omega⟩ =
        decide (bitsToNat (fun i : Fin B => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B => y ⟨B + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunB
  let IntVar := Unit ⊕ Unit ⊕ Fin B ⊕ Fin B
  let vF : IntVar := Sum.inl ()
  let vT : IntVar := Sum.inr (Sum.inl ())
  let vQW (i : Fin B) : IntVar := Sum.inr (Sum.inr (Sum.inl i))
  let vRem (i : Fin B) : IntVar := Sum.inr (Sum.inr (Sum.inr i))
  let Mod := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => 2 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 3 * B
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 2 * B + 1
  let cCap : ℕ := min (w - 1) (2 ^ B - 1)
  have hcCap_lt : cCap < 2 ^ B := by
    have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  let net' : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl ()) => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl ())) => N_mul
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => N_add
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => N_le
  let wire' : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (2 * B)
    | Sum.inl () => fun _ => Sum.inl vF
    | Sum.inr (Sum.inl ()) => fun _ => Sum.inl vT
    | Sum.inr (Sum.inr (Sum.inl ())) => fun q =>
        if h : q.1 < B then Sum.inr ⟨B + q.1, by omega⟩
        else Sum.inl (vQW ⟨q.1 - B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => fun q =>
        if h1 : q.1 < B then Sum.inr ⟨q.1, by omega⟩
        else if h2 : q.1 < 2 * B then Sum.inl (vRem ⟨q.1 - B, by omega⟩)
        else Sum.inl (vQW ⟨q.1 - 2 * B, by have := q.2; dsimp only [arity] at this; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun q =>
        if h1 : q.1 < B then Sum.inl (vRem ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B then
          if Nat.testBit cCap (q.1 - B) then Sum.inl vT else Sum.inl vF
        else Sum.inl vT
  have hTriv : ∀ m : Mod, (net' m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact hMulT
    · exact hAddT
    · exact hLeT
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net' hTriv wire'
  refine ⟨N, hT, ?_, ?_⟩
  · intro x L q; rw [hE x]
    let good : IntVar → Bool
      | Sum.inl () => false
      | Sum.inr (Sum.inl ()) => true
      | Sum.inr (Sum.inr (Sum.inl i)) => Nat.testBit (q * w) i.1
      | Sum.inr (Sum.inr (Sum.inr i)) => Nat.testBit (q * w - L) i.1
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net' m).eval (fun p => Sum.elim assign x (wire' m p))) =
        if assign = good then if q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w then 1 else 0 else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 0 ∨
          (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
        · dsimp only [net', arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net', arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_mul.eval _ = 0 ∨ _; rw [hMulE]; split_ifs <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net' m).eval (fun p => Sum.elim assign x (wire' m p)) = 1) ↔
          (assign = good ∧ q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w) := by
        constructor
        · intro hall
          have hF : assign vF = false := by
            have h1 := hall (Sum.inl ()); dsimp only [net', wire'] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT' : assign vT = true := by
            have h1 := hall (Sum.inr (Sum.inl ())); dsimp only [net', wire'] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hM := hall (Sum.inr (Sum.inr (Sum.inl ())))
          change N_mul.eval _ = 1 at hM; rw [hMulE, hite1] at hM
          have hM1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q := by
            dsimp only [q]; congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hM2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vQW i)) := by
            congr 1; funext i; dsimp only [wire']
            have hnot : ¬ (B + i.1 < B) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hM1, hM2] at hM
          have hA := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          change N_add.eval _ = 1 at hA; rw [hAddE] at hA; dsimp only [addFunB] at hA; rw [hite1] at hA
          have hA1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = L := by
            dsimp only [L]; congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hA2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vRem i)) := by
            congr 1; funext i; dsimp only [wire']
            have h1' : ¬ (B + i.1 < B) := by omega
            have h2' : B + i.1 < 2 * B := by omega
            simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          have hA3 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨2 * B + i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vQW i)) := by
            congr 1; funext i; dsimp only [wire']
            have h1' : ¬ (2 * B + i.1 < B) := by omega
            have h2' : ¬ (2 * B + i.1 < 2 * B) := by omega
            simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
          rw [hA1, hA2, hA3] at hA
          have hL := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          change N_le.eval _ = 1 at hL; rw [hLeE] at hL; dsimp only [leFunB] at hL; rw [hite1] at hL
          have hL1 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) =
              bitsToNat (fun i : Fin B => assign (vRem i)) := by
            congr 1; funext i; dsimp only [wire']; simp [i.2]
          have hL2 : bitsToNat (fun i : Fin B =>
              Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = cCap := by
            have hfun : (fun i : Fin B => Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨B + i.1, by dsimp only [arity]; omega⟩)) = (fun i : Fin B => Nat.testBit cCap i.1) := by
              funext i; dsimp only [wire']
              have h1' : ¬ (B + i.1 < B) := by omega
              have h2' : B + i.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
              cases Nat.testBit cCap i.1 <;> simp [hF, hT']
            rw [hfun, bitsToNat_natToBits hcCap_lt]
          have hL3 : Sum.elim assign x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨2 * B, by dsimp only [arity]; omega⟩) = true := by
            dsimp only [wire']
            have h1' : ¬ (2 * B < B) := by omega
            simp [h1', hT']
          rw [hL1, hL2, hL3] at hL
          have hRemLe : bitsToNat (fun i : Fin B => assign (vRem i)) ≤ cCap := of_decide_eq_true hL.symm
          have hRemLt : bitsToNat (fun i : Fin B => assign (vRem i)) < w := by
            have : cCap ≤ w - 1 := min_le_left _ _; omega
          have hQWlt : q * w < 2 ^ B := hM ▸ bitsToNat_lt _
          have hRemEq : bitsToNat (fun i : Fin B => assign (vRem i)) = q * w - L := by omega
          have hQWEq : (fun i : Fin B => assign (vQW i)) = (fun i : Fin B => Nat.testBit (q * w) i.1) :=
            bitsToNat_injective (hM.symm.trans (bitsToNat_natToBits hQWlt).symm)
          have hRemBits : (fun i : Fin B => assign (vRem i)) = (fun i : Fin B => Nat.testBit (q * w - L) i.1) :=
            bitsToNat_injective (hRemEq.trans (bitsToNat_natToBits (by omega)).symm)
          have hAss : assign = good := by
            funext u; rcases u with ⟨⟩ | ⟨⟩ | i | i
            · exact hF
            · exact hT'
            · exact congrFun hQWEq i
            · exact congrFun hRemBits i
          exact ⟨hAss, hQWlt, by omega, by omega⟩
        · rintro ⟨rfl, hQWlt, hLle, hQWub⟩ m
          have hQWbits : bitsToNat (fun i : Fin B => good (vQW i)) = q * w := bitsToNat_natToBits hQWlt
          have hRembits : bitsToNat (fun i : Fin B => good (vRem i)) = q * w - L :=
            bitsToNat_natToBits (by omega)
          rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
          · dsimp only [net', wire']; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net', wire']; rw [singleVertNet_eval, hite1]; rfl
          · change N_mul.eval _ = 1; rw [hMulE, hite1]
            have hM1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q := by
              dsimp only [q]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hM2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inl ()))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = q * w := by
              rw [← hQWbits]; congr 1; funext i; dsimp only [wire']
              have hnot : ¬ (B + i.1 < B) := by omega
              simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            rw [hM1, hM2]
          · change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            have hA1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = L := by
              dsimp only [L]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hA2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = q * w - L := by
              rw [← hRembits]; congr 1; funext i; dsimp only [wire']
              have h1' : ¬ (B + i.1 < B) := by omega
              have h2' : B + i.1 < 2 * B := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            have hA3 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ⟨2 * B + i.1, by dsimp only [arity]; omega⟩)) = q * w := by
              rw [← hQWbits]; congr 1; funext i; dsimp only [wire']
              have h1' : ¬ (2 * B + i.1 < B) := by omega
              have h2' : ¬ (2 * B + i.1 < 2 * B) := by omega
              simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
            rw [hA1, hA2, hA3]; omega
          · change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            have hL1 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨i.1, by dsimp only [arity]; omega⟩)) = q * w - L := by
              rw [← hRembits]; congr 1; funext i; dsimp only [wire']; simp [i.2]
            have hL2 : bitsToNat (fun i : Fin B =>
                Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨B + i.1, by dsimp only [arity]; omega⟩)) = cCap := by
              have hfun : (fun i : Fin B => Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                  ⟨B + i.1, by dsimp only [arity]; omega⟩)) = (fun i : Fin B => Nat.testBit cCap i.1) := by
                funext i; dsimp only [wire']
                have h1' : ¬ (B + i.1 < B) := by omega
                have h2' : B + i.1 < 2 * B := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit cCap i.1 <;> rfl
              rw [hfun, bitsToNat_natToBits hcCap_lt]
            have hL3 : Sum.elim good x (wire' (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ⟨2 * B, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire']
              have h1' : ¬ (2 * B < B) := by omega
              simp [h1', good, vT]
            rw [hL1, hL2, hL3]
            symm; exact decide_eq_true (le_min (by omega) (by omega))
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : q * w < 2 ^ B ∧ L ≤ q * w ∧ q * w < L + w
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ u : Unit, 3 * (net' (Sum.inl u)).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have s2 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inl u))).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have s3 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inl u)))).size) ≤
        3 * ((3 * C_arith + 40) * (B + 1) ^ 2) := by
      rw [Fintype.sum_unique]; exact Nat.mul_le_mul_left 3 hMulSz
    have s4 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))).size) ≤
        3 * (C_arith * (B + 1)) := by
      rw [Fintype.sum_unique]; change 3 * N_add.size ≤ _; rw [hAddSz]; exact Nat.mul_le_mul_left 3 (hAdd B)
    have s5 : (∑ u : Unit, 3 * (net' (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))).size) ≤
        3 * (C_arith * (B + 1)) := by
      rw [Fintype.sum_unique]; change 3 * N_le.size ≤ _; rw [hLeSz]; exact Nat.mul_le_mul_left 3 (hLe B)
    have hcard : Fintype.card IntVar = 2 + 2 * B := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
    have hB1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hB_le : 2 * B ≤ 2 * (B + 1) ^ 2 := by nlinarith
    rw [s1, s2, hcard]
    nlinarith

/-- Self-contained trivalent network for `prefixIncFun` (no `hWide` needed!), built directly
    from `leFun` in size `O((N_t + 1) * (B_own + 1))`. -/
private lemma prefixIncNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (N_t B_own : ℕ) :
    let slotW : ℕ := 1 + B_own
    ∃ N : TensorNet K (N_t * slotW),
      N.isTrivalent ∧
      (∀ x : Fin (N_t * slotW) → Bool,
        let act (i : Fin N_t) : Bool :=
          x ⟨i.1 * slotW, by
            have h1 := Nat.mul_le_mul_right slotW (show i.1 + 1 ≤ N_t by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
        let owner (i : Fin N_t) : ℕ :=
          bitsToNat fun b : Fin B_own =>
            x ⟨i.1 * slotW + 1 + b.1, by
              have h1 := Nat.mul_le_mul_right slotW (show i.1 + 1 ≤ N_t by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
        N.eval x =
          if ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
              act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
          then 1 else 0) ∧
      N.size ≤ (3 * C_arith + 20) * (N_t + 1) * (B_own + 1) := by
  intro slotW
  let leFunB : (Fin (2 * B_own + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_own, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_own => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_own => y ⟨B_own + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunB
  let IntVar := Unit ⊕ Fin N_t
  let Mod := Unit ⊕ Fin N_t ⊕ Fin N_t
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 2 * B_own + 1
    | Sum.inr (Sum.inr _) => 3
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl _) => N_le
    | Sum.inr (Sum.inr _) =>
        singleVertNet 3 (fun a => if a 0 = true → a 1 = true ∧ a 2 = false then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (N_t * slotW)
    | Sum.inl () => fun _ => Sum.inl (Sum.inl ())
    | Sum.inr (Sum.inl i) => fun q =>
        if hi : i.1 + 1 < N_t then
          if h1 : q.1 < B_own then
            Sum.inr ⟨(i.1 + 1) * slotW + 1 + q.1, by
              have h2 := Nat.mul_le_mul_right slotW (show i.1 + 1 + 1 ≤ N_t by omega)
              rw [Nat.add_mul, one_mul] at h2; dsimp only [slotW] at h2 ⊢; omega⟩
          else if h2 : q.1 < 2 * B_own then
            Sum.inr ⟨i.1 * slotW + 1 + (q.1 - B_own), by
              have h3 := Nat.mul_le_mul_right slotW (show i.1 + 1 ≤ N_t by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [slotW] at h3 ⊢; omega⟩
          else Sum.inl (Sum.inr i)
        else if q.1 < 2 * B_own then Sum.inl (Sum.inl ()) else Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr i) => fun q =>
        if hi : i.1 + 1 < N_t then
          if q.1 = 0 then
            Sum.inr ⟨(i.1 + 1) * slotW, by
              have h2 := Nat.mul_le_mul_right slotW (show i.1 + 1 + 1 ≤ N_t by omega)
              rw [Nat.add_mul, one_mul] at h2; dsimp only [slotW] at h2 ⊢; omega⟩
          else if q.1 = 1 then
            Sum.inr ⟨i.1 * slotW, by
              have h2 := Nat.mul_le_mul_right slotW (show i.1 + 1 ≤ N_t by omega)
              rw [Nat.add_mul, one_mul] at h2; dsimp only [slotW] at h2 ⊢; omega⟩
          else Sum.inl (Sum.inr i)
        else Sum.inl (Sum.inl ())
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | i | i
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
    · exact hLeT
    · exact singleVertNet_triv (by dsimp only [arity]; omega) _
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x act owner; rw [hE x]
    let good : IntVar → Bool
      | Sum.inl () => false
      | Sum.inr i =>
          if hi : i.1 + 1 < N_t then decide (owner ⟨i.1 + 1, hi⟩ ≤ owner i) else true
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
              act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
          then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | i | i
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
              act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩) := by
        constructor
        · intro hall
          have hF : assign (Sum.inl ()) = false := by
            have h1 := hall (Sum.inl ()); dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hLeEq : ∀ i : Fin N_t, assign (Sum.inr i) = good (Sum.inr i) := by
            intro i; have h1 := hall (Sum.inr (Sum.inl i)); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunB] at h1; rw [hite1] at h1
            by_cases hi : i.1 + 1 < N_t
            · have ha : bitsToNat (fun b : Fin B_own =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨b.1, by dsimp only [arity]; omega⟩)) =
                  owner ⟨i.1 + 1, hi⟩ := by
                dsimp only [owner]; congr 1; funext b; dsimp only [wire]; simp [hi, b.2]
              have hb : bitsToNat (fun b : Fin B_own =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨B_own + b.1, by dsimp only [arity]; omega⟩)) =
                  owner i := by
                dsimp only [owner]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_own + b.1 < B_own) := by omega
                have h2' : B_own + b.1 < 2 * B_own := by omega
                simp [hi, h1', h2']
              have hc : Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨2 * B_own, by dsimp only [arity]; omega⟩) =
                  assign (Sum.inr i) := by
                dsimp only [wire]
                have h1' : ¬ (2 * B_own < B_own) := by omega
                simp [hi, h1']
              rw [ha, hb, hc] at h1; simpa [good, hi] using h1
            · have ha : bitsToNat (fun b : Fin B_own =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h1' : b.1 < 2 * B_own := by omega
                  simp [hi, h1', hF]
              have hb : bitsToNat (fun b : Fin B_own =>
                  Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨B_own + b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h1' : B_own + b.1 < 2 * B_own := by omega
                  simp [hi, h1', hF]
              have hc : Sum.elim assign x (wire (Sum.inr (Sum.inl i)) ⟨2 * B_own, by dsimp only [arity]; omega⟩) =
                  assign (Sum.inr i) := by dsimp only [wire]; simp [hi]
              rw [ha, hb, hc] at h1; simpa [good, hi] using h1
          have hAss : assign = good := by
            funext u; rcases u with ⟨⟩ | i
            · exact hF
            · exact hLeEq i
          refine ⟨hAss, fun i hi hact' => ?_⟩
          have h1 := hall (Sum.inr (Sum.inr i)); dsimp only [net, wire] at h1
          rw [singleVertNet_eval, hite1] at h1
          simp only [hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
            Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl,
            hLeEq i, good] at h1
          obtain ⟨ho, hleF⟩ := h1 hact'
          have hnotle := of_decide_eq_false hleF
          exact ⟨ho, by omega⟩
        · rintro ⟨rfl, hmono⟩ m
          rcases m with ⟨⟩ | i | i
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            by_cases hi : i.1 + 1 < N_t
            · have ha : bitsToNat (fun b : Fin B_own =>
                  Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨b.1, by dsimp only [arity]; omega⟩)) =
                  owner ⟨i.1 + 1, hi⟩ := by
                dsimp only [owner]; congr 1; funext b; dsimp only [wire]; simp [hi, b.2]
              have hb : bitsToNat (fun b : Fin B_own =>
                  Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨B_own + b.1, by dsimp only [arity]; omega⟩)) =
                  owner i := by
                dsimp only [owner]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_own + b.1 < B_own) := by omega
                have h2' : B_own + b.1 < 2 * B_own := by omega
                simp [hi, h1', h2']
              have hc : Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨2 * B_own, by dsimp only [arity]; omega⟩) =
                  good (Sum.inr i) := by
                dsimp only [wire]
                have h1' : ¬ (2 * B_own < B_own) := by omega
                simp [hi, h1']
              rw [ha, hb, hc]; simp [good, hi]
            · have ha : bitsToNat (fun b : Fin B_own =>
                  Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h1' : b.1 < 2 * B_own := by omega
                  simp [hi, h1', good]
              have hb : bitsToNat (fun b : Fin B_own =>
                  Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨B_own + b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h1' : B_own + b.1 < 2 * B_own := by omega
                  simp [hi, h1', good]
              have hc : Sum.elim good x (wire (Sum.inr (Sum.inl i)) ⟨2 * B_own, by dsimp only [arity]; omega⟩) =
                  good (Sum.inr i) := by dsimp only [wire]; simp [hi]
              rw [ha, hb, hc]; simp [good, hi]
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            by_cases hi : i.1 + 1 < N_t
            · simp only [hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
                Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl, good]
              intro hact'
              obtain ⟨ho, hlt⟩ := hmono i hi hact'
              exact ⟨ho, decide_eq_false (by omega)⟩
            · simp only [hi, ↓reduceDIte, Sum.elim_inl, good, Bool.false_eq_true, false_implies]
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
            act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  · refine le_trans hS ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ u : Unit, 3 * (net (Sum.inl u)).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have s2 : (∑ i : Fin N_t, 3 * (net (Sum.inr (Sum.inl i))).size) ≤
        3 * C_arith * N_t * (B_own + 1) := by
      have : ∀ i : Fin N_t, 3 * (net (Sum.inr (Sum.inl i))).size = 3 * N_le.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hL : N_le.size ≤ C_arith * (B_own + 1) := by rw [hLeSz]; exact hLe B_own
      calc N_t * (3 * N_le.size) ≤ N_t * (3 * (C_arith * (B_own + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hL)
        _ = 3 * C_arith * N_t * (B_own + 1) := by ring
    have s3 : (∑ i : Fin N_t, 3 * (net (Sum.inr (Sum.inr i))).size) = 12 * N_t := by
      have : ∀ i : Fin N_t, 3 * (net (Sum.inr (Sum.inr i))).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have hcard : Fintype.card IntVar = 1 + N_t := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    rw [s1, s3, hcard]; dsimp only [slotW]
    nlinarith

/-! ## Section 2: Part 1 — Unconditional Batcher Run-Length Expansion -/

private lemma prefSum_mono {R : ℕ} (len : Fin R → ℕ) {r₁ r₂ : Fin R} (h : r₁.1 < r₂.1) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') + len r₁ ≤
    ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r' := by
  have hsub : insert r₁ (Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1)) ⊆
      Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1) := by
    intro r' hr'
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
    rcases hr' with rfl | hlt <;> omega
  have hsum := Finset.sum_le_sum_of_subset (f := len) hsub
  rw [Finset.sum_insert (by simp), add_comm] at hsum
  exact hsum

private lemma prefSum_add_le_tot {R : ℕ} (len : Fin R → ℕ) (r : Fin R) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r ≤
    ∑ r' : Fin R, len r' := by
  have hsub : insert r (Finset.univ.filter (fun r' : Fin R => r'.1 < r.1)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset (f := len) hsub
  rw [Finset.sum_insert (by simp), add_comm] at hsum
  exact hsum

private lemma exists_unique_run_of_lt_tot {R : ℕ} (len : Fin R → ℕ) (p : ℕ)
    (hp : p < ∑ r : Fin R, len r) :
    ∃! r : Fin R,
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') ≤ p ∧
      p < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r := by
  let pref (k : ℕ) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k), len r'
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hprefR : pref R = ∑ r : Fin R, len r := by
    dsimp only [pref]
    rw [Finset.filter_true_of_mem fun r _ => r.2]
  have hprefStep : ∀ (k : ℕ) (hk : k < R), pref (k + 1) = pref k + len ⟨k, hk⟩ := by
    intro k hk; dsimp only [pref]
    have hfs : Finset.univ.filter (fun r' : Fin R => r'.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun r' : Fin R => r'.1 < k)) := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases he : r'.1 = k
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | h) <;> [simp; omega]
    rw [hfs, Finset.sum_insert (by simp), add_comm]
  have hex : ∃ r : Fin R, pref r.1 ≤ p ∧ p < pref r.1 + len r := by
    have hInd : ∀ k : ℕ, k ≤ R → p < pref k → ∃ r : Fin R, r.1 < k ∧ pref r.1 ≤ p ∧ p < pref r.1 + len r := by
      intro k
      induction k with
      | zero => intro _ hlt; rw [hpref0] at hlt; omega
      | succ k ih =>
        intro hk hlt
        rw [hprefStep k (by omega)] at hlt
        by_cases hprev : p < pref k
        · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) hprev
          exact ⟨r, by omega, h1, h2⟩
        · exact ⟨⟨k, by omega⟩, by show k < k + 1; omega, Nat.le_of_not_lt hprev, hlt⟩
    obtain ⟨r, _, h1, h2⟩ := hInd R le_rfl (hprefR.symm ▸ hp)
    exact ⟨r, h1, h2⟩
  obtain ⟨r₀, h1, h2⟩ := hex
  refine ⟨r₀, ⟨h1, h2⟩, fun r ⟨hr1, hr2⟩ => ?_⟩
  dsimp only [pref] at h1 h2 hr1 hr2
  rcases lt_trichotomy r.1 r₀.1 with hlt | heq | hgt
  · have hm := prefSum_mono len hlt; omega
  · exact Fin.ext heq
  · have hm := prefSum_mono len hgt; omega

private lemma runExpand_canonical_exists_unique (R_run T_buf W_tag : ℕ)
    (len : Fin R_run → ℕ) (tag : Fin R_run → (Fin W_tag → Bool))
    (_htot : (∑ r : Fin R_run, len r) ≤ T_buf) :
    let prefSum (r : Fin R_run) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
    let totLen : ℕ := ∑ r : Fin R_run, len r
    ∃! data : (Fin T_buf → Bool) × (Fin T_buf → (Fin W_tag → Bool)) × (Fin T_buf → ℕ),
      let act := data.1
      let tagOut := data.2.1
      let offOut := data.2.2
      ∀ pos : Fin T_buf,
        if pos.1 < totLen then
          act pos = true ∧
          ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
            tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
        else
          act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0 := by
  intro prefSum totLen
  let act0 (pos : Fin T_buf) : Bool := decide (pos.1 < totLen)
  let runOf (pos : Fin T_buf) (h : pos.1 < totLen) : Fin R_run :=
    (exists_unique_run_of_lt_tot len pos.1 h).choose
  have hRunSpec : ∀ (pos : Fin T_buf) (h : pos.1 < totLen),
      prefSum (runOf pos h) ≤ pos.1 ∧ pos.1 < prefSum (runOf pos h) + len (runOf pos h) :=
    fun pos h => (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.1
  let tag0 (pos : Fin T_buf) : Fin W_tag → Bool :=
    if h : pos.1 < totLen then tag (runOf pos h) else fun _ => false
  let off0 (pos : Fin T_buf) : ℕ :=
    if h : pos.1 < totLen then pos.1 - prefSum (runOf pos h) else 0
  refine ⟨(act0, tag0, off0), ?_, ?_⟩
  · intro pos
    by_cases h : pos.1 < totLen
    · rw [if_pos h]
      refine ⟨decide_eq_true h, runOf pos h, (hRunSpec pos h).1, (hRunSpec pos h).2, ?_, ?_⟩
      · dsimp only [tag0]; rw [dif_pos h]
      · dsimp only [off0]; rw [dif_pos h]
    · rw [if_neg h]
      exact ⟨decide_eq_false h, fun b => by dsimp only [tag0]; rw [dif_neg h], by dsimp only [off0]; rw [dif_neg h]⟩
  · rintro ⟨act1, tag1, off1⟩ hspec
    dsimp only at hspec
    have ha : act1 = act0 := funext fun pos => by
      have hp := hspec pos
      by_cases h : pos.1 < totLen
      · rw [if_pos h] at hp; exact hp.1.trans (decide_eq_true h).symm
      · rw [if_neg h] at hp; exact hp.1.trans (decide_eq_false h).symm
    have ht : tag1 = tag0 := funext fun pos => by
      have hp := hspec pos
      by_cases h : pos.1 < totLen
      · rw [if_pos h] at hp
        obtain ⟨_, r, hr1, hr2, htr, _⟩ := hp
        have hreq : r = runOf pos h :=
          (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.2 r ⟨hr1, hr2⟩
        dsimp only [tag0]; rw [dif_pos h, ← hreq]; exact htr
      · rw [if_neg h] at hp
        dsimp only [tag0]; rw [dif_neg h]; funext b; exact hp.2.1 b
    have ho : off1 = off0 := funext fun pos => by
      have hp := hspec pos
      by_cases h : pos.1 < totLen
      · rw [if_pos h] at hp
        obtain ⟨_, r, hr1, hr2, _, hor⟩ := hp
        have hreq : r = runOf pos h :=
          (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.2 r ⟨hr1, hr2⟩
        dsimp only [off0]; rw [dif_pos h, ← hreq]; exact hor
      · rw [if_neg h] at hp
        dsimp only [off0]; rw [dif_neg h]; exact hp.2.2
    simp only [Prod.mk.injEq]; exact ⟨ha, ht, ho⟩

private inductive ReVar (R_run T_buf B_pos : ℕ) : Type
  | vFalse
  | vTrue
  | vPref (r : Fin (R_run + 1)) (b : Fin B_pos)
  | vLenZero (r : Fin R_run)
  | vActA (r : Fin R_run)
  | vOffZero (pos : Fin T_buf)
  | vActB (pos : Fin T_buf)
  | vLeTot (pos : Fin T_buf)
  | vCont (pos : Fin T_buf)
  | vOffPlus (pos : Fin T_buf) (b : Fin B_pos)
  deriving DecidableEq

private def reVarEquiv (R_run T_buf B_pos : ℕ) :
    ReVar R_run T_buf B_pos ≃
      (Unit ⊕ Unit) ⊕ (Fin (R_run + 1) × Fin B_pos) ⊕
      (Fin R_run ⊕ Fin R_run) ⊕
      (Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf) ⊕
      (Fin T_buf × Fin B_pos) where
  toFun
    | .vFalse => Sum.inl (Sum.inl ())
    | .vTrue => Sum.inl (Sum.inr ())
    | .vPref r b => Sum.inr (Sum.inl (r, b))
    | .vLenZero r => Sum.inr (Sum.inr (Sum.inl (Sum.inl r)))
    | .vActA r => Sum.inr (Sum.inr (Sum.inl (Sum.inr r)))
    | .vOffZero p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))
    | .vActB p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))))
    | .vLeTot p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p))))))
    | .vCont p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr p))))))
    | .vOffPlus p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, b))))
  invFun
    | Sum.inl (Sum.inl ()) => .vFalse
    | Sum.inl (Sum.inr ()) => .vTrue
    | Sum.inr (Sum.inl (r, b)) => .vPref r b
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl r))) => .vLenZero r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr r))) => .vActA r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))) => .vOffZero p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))) => .vActB p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))))) => .vLeTot p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr p)))))) => .vCont p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, b)))) => .vOffPlus p b
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩) | ⟨r, b⟩ | (r | r) | (p | p | p | p) | ⟨p, b⟩ <;> rfl

private instance instFintypeReVar (R_run T_buf B_pos : ℕ) : Fintype (ReVar R_run T_buf B_pos) :=
  Fintype.ofEquiv _ (reVarEquiv R_run T_buf B_pos).symm

private inductive ReMod (R_run T_buf B_pos : ℕ) : Type
  | mFalse
  | mTrue
  | mPref0 (b : Fin B_pos)
  | mPrefStep (r : Fin R_run)
  | mTotLe
  | mLenZero (r : Fin R_run)
  | mActA (r : Fin R_run)
  | mOffZero (pos : Fin T_buf)
  | mActB (pos : Fin T_buf)
  | mLeTot (pos : Fin T_buf)
  | mActEq (pos : Fin T_buf)
  | mZeroTag (pos : Fin T_buf)
  | mZeroOff (pos : Fin T_buf)
  | mFirstZero
  | mContDef (pos : Fin T_buf)
  | mOffPlus (pos : Fin T_buf)
  | mStepOff (pos : Fin T_buf)
  | mStepTag (pos : Fin T_buf)
  | mMatch
  deriving DecidableEq

private def reModEquiv (R_run T_buf B_pos : ℕ) :
    ReMod R_run T_buf B_pos ≃
      (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
      Fin B_pos ⊕
      (Fin R_run ⊕ Fin R_run ⊕ Fin R_run) ⊕
      (Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf) ⊕
      (Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mTotLe => Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))
    | .mFirstZero => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    | .mPref0 b => Sum.inr (Sum.inl b)
    | .mPrefStep r => Sum.inr (Sum.inr (Sum.inl (Sum.inl r)))
    | .mLenZero r => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl r))))
    | .mActA r => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr r))))
    | .mOffZero p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))
    | .mActB p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))))
    | .mLeTot p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p))))))
    | .mActEq p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
    | .mZeroTag p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))))
    | .mZeroOff p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    | .mContDef p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
    | .mOffPlus p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
    | .mStepOff p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
    | .mStepTag p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => .mTotLe
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .mFirstZero
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .mMatch
    | Sum.inr (Sum.inl b) => .mPref0 b
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl r))) => .mPrefStep r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl r)))) => .mLenZero r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr r)))) => .mActA r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))) => .mOffZero p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))) => .mActB p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))))) => .mLeTot p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .mActEq p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))) => .mZeroTag p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .mZeroOff p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .mContDef p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) => .mOffPlus p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .mStepOff p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))) => .mStepTag p
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | b | (r | r | r) | (p | p | p | p | p) | (p | p | p | p | p) <;> rfl

private instance instFintypeReMod (R_run T_buf B_pos : ℕ) : Fintype (ReMod R_run T_buf B_pos) :=
  Fintype.ofEquiv _ (reModEquiv R_run T_buf B_pos).symm

private lemma sum_reMod {R_run T_buf B_pos : ℕ} (f : ReMod R_run T_buf B_pos → ℕ) :
    (∑ m : ReMod R_run T_buf B_pos, f m) =
      f .mFalse + f .mTrue + f .mTotLe + f .mFirstZero + f .mMatch +
      (∑ b : Fin B_pos, f (.mPref0 b)) +
      (∑ r : Fin R_run, f (.mPrefStep r)) +
      (∑ r : Fin R_run, f (.mLenZero r)) +
      (∑ r : Fin R_run, f (.mActA r)) +
      (∑ p : Fin T_buf, f (.mOffZero p)) +
      (∑ p : Fin T_buf, f (.mActB p)) +
      (∑ p : Fin T_buf, f (.mLeTot p)) +
      (∑ p : Fin T_buf, f (.mActEq p)) +
      (∑ p : Fin T_buf, f (.mZeroTag p)) +
      (∑ p : Fin T_buf, f (.mZeroOff p)) +
      (∑ p : Fin T_buf, f (.mContDef p)) +
      (∑ p : Fin T_buf, f (.mOffPlus p)) +
      (∑ p : Fin T_buf, f (.mStepOff p)) +
      (∑ p : Fin T_buf, f (.mStepTag p)) := by
  rw [Fintype.sum_equiv (reModEquiv R_run T_buf B_pos) f (fun y => f ((reModEquiv R_run T_buf B_pos).symm y))
    (fun m => by cases m <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, reModEquiv]
  change (f .mFalse + (f .mTrue + (f .mTotLe + (f .mFirstZero + f .mMatch)))) +
    ((∑ b : Fin B_pos, f (.mPref0 b)) +
     (((∑ r : Fin R_run, f (.mPrefStep r)) + ((∑ r : Fin R_run, f (.mLenZero r)) + (∑ r : Fin R_run, f (.mActA r)))) +
      (((∑ p : Fin T_buf, f (.mOffZero p)) + ((∑ p : Fin T_buf, f (.mActB p)) +
        ((∑ p : Fin T_buf, f (.mLeTot p)) + ((∑ p : Fin T_buf, f (.mActEq p)) +
         (∑ p : Fin T_buf, f (.mZeroTag p)))))) +
       ((∑ p : Fin T_buf, f (.mZeroOff p)) + ((∑ p : Fin T_buf, f (.mContDef p)) +
        ((∑ p : Fin T_buf, f (.mOffPlus p)) + ((∑ p : Fin T_buf, f (.mStepOff p)) +
         (∑ p : Fin T_buf, f (.mStepTag p))))))))) = _
  omega

/-- Extracted wiring for `mMatch` inside `batcherRunExpand_bound`. -/
private def reMatchWire (R_run T_buf B_pos W_tag : ℕ)
    (p : Fin ((R_run + T_buf) * (1 + B_pos + W_tag))) :
    ReVar R_run T_buf B_pos ⊕ Fin (R_run * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos)) :=
  let recW := 1 + B_pos + W_tag
  let runW := B_pos + W_tag
  let bufW := 1 + W_tag + B_pos
  if hA : p.1 < R_run * recW then
    let r : Fin R_run := ⟨p.1 / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm R_run recW))⟩
    let q : ℕ := p.1 % recW
    if hq0 : q = 0 then Sum.inl (.vActA r)
    else if hq1 : q < 1 + B_pos then Sum.inl (.vPref ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩)
    else
      Sum.inr ⟨r.1 * runW + B_pos + (q - (1 + B_pos)), by
        have hqlt : q < recW := Nat.mod_lt p.1 (by dsimp only [recW]; omega)
        have h1 : (r.1 + 1) * runW ≤ R_run * runW := Nat.mul_le_mul_right runW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, recW] at h1 hqlt ⊢; omega⟩
  else
    let off : ℕ := p.1 - R_run * recW
    have hoff_lt : off < T_buf * recW := by
      have hp : p.1 < R_run * recW + T_buf * recW := lt_of_lt_of_eq p.2 (Nat.add_mul R_run T_buf recW)
      dsimp only [off]; omega
    let pos : Fin T_buf := ⟨off / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm T_buf recW))⟩
    let q : ℕ := off % recW
    if hq0 : q = 0 then Sum.inl (.vActB pos)
    else if hq1 : q < 1 + B_pos then
      if Nat.testBit pos.1 (q - 1) then Sum.inl .vTrue else Sum.inl .vFalse
    else
      Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + (q - (1 + B_pos)), by
        have hqlt : q < recW := Nat.mod_lt off (by dsimp only [recW]; omega)
        have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW, recW] at h1 hqlt ⊢; omega⟩

private lemma reMatchWire_eval (R_run T_buf B_pos W_tag : ℕ) (hBp : T_buf < 2 ^ B_pos)
    (x : Fin (R_run * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos)) → Bool)
    (assign : ReVar R_run T_buf B_pos → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    let recW := 1 + B_pos + W_tag
    let runW := B_pos + W_tag
    let bufW := 1 + W_tag + B_pos
    (∀ r : Fin R_run, Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨r.1 * recW, by
        have h1 := Nat.mul_le_mul_right recW (show r.1 + 1 ≤ R_run + T_buf by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) = assign (.vActA r)) ∧
    (∀ r : Fin R_run, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨r.1 * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show r.1 + 1 ≤ R_run + T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩)) =
      bitsToNat (fun b : Fin B_pos => assign (.vPref ⟨r.1, by omega⟩ b))) ∧
    (∀ (r : Fin R_run) (b : Fin W_tag),
        Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨r.1 * recW + 1 + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show r.1 + 1 ≤ R_run + T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
        x ⟨r.1 * runW + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right runW (show r.1 + 1 ≤ R_run by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩) ∧
    (∀ pos : Fin T_buf, Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨(R_run + pos.1) * recW, by
        have h1 := Nat.mul_le_mul_right recW (show R_run + pos.1 + 1 ≤ R_run + T_buf by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) = assign (.vActB pos)) ∧
    (∀ pos : Fin T_buf, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨(R_run + pos.1) * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show R_run + pos.1 + 1 ≤ R_run + T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩)) = pos.1) ∧
    (∀ (pos : Fin T_buf) (b : Fin W_tag),
        Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag ⟨(R_run + pos.1) * recW + 1 + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show R_run + pos.1 + 1 ≤ R_run + T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
        x ⟨R_run * runW + pos.1 * bufW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩) := by
  intro recW runW bufW
  have hRecPos : 0 < recW := by dsimp only [recW]; omega
  have hA_lt : ∀ (r : Fin R_run) (q : ℕ), q < recW → r.1 * recW + q < R_run * recW := by
    intro r q hq
    have h1 := Nat.mul_le_mul_right recW (show r.1 + 1 ≤ R_run by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hA_div : ∀ (r : Fin R_run) (q : ℕ), q < recW → (r.1 * recW + q) / recW = r.1 := by
    intro r q hq; rw [Nat.mul_comm r.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hA_mod : ∀ (r : Fin R_run) (q : ℕ), q < recW → (r.1 * recW + q) % recW = q := by
    intro r q hq; rw [Nat.mul_comm r.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have hB_ge : ∀ (pos : Fin T_buf) (q : ℕ), ¬ ((R_run + pos.1) * recW + q < R_run * recW) := by
    intro pos q; rw [Nat.add_mul]; omega
  have hB_div : ∀ (pos : Fin T_buf) (q : ℕ), q < recW →
      ((R_run + pos.1) * recW + q - R_run * recW) / recW = pos.1 := by
    intro pos q hq
    have hsub : (R_run + pos.1) * recW + q - R_run * recW = pos.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm pos.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hB_mod : ∀ (pos : Fin T_buf) (q : ℕ), q < recW →
      ((R_run + pos.1) * recW + q - R_run * recW) % recW = q := by
    intro pos q hq
    have hsub : (R_run + pos.1) * recW + q - R_run * recW = pos.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm pos.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; unfold reMatchWire
    have hlt := hA_lt r 0 hRecPos; rw [add_zero] at hlt
    have hd := hA_div r 0 hRecPos; rw [add_zero] at hd
    have hm := hA_mod r 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inl]
    congr 2; exact Fin.ext hd
  · intro r; congr 1; funext b; unfold reMatchWire
    have hlt : r.1 * recW + 1 + b.1 < R_run * recW := by
      have := hA_lt r (1 + b.1) (by dsimp only [recW]; omega); omega
    have hd : (r.1 * recW + 1 + b.1) / recW = r.1 := by
      have := hA_div r (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    have hm : (r.1 * recW + 1 + b.1) % recW = 1 + b.1 := by
      have := hA_mod r (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    have hne0 : 1 + b.1 ≠ 0 := by omega
    have hlt1 : 1 + b.1 < 1 + B_pos := by omega
    have hsub : 1 + b.1 - 1 = b.1 := by omega
    dsimp only [recW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, hne0, hlt1, hsub, Sum.elim_inl]
    congr 1; exact congrArg (fun k => ReVar.vPref k b) (Fin.ext hd)
  · intro r b; unfold reMatchWire
    have hlt : r.1 * recW + 1 + B_pos + b.1 < R_run * recW := by
      have := hA_lt r (1 + B_pos + b.1) (by dsimp only [recW]; omega); omega
    have hd : (r.1 * recW + 1 + B_pos + b.1) / recW = r.1 := by
      have := hA_div r (1 + B_pos + b.1) (by dsimp only [recW]; omega)
      have heq : r.1 * recW + 1 + B_pos + b.1 = r.1 * recW + (1 + B_pos + b.1) := by omega
      rw [heq]; exact this
    have hm : (r.1 * recW + 1 + B_pos + b.1) % recW = 1 + B_pos + b.1 := by
      have := hA_mod r (1 + B_pos + b.1) (by dsimp only [recW]; omega)
      have heq : r.1 * recW + 1 + B_pos + b.1 = r.1 * recW + (1 + B_pos + b.1) := by omega
      rw [heq]; exact this
    have hne0 : 1 + B_pos + b.1 ≠ 0 := by omega
    have hnot1 : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
    have hsub : 1 + B_pos + b.1 - (1 + B_pos) = b.1 := by omega
    dsimp only [recW, runW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, hne0, hnot1, hsub, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro pos; unfold reMatchWire
    have hge := hB_ge pos 0; rw [add_zero] at hge
    have hd := hB_div pos 0 hRecPos; rw [add_zero] at hd
    have hm := hB_mod pos 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inl]
    congr 2; exact Fin.ext hd
  · intro pos
    have hbits : (fun b : Fin B_pos => Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag
        ⟨(R_run + pos.1) * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show R_run + pos.1 + 1 ≤ R_run + T_buf by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩)) =
        (fun b : Fin B_pos => Nat.testBit pos.1 b.1) := by
      funext b; unfold reMatchWire
      have hge : ¬ ((R_run + pos.1) * recW + 1 + b.1 < R_run * recW) := by have := hB_ge pos (1 + b.1); omega
      have hd : ((R_run + pos.1) * recW + 1 + b.1 - R_run * recW) / recW = pos.1 := by
        have := hB_div pos (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hm : ((R_run + pos.1) * recW + 1 + b.1 - R_run * recW) % recW = 1 + b.1 := by
        have := hB_mod pos (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hne0 : 1 + b.1 ≠ 0 := by omega
      have hlt1 : 1 + b.1 < 1 + B_pos := by omega
      have hsub : 1 + b.1 - 1 = b.1 := by omega
      dsimp only [recW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hne0, hlt1, hsub]
      rw [hd]; cases Nat.testBit pos.1 b.1 <;> simp [hF, hT]
    rw [hbits, bitsToNat_natToBits (lt_trans pos.2 hBp)]
  · intro pos b; unfold reMatchWire
    have hge : ¬ ((R_run + pos.1) * recW + 1 + B_pos + b.1 < R_run * recW) := by
      have := hB_ge pos (1 + B_pos + b.1); omega
    have hd : ((R_run + pos.1) * recW + 1 + B_pos + b.1 - R_run * recW) / recW = pos.1 := by
      have := hB_div pos (1 + B_pos + b.1) (by dsimp only [recW]; omega)
      have heq : (R_run + pos.1) * recW + 1 + B_pos + b.1 = (R_run + pos.1) * recW + (1 + B_pos + b.1) := by omega
      rw [heq]; exact this
    have hm : ((R_run + pos.1) * recW + 1 + B_pos + b.1 - R_run * recW) % recW = 1 + B_pos + b.1 := by
      have := hB_mod pos (1 + B_pos + b.1) (by dsimp only [recW]; omega)
      have heq : (R_run + pos.1) * recW + 1 + B_pos + b.1 = (R_run + pos.1) * recW + (1 + B_pos + b.1) := by omega
      rw [heq]; exact this
    have hne0 : 1 + B_pos + b.1 ≠ 0 := by omega
    have hnot1 : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
    have hsub : 1 + B_pos + b.1 - (1 + B_pos) = b.1 := by omega
    dsimp only [recW, runW, bufW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hsub, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])

private lemma batcherRunExpand_size_arith (C_arith C_bs R_run T_buf B_pos W_tag
    N_add_sz N_le_sz N_z_sz N_zt_sz N_zo_sz N_eqB_sz N_eqW_sz N_mt_sz N_sz : ℕ)
    (hAdd : N_add_sz ≤ C_arith * (B_pos + 1))
    (hLe : N_le_sz ≤ C_arith * (B_pos + 1))
    (hZ : N_z_sz ≤ 24 * (B_pos + 1))
    (hZT : N_zt_sz ≤ 12 * (W_tag + 1))
    (hZO : N_zo_sz ≤ 12 * (B_pos + 1))
    (hEqB : N_eqB_sz ≤ 16 * (B_pos + 1))
    (hEqW : N_eqW_sz ≤ 16 * (W_tag + 1))
    (hMt : N_mt_sz ≤ C_bs * 2 ^ (max 1 (Nat.clog 2 (R_run + T_buf))) *
      (max 1 (Nat.clog 2 (R_run + T_buf)) + 1) ^ 2 *
      (B_pos + W_tag + max 1 (Nat.clog 2 (R_run + T_buf)) + 2))
    (hN : N_sz ≤
      6 + 6 + 3 * N_le_sz + 9 + 3 * N_mt_sz + 6 * B_pos +
      R_run * (3 * N_add_sz) + R_run * (3 * N_z_sz) + 9 * R_run +
      T_buf * (3 * N_z_sz) + 12 * T_buf + T_buf * (3 * N_le_sz) + 9 * T_buf +
      T_buf * (3 * N_zt_sz) + T_buf * (3 * N_zo_sz) + 12 * T_buf +
      T_buf * (3 * N_add_sz) + T_buf * (3 * N_eqB_sz) + T_buf * (3 * N_eqW_sz) +
      (2 + (R_run + 1) * B_pos + 2 * R_run + 4 * T_buf + T_buf * B_pos) +
      (R_run * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos))) :
    let k := max 1 (Nat.clog 2 (R_run + T_buf))
    N_sz ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * (B_pos + W_tag + k + 2) := by
  intro k
  let Wtot := B_pos + W_tag + k + 2
  have hRT : R_run + T_buf ≤ 2 ^ k :=
    le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk1)
  have hkSq : 1 ≤ (k + 1) ^ 2 := by nlinarith
  have hWge : 3 ≤ Wtot := by dsimp only [Wtot]; omega
  have hMtB : 3 * N_mt_sz ≤ 3 * C_bs * 2 ^ k * (k + 1) ^ 2 * Wtot := by
    calc 3 * N_mt_sz ≤ 3 * (C_bs * 2 ^ k * (k + 1) ^ 2 * Wtot) := Nat.mul_le_mul_left 3 hMt
      _ = 3 * C_bs * 2 ^ k * (k + 1) ^ 2 * Wtot := by ring
  have hLin : 6 + 6 + 3 * N_le_sz + 9 + 6 * B_pos +
      R_run * (3 * N_add_sz) + R_run * (3 * N_z_sz) + 9 * R_run +
      T_buf * (3 * N_z_sz) + 12 * T_buf + T_buf * (3 * N_le_sz) + 9 * T_buf +
      T_buf * (3 * N_zt_sz) + T_buf * (3 * N_zo_sz) + 12 * T_buf +
      T_buf * (3 * N_add_sz) + T_buf * (3 * N_eqB_sz) + T_buf * (3 * N_eqW_sz) +
      (2 + (R_run + 1) * B_pos + 2 * R_run + 4 * T_buf + T_buf * B_pos) +
      (R_run * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos)) ≤
      (12 * C_arith + 400) * 2 ^ k * Wtot := by
    have h1 : 3 * N_le_sz ≤ 3 * C_arith * Wtot := by
      have : B_pos + 1 ≤ Wtot := by dsimp only [Wtot]; omega
      nlinarith
    have h2 : (R_run + T_buf) * (3 * N_add_sz) ≤ 3 * C_arith * 2 ^ k * Wtot := by
      have hA : 3 * N_add_sz ≤ 3 * C_arith * Wtot := by
        have : B_pos + 1 ≤ Wtot := by dsimp only [Wtot]; omega
        nlinarith
      calc (R_run + T_buf) * (3 * N_add_sz) ≤ 2 ^ k * (3 * C_arith * Wtot) :=
            Nat.mul_le_mul hRT hA
        _ = 3 * C_arith * 2 ^ k * Wtot := by ring
    have h3 : T_buf * (3 * N_le_sz) ≤ 3 * C_arith * 2 ^ k * Wtot := by
      calc T_buf * (3 * N_le_sz) ≤ 2 ^ k * (3 * C_arith * Wtot) :=
            Nat.mul_le_mul (by omega) h1
        _ = 3 * C_arith * 2 ^ k * Wtot := by ring
    have h4 : (R_run + T_buf) * (3 * N_z_sz) ≤ 72 * 2 ^ k * Wtot := by
      have : 3 * N_z_sz ≤ 72 * Wtot := by dsimp only [Wtot]; omega
      calc (R_run + T_buf) * (3 * N_z_sz) ≤ 2 ^ k * (72 * Wtot) := Nat.mul_le_mul hRT this
        _ = 72 * 2 ^ k * Wtot := by ring
    have h5 : T_buf * (3 * N_zt_sz + 3 * N_zo_sz + 3 * N_eqB_sz + 3 * N_eqW_sz) ≤ 168 * 2 ^ k * Wtot := by
      have : 3 * N_zt_sz + 3 * N_zo_sz + 3 * N_eqB_sz + 3 * N_eqW_sz ≤ 168 * Wtot := by dsimp only [Wtot]; omega
      calc T_buf * (3 * N_zt_sz + 3 * N_zo_sz + 3 * N_eqB_sz + 3 * N_eqW_sz) ≤ 2 ^ k * (168 * Wtot) :=
            Nat.mul_le_mul (by omega) this
        _ = 168 * 2 ^ k * Wtot := by ring
    have h6 : 6 + 6 + 9 + 6 * B_pos + 9 * R_run + 12 * T_buf + 9 * T_buf + 12 * T_buf +
        (2 + (R_run + 1) * B_pos + 2 * R_run + 4 * T_buf + T_buf * B_pos) +
        (R_run * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos)) ≤ 100 * 2 ^ k * Wtot := by
      have ha : (R_run + T_buf) * Wtot ≤ 2 ^ k * Wtot := Nat.mul_le_mul_right Wtot hRT
      have hb : Wtot ≤ 2 ^ k * Wtot := Nat.le_mul_of_pos_left Wtot (by omega)
      have hRT_le : R_run + T_buf ≤ 2 ^ k * Wtot :=
        le_trans (Nat.le_mul_of_pos_right _ (by dsimp only [Wtot]; omega)) ha
      have hRB : R_run * B_pos ≤ 2 ^ k * Wtot :=
        Nat.mul_le_mul (by omega) (by dsimp only [Wtot]; omega)
      have hTB : T_buf * B_pos ≤ 2 ^ k * Wtot :=
        Nat.mul_le_mul (by omega) (by dsimp only [Wtot]; omega)
      have hRW : R_run * (B_pos + W_tag) ≤ 2 ^ k * Wtot :=
        Nat.mul_le_mul (by omega) (by dsimp only [Wtot]; omega)
      have hTW : T_buf * (1 + W_tag + B_pos) ≤ 2 ^ k * Wtot :=
        Nat.mul_le_mul (by omega) (by dsimp only [Wtot]; omega)
      have hB_le : B_pos ≤ 2 ^ k * Wtot := le_trans (by dsimp only [Wtot]; omega) hb
      have h1_le : 1 ≤ 2 ^ k * Wtot := le_trans (by dsimp only [Wtot]; omega) hb
      have hR1B : (R_run + 1) * B_pos = R_run * B_pos + B_pos := by ring
      rw [hR1B, Nat.mul_assoc]; omega
    have h1' : 3 * N_le_sz ≤ 3 * C_arith * 2 ^ k * Wtot := by
      calc 3 * N_le_sz ≤ 3 * C_arith * Wtot := h1
        _ = 1 * (3 * C_arith * Wtot) := (one_mul _).symm
        _ ≤ 2 ^ k * (3 * C_arith * Wtot) := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * C_arith * 2 ^ k * Wtot := by ring
    have hSumRHS : 3 * C_arith * 2 ^ k * Wtot + 3 * C_arith * 2 ^ k * Wtot +
        3 * C_arith * 2 ^ k * Wtot + 72 * 2 ^ k * Wtot + 168 * 2 ^ k * Wtot +
        100 * 2 ^ k * Wtot ≤ (12 * C_arith + 400) * 2 ^ k * Wtot := by
      have : 3 * C_arith * 2 ^ k * Wtot + 3 * C_arith * 2 ^ k * Wtot +
          3 * C_arith * 2 ^ k * Wtot + 72 * 2 ^ k * Wtot + 168 * 2 ^ k * Wtot +
          100 * 2 ^ k * Wtot = (9 * C_arith + 340) * 2 ^ k * Wtot := by ring
      rw [this]
      exact Nat.mul_le_mul_right Wtot (Nat.mul_le_mul_right (2 ^ k) (by omega))
    have hD1 : R_run * (3 * N_add_sz) + T_buf * (3 * N_add_sz) = (R_run + T_buf) * (3 * N_add_sz) := by ring
    have hD2 : R_run * (3 * N_z_sz) + T_buf * (3 * N_z_sz) = (R_run + T_buf) * (3 * N_z_sz) := by ring
    have hD3 : T_buf * (3 * N_zt_sz) + T_buf * (3 * N_zo_sz) + T_buf * (3 * N_eqB_sz) + T_buf * (3 * N_eqW_sz) =
        T_buf * (3 * N_zt_sz + 3 * N_zo_sz + 3 * N_eqB_sz + 3 * N_eqW_sz) := by ring
    omega
  have hNonMt : (12 * C_arith + 400) * 2 ^ k * Wtot ≤
      (12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * Wtot := by
    calc (12 * C_arith + 400) * 2 ^ k * Wtot
        = (12 * C_arith + 400) * 2 ^ k * 1 * Wtot := by ring
      _ ≤ (12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * Wtot :=
          Nat.mul_le_mul_right Wtot (Nat.mul_le_mul_left _ hkSq)
  change N_sz ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * Wtot
  have hComb : 3 * C_bs * 2 ^ k * (k + 1) ^ 2 * Wtot + (12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * Wtot =
      (3 * C_bs + 12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * Wtot := by ring
  omega

private lemma re_fwd_posSpec (R_run T_buf W_tag : ℕ)
    (len : Fin R_run → ℕ) (tag : Fin R_run → (Fin W_tag → Bool))
    (act : Fin T_buf → Bool) (tagOut : Fin T_buf → (Fin W_tag → Bool)) (offOut : Fin T_buf → ℕ)
    (hActSpec : ∀ pos : Fin T_buf, act pos = decide (pos.1 < ∑ r : Fin R_run, len r))
    (hFirstZero : ∀ hT : 0 < T_buf, act ⟨0, hT⟩ = true → offOut ⟨0, hT⟩ = 0)
    (hZeroOff : ∀ pos : Fin T_buf, act pos = false → (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0)
    (hStepSpec : ∀ (pos : Fin T_buf) (hp : pos.1 + 1 < T_buf),
      act ⟨pos.1 + 1, hp⟩ = true → offOut ⟨pos.1 + 1, hp⟩ ≠ 0 →
      offOut ⟨pos.1 + 1, hp⟩ = offOut pos + 1 ∧ tagOut ⟨pos.1 + 1, hp⟩ = tagOut pos)
    (hAB : ∀ r : Fin R_run, len r ≠ 0 →
      ∃ pos : Fin T_buf, act pos = true ∧ offOut pos = 0 ∧
        pos.1 = (∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r') ∧
        tagOut pos = tag r)
    (hBA : ∀ pos : Fin T_buf, act pos = true → offOut pos = 0 →
      ∃ r : Fin R_run, len r ≠ 0 ∧
        (∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r') = pos.1 ∧
        tag r = tagOut pos) :
    let prefSum (r : Fin R_run) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
    let totLen : ℕ := ∑ r : Fin R_run, len r
    ∀ pos : Fin T_buf,
      if pos.1 < totLen then
        act pos = true ∧
        ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
          tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
      else
        act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0 := by
  intro prefSum totLen ⟨pv, hpv⟩
  induction pv with
  | zero =>
    by_cases hlt : 0 < totLen
    · rw [if_pos hlt]
      have ha0 : act ⟨0, hpv⟩ = true := by rw [hActSpec]; exact decide_eq_true hlt
      have ho0 : offOut ⟨0, hpv⟩ = 0 := hFirstZero (by omega) ha0
      obtain ⟨r, hrNe, hrKey, hrVal⟩ := hBA ⟨0, hpv⟩ ha0 ho0
      have hrKey0 : prefSum r = 0 := hrKey
      refine ⟨ha0, r, by show prefSum r ≤ 0; omega, by show 0 < prefSum r + len r; omega,
        hrVal.symm, by show offOut ⟨0, hpv⟩ = 0 - prefSum r; omega⟩
    · rw [if_neg hlt]
      have ha0 : act ⟨0, hpv⟩ = false := by rw [hActSpec]; exact decide_eq_false hlt
      exact ⟨ha0, (hZeroOff ⟨0, hpv⟩ ha0).1, (hZeroOff ⟨0, hpv⟩ ha0).2⟩
  | succ m ih =>
    by_cases hlt : m + 1 < totLen
    · rw [if_pos hlt]
      have haS : act ⟨m + 1, hpv⟩ = true := by rw [hActSpec]; exact decide_eq_true hlt
      obtain ⟨r, ⟨hr1, hr2⟩, hrUniq⟩ := exists_unique_run_of_lt_tot len (m + 1) hlt
      have hrNe : len r ≠ 0 := by omega
      by_cases hstart : prefSum r = m + 1
      · obtain ⟨pos', _, ho', hposK, hTagEq⟩ := hAB r hrNe
        have hpeq : pos' = ⟨m + 1, hpv⟩ := Fin.ext (hposK.trans hstart)
        subst hpeq
        refine ⟨haS, r, hr1, hr2, hTagEq, by dsimp only [prefSum] at hstart ⊢; omega⟩
      · have hne0 : offOut ⟨m + 1, hpv⟩ ≠ 0 := by
          intro ho0
          obtain ⟨r', hr'Ne, hr'K, _⟩ := hBA ⟨m + 1, hpv⟩ haS ho0
          dsimp only at hr'K
          have hr'Eq : r' = r := hrUniq r' ⟨by omega, by omega⟩
          subst hr'Eq; exact hstart hr'K
        obtain ⟨hOffS, hTagS⟩ := hStepSpec ⟨m, by omega⟩ hpv haS hne0
        have hPrev := ih (by omega)
        rw [if_pos (by omega : m < totLen)] at hPrev
        obtain ⟨_, r', hr'1, hr'2, hTagP, hOffP⟩ := hPrev
        have hr'Eq : r' = r := by
          dsimp only [prefSum] at hstart hr'1 hr'2
          rcases lt_trichotomy r'.1 r.1 with h1' | h2' | h3'
          · have hm := prefSum_mono len h1'; omega
          · exact Fin.ext h2'
          · have hm := prefSum_mono len h3'; omega
        subst hr'Eq
        dsimp only [prefSum] at hstart hOffP hr1 hr2 ⊢
        have hOffP' : offOut ⟨m, by omega⟩ = m - ∑ r'' ∈ Finset.univ.filter (fun r'' : Fin R_run => r''.1 < r'.1), len r'' := hOffP
        refine ⟨haS, r', hr1, hr2, hTagS.trans hTagP, ?_⟩
        rw [hOffS, hOffP']
        show m - (∑ r'' ∈ Finset.univ.filter (fun r'' : Fin R_run => r''.1 < r'.1), len r'') + 1 =
          m + 1 - ∑ r'' ∈ Finset.univ.filter (fun r'' : Fin R_run => r''.1 < r'.1), len r''
        omega
    · rw [if_neg hlt]
      have haS : act ⟨m + 1, hpv⟩ = false := by rw [hActSpec]; exact decide_eq_false hlt
      exact ⟨haS, (hZeroOff ⟨m + 1, hpv⟩ haS).1, (hZeroOff ⟨m + 1, hpv⟩ haS).2⟩

private lemma batcherRunExpand_bound {K : Type} [Field K] (C_arith C_bs : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hMatchB : ∀ N_A N_B lkey v : ℕ,
      let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
      let recW : ℕ := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool :=
          input ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨i.1 * recW + 1 + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool :=
          input ⟨i.1 * recW + 1 + lkey + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool :=
          input ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨(N_A + j.1) * recW + 1 + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool :=
          input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true →
             ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true →
             ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      netVol K matchPairsFun ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2))
    (R_run T_buf B_pos W_tag : ℕ) (hBp : T_buf < 2 ^ B_pos) :
    let k : ℕ := max 1 (Nat.clog 2 (R_run + T_buf))
    let runW : ℕ := B_pos + W_tag
    let bufW : ℕ := 1 + W_tag + B_pos
    let totW : ℕ := R_run * runW + T_buf * bufW
    let batcherRunExpandFun : (Fin totW → Bool) → K := fun input =>
      let len (r : Fin R_run) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨r.1 * runW + b.1, by
            have h1 : (r.1 + 1) * runW ≤ R_run * runW := Nat.mul_le_mul_right runW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
      let tag (r : Fin R_run) (b : Fin W_tag) : Bool :=
        input ⟨r.1 * runW + B_pos + b.1, by
          have h1 : (r.1 + 1) * runW ≤ R_run * runW := Nat.mul_le_mul_right runW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
      let act (pos : Fin T_buf) : Bool :=
        input ⟨R_run * runW + pos.1 * bufW, by
          have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
        input ⟨R_run * runW + pos.1 * bufW + 1 + b.1, by
          have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let offOut (pos : Fin T_buf) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + b.1, by
            have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let prefSum (r : Fin R_run) : ℕ :=
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
      let totLen : ℕ := ∑ r : Fin R_run, len r
      if totLen ≤ T_buf ∧
         (∀ pos : Fin T_buf,
           if pos.1 < totLen then
             act pos = true ∧
             ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
               tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
           else
             act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0)
      then 1 else 0
    netVol K batcherRunExpandFun ≤
      (3 * C_bs + 12 * C_arith + 400) * 2 ^ k * (k + 1) ^ 2 * (B_pos + W_tag + k + 2) := by
  intro k runW bufW totW batcherRunExpandFun
  let addFunB : (Fin (3 * B_pos) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B_pos => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B_pos => y ⟨B_pos + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B_pos => y ⟨2 * B_pos + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let leFunB : (Fin (2 * B_pos + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_pos, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_pos => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_pos => y ⟨B_pos + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunB
  obtain ⟨N_z, hZT, hZE, hZSz⟩ := isZeroNet_exists (K := K) B_pos
  obtain ⟨N_zt, hZTT, hZTE, hZTSz⟩ := condZeroPinNet_exists (K := K) W_tag
  obtain ⟨N_zo, hZOT, hZOE, hZOSz⟩ := condZeroPinNet_exists (K := K) B_pos
  obtain ⟨N_eqB, hEqBT, hEqBE, hEqBSz⟩ := condEqVecNet_exists (K := K) B_pos
  obtain ⟨N_eqW, hEqWT, hEqWE, hEqWSz⟩ := condEqVecNet_exists (K := K) W_tag
  let recW : ℕ := 1 + B_pos + W_tag
  let matchFun : (Fin ((R_run + T_buf) * recW) → Bool) → K := fun input =>
    let actA (i : Fin R_run) : Bool :=
      input ⟨i.1 * recW, by
        have h1 : (i.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyA (i : Fin R_run) : ℕ :=
      bitsToNat fun b : Fin B_pos =>
        input ⟨i.1 * recW + 1 + b.1, by
          have h1 : (i.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valA (i : Fin R_run) (b : Fin W_tag) : Bool :=
      input ⟨i.1 * recW + 1 + B_pos + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let actB (j : Fin T_buf) : Bool :=
      input ⟨(R_run + j.1) * recW, by
        have h1 : (R_run + j.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyB (j : Fin T_buf) : ℕ :=
      bitsToNat fun b : Fin B_pos =>
        input ⟨(R_run + j.1) * recW + 1 + b.1, by
          have h1 : (R_run + j.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valB (j : Fin T_buf) (b : Fin W_tag) : Bool :=
      input ⟨(R_run + j.1) * recW + 1 + B_pos + b.1, by
        have h1 : (R_run + j.1 + 1) * recW ≤ (R_run + T_buf) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    if (∀ i₁ i₂ : Fin R_run, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
       (∀ j₁ j₂ : Fin T_buf, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
       (∀ i : Fin R_run, actA i = true →
         ∃ j : Fin T_buf, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
       (∀ j : Fin T_buf, actB j = true →
         ∃ i : Fin R_run, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
    then 1 else 0
  obtain ⟨N_mt, hMtT, hMtE, hMtSz⟩ := netVol_exists_optimal matchFun
  have hMtVol := hMatchB R_run T_buf B_pos W_tag
  let arity : ReMod R_run T_buf B_pos → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mPref0 _ => 1
    | .mPrefStep _ => 3 * B_pos
    | .mTotLe => 2 * B_pos + 1
    | .mLenZero _ => B_pos + 1
    | .mActA _ => 2
    | .mOffZero _ => B_pos + 1
    | .mActB _ => 3
    | .mLeTot _ => 2 * B_pos + 1
    | .mActEq _ => 2
    | .mZeroTag _ => 1 + W_tag
    | .mZeroOff _ => 1 + B_pos
    | .mFirstZero => 2
    | .mContDef _ => 3
    | .mOffPlus _ => 3 * B_pos
    | .mStepOff _ => 1 + B_pos + B_pos
    | .mStepTag _ => 1 + W_tag + W_tag
    | .mMatch => (R_run + T_buf) * recW
  let net : ∀ m : ReMod R_run T_buf B_pos, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mPref0 _ => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mPrefStep _ => N_add
    | .mTotLe => N_le
    | .mLenZero _ => N_z
    | .mActA _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mOffZero _ => N_z
    | .mActB _ => singleVertNet 3 (fun a => if a 2 = (a 0 && a 1) then 1 else 0)
    | .mLeTot _ => N_le
    | .mActEq _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mZeroTag _ => N_zt
    | .mZeroOff _ => N_zo
    | .mFirstZero => singleVertNet 2 (fun a => if a 0 = true → a 1 = true then 1 else 0)
    | .mContDef _ => singleVertNet 3 (fun a => if a 2 = (a 0 && !a 1) then 1 else 0)
    | .mOffPlus _ => N_add
    | .mStepOff _ => N_eqB
    | .mStepTag _ => N_eqW
    | .mMatch => N_mt
  let wire : ∀ m : ReMod R_run T_buf B_pos, Fin (arity m) → ReVar R_run T_buf B_pos ⊕ Fin totW
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mPref0 b => fun _ => Sum.inl (.vPref ⟨0, by omega⟩ b)
    | .mPrefStep r => fun q =>
        if h1 : q.1 < B_pos then Sum.inl (.vPref ⟨r.1, by omega⟩ ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B_pos then
          Sum.inr ⟨r.1 * runW + (q.1 - B_pos), by
            have h3 := Nat.mul_le_mul_right runW (show r.1 + 1 ≤ R_run by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW] at h3 ⊢; omega⟩
        else Sum.inl (.vPref ⟨r.1 + 1, by omega⟩ ⟨q.1 - 2 * B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
    | .mTotLe => fun q =>
        if h1 : q.1 < B_pos then Sum.inl (.vPref ⟨R_run, by omega⟩ ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B_pos then
          if Nat.testBit T_buf (q.1 - B_pos) then Sum.inl .vTrue else Sum.inl .vFalse
        else Sum.inl .vTrue
    | .mLenZero r => fun q =>
        if h1 : q.1 < B_pos then
          Sum.inr ⟨r.1 * runW + q.1, by
            have h3 := Nat.mul_le_mul_right runW (show r.1 + 1 ≤ R_run by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW] at h3 ⊢; omega⟩
        else Sum.inl (.vLenZero r)
    | .mActA r => fun q =>
        if q.1 = 0 then Sum.inl (.vLenZero r) else Sum.inl (.vActA r)
    | .mOffZero pos => fun q =>
        if h1 : q.1 < B_pos then
          Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + q.1, by
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
        else Sum.inl (.vOffZero pos)
    | .mActB pos => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨R_run * runW + pos.1 * bufW, by
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
        else if q.1 = 1 then Sum.inl (.vOffZero pos)
        else Sum.inl (.vActB pos)
    | .mLeTot pos => fun q =>
        if h1 : q.1 < B_pos then Sum.inl (.vPref ⟨R_run, by omega⟩ ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B_pos then
          if Nat.testBit pos.1 (q.1 - B_pos) then Sum.inl .vTrue else Sum.inl .vFalse
        else Sum.inl (.vLeTot pos)
    | .mActEq pos => fun q =>
        if q.1 = 0 then Sum.inl (.vLeTot pos)
        else Sum.inr ⟨R_run * runW + pos.1 * bufW, by
          have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
          rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
    | .mZeroTag pos => fun q =>
        if hq0 : q.1 = 0 then
          Sum.inr ⟨R_run * runW + pos.1 * bufW, by
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
        else
          Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + (q.1 - 1), by
            have hq : q.1 < 1 + W_tag := q.2
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
    | .mZeroOff pos => fun q =>
        if hq0 : q.1 = 0 then
          Sum.inr ⟨R_run * runW + pos.1 * bufW, by
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
        else
          Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + (q.1 - 1), by
            have hq : q.1 < 1 + B_pos := q.2
            have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
    | .mFirstZero => fun q =>
        if hT : 0 < T_buf then
          if q.1 = 0 then
            Sum.inr ⟨R_run * runW + 0 * bufW, by
              have h3 := Nat.mul_le_mul_right bufW (show 0 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
          else Sum.inl (.vOffZero ⟨0, hT⟩)
        else Sum.inl .vFalse
    | .mContDef pos => fun q =>
        if hp : pos.1 + 1 < T_buf then
          if q.1 = 0 then
            Sum.inr ⟨R_run * runW + (pos.1 + 1) * bufW, by
              have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
          else if q.1 = 1 then Sum.inl (.vOffZero ⟨pos.1 + 1, hp⟩)
          else Sum.inl (.vCont pos)
        else if q.1 = 0 then Sum.inl .vFalse
        else if q.1 = 1 then Sum.inl .vFalse
        else Sum.inl (.vCont pos)
    | .mOffPlus pos => fun q =>
        if hp : pos.1 + 1 < T_buf then
          if h1 : q.1 < B_pos then
            Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + q.1, by
              have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
          else if h2 : q.1 < 2 * B_pos then
            if q.1 - B_pos = 0 then Sum.inl .vTrue else Sum.inl .vFalse
          else Sum.inl (.vOffPlus pos ⟨q.1 - 2 * B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
        else
          if q.1 < 2 * B_pos then Sum.inl .vFalse
          else Sum.inl (.vOffPlus pos ⟨q.1 - 2 * B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
    | .mStepOff pos => fun q =>
        if hp : pos.1 + 1 < T_buf then
          if hq0 : q.1 = 0 then Sum.inl (.vCont pos)
          else if h1 : q.1 < 1 + B_pos then
            Sum.inr ⟨R_run * runW + (pos.1 + 1) * bufW + 1 + W_tag + (q.1 - 1), by
              have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
          else Sum.inl (.vOffPlus pos ⟨q.1 - (1 + B_pos), by have := q.2; dsimp only [arity] at this; omega⟩)
        else Sum.inl .vFalse
    | .mStepTag pos => fun q =>
        if hp : pos.1 + 1 < T_buf then
          if hq0 : q.1 = 0 then Sum.inl (.vCont pos)
          else if h1 : q.1 < 1 + W_tag then
            Sum.inr ⟨R_run * runW + (pos.1 + 1) * bufW + 1 + (q.1 - 1), by
              have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
          else
            Sum.inr ⟨R_run * runW + pos.1 * bufW + 1 + (q.1 - (1 + W_tag)), by
              have hq : q.1 < 1 + W_tag + W_tag := q.2
              have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
              rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩
        else Sum.inl .vFalse
    | .mMatch => reMatchWire R_run T_buf B_pos W_tag
  have hTriv : ∀ m : ReMod R_run T_buf B_pos, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [arity, net] <;>
      first | exact singleVertNet_triv (by omega) _ | exact hAddT | exact hLeT | exact hZT
            | exact hZTT | exact hZOT | exact hEqBT | exact hEqWT | exact hMtT
  obtain ⟨N, hNT, hNE, hNSz⟩ :=
    compileTrivModNet (ReVar R_run T_buf B_pos) (ReMod R_run T_buf B_pos) arity net hTriv wire
  have hEq : N.eval = batcherRunExpandFun := by
    funext x; rw [hNE x]
    let len (r : Fin R_run) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨r.1 * runW + b.1, by
      have h1 := Nat.mul_le_mul_right runW (show r.1 + 1 ≤ R_run by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
    let tag (r : Fin R_run) (b : Fin W_tag) : Bool := x ⟨r.1 * runW + B_pos + b.1, by
      have h1 := Nat.mul_le_mul_right runW (show r.1 + 1 ≤ R_run by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
    let act (pos : Fin T_buf) : Bool := x ⟨R_run * runW + pos.1 * bufW, by
      have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
    let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool := x ⟨R_run * runW + pos.1 * bufW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
    let offOut (pos : Fin T_buf) : ℕ := bitsToNat fun b : Fin B_pos =>
      x ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + b.1, by
        have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_buf by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
    let pref (k : ℕ) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < k), len r'
    let totLen : ℕ := ∑ r : Fin R_run, len r
    have hPref0 : pref 0 = 0 := by simp [pref]
    have hPrefR : pref R_run = totLen := by
      dsimp only [pref, totLen]; rw [Finset.filter_true_of_mem fun r _ => r.2]
    have hPrefStep : ∀ r : Fin R_run, pref (r.1 + 1) = pref r.1 + len r := by
      intro r; dsimp only [pref]
      have hfs : Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1 + 1) =
          insert r (Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1)) := by
        ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases he : r'.1 = r.1
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (by omega)
        · rintro (rfl | h) <;> omega
      rw [hfs, Finset.sum_insert (by simp), add_comm]
    let good : ReVar R_run T_buf B_pos → Bool
      | .vFalse => false
      | .vTrue => true
      | .vPref r b => Nat.testBit (pref r.1) b.1
      | .vLenZero r => decide (len r = 0)
      | .vActA r => !decide (len r = 0)
      | .vOffZero pos => decide (offOut pos = 0)
      | .vActB pos => act pos && decide (offOut pos = 0)
      | .vLeTot pos => decide (totLen ≤ pos.1)
      | .vCont pos =>
          if hp : pos.1 + 1 < T_buf then act ⟨pos.1 + 1, hp⟩ && !decide (offOut ⟨pos.1 + 1, hp⟩ = 0)
          else false
      | .vOffPlus pos b =>
          if pos.1 + 1 < T_buf then Nat.testBit (offOut pos + 1) b.1 else false
    let targetCond : Prop :=
      totLen ≤ T_buf ∧
      ∀ pos : Fin T_buf,
        if pos.1 < totLen then
          act pos = true ∧
          ∃ r : Fin R_run, pref r.1 ≤ pos.1 ∧ pos.1 < pref r.1 + len r ∧
            tagOut pos = tag r ∧ offOut pos = pos.1 - pref r.1
        else
          act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hOneBits : ∀ (hB1 : 1 ≤ B_pos),
        bitsToNat (fun b : Fin B_pos => if b.1 = 0 then true else false) = 1 := by
      intro hB1
      have hfun : (fun b : Fin B_pos => if b.1 = 0 then true else false) =
          (fun b : Fin B_pos => Nat.testBit 1 b.1) := by
        funext ⟨bv, hbv⟩; cases bv with
        | zero => simp
        | succ m => simp [Nat.testBit_succ]
      rw [hfun, bitsToNat_natToBits (by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ B_pos := Nat.pow_le_pow_right (by omega) hB1)]
    have hprod : ∀ assign : ReVar R_run T_buf B_pos → Bool,
        (∏ m : ReMod R_run T_buf B_pos, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then batcherRunExpandFun x else 0 := by
      intro assign
      have h01 : ∀ m : ReMod R_run T_buf B_pos,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
        · change N_z.eval _ = 0 ∨ _; rw [hZE]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_z.eval _ = 0 ∨ _; rw [hZE]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_zt.eval _ = 0 ∨ _; rw [hZTE]; split_ifs <;> simp
        · change N_zo.eval _ = 0 ∨ _; rw [hZOE]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · change N_eqB.eval _ = 0 ∨ _; rw [hEqBE]; split_ifs <;> simp
        · change N_eqW.eval _ = 0 ∨ _; rw [hEqWE]; split_ifs <;> simp
        · change N_mt.eval _ = 0 ∨ _; rw [hMtE]; dsimp only [matchFun]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : ReMod R_run T_buf B_pos,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ targetCond) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hPrefVal : ∀ (rv : ℕ) (hrv : rv ≤ R_run),
              bitsToNat (fun b : Fin B_pos => assign (.vPref ⟨rv, by omega⟩ b)) = pref rv := by
            intro rv
            induction rv with
            | zero =>
              intro _
              have h0 : ∀ b : Fin B_pos, assign (.vPref ⟨0, by omega⟩ b) = false := fun b => by
                have h1 := hall (.mPref0 b); dsimp only [net, wire] at h1
                rw [singleVertNet_eval, hite1] at h1; exact h1
              rw [(bitsToNat_eq_zero_iff _).mpr h0, hPref0]
            | succ r ih =>
              intro hr
              have h1 := hall (.mPrefStep ⟨r, by omega⟩); change N_add.eval _ = 1 at h1
              rw [hAddE] at h1; dsimp only [addFunB] at h1; rw [hite1] at h1
              have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mPrefStep ⟨r, by omega⟩) ⟨b.1, by dsimp only [arity]; omega⟩)) =
                  pref r := by
                rw [← ih (by omega)]; congr 1; funext b; dsimp only [wire]; simp [b.2]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mPrefStep ⟨r, by omega⟩) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  len ⟨r, by omega⟩ := by
                dsimp only [len]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp [h1', h2']
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mPrefStep ⟨r, by omega⟩) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun b : Fin B_pos => assign (.vPref ⟨r + 1, by omega⟩ b)) := by
                congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
                have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                simp [h1', h2']
              rw [ha, hb, hc] at h1
              rw [← h1, hPrefStep ⟨r, by omega⟩]
          have hPrefEq : ∀ (r : Fin (R_run + 1)) (b : Fin B_pos),
              assign (.vPref r b) = good (.vPref r b) := by
            intro r b
            have hv := hPrefVal r.1 (by omega)
            have hlt : pref r.1 < 2 ^ B_pos := hv ▸ bitsToNat_lt _
            exact congrFun (bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)) b
          have hTotLe : totLen ≤ T_buf := by
            have h1 := hall .mTotLe; change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunB] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire .mTotLe ⟨b.1, by dsimp only [arity]; omega⟩)) = totLen := by
              rw [← hPrefR, ← hPrefVal R_run le_rfl]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire .mTotLe ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = T_buf := by
              have hfun : (fun b : Fin B_pos => Sum.elim assign x (wire .mTotLe ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_pos => Nat.testBit T_buf b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit T_buf b.1 <;> simp [hF, hT]
              rw [hfun, bitsToNat_natToBits hBp]
            have hc : Sum.elim assign x (wire .mTotLe ⟨2 * B_pos, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1', hT]
            rw [ha, hb, hc] at h1; exact of_decide_eq_true h1.symm
          have hLenZ : ∀ r : Fin R_run, assign (.vLenZero r) = decide (len r = 0) := by
            intro r; have h1 := hall (.mLenZero r); change N_z.eval _ = 1 at h1
            rw [hZE, hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mLenZero r) ⟨b.1, by dsimp only [arity]; omega⟩)) = len r := by
              dsimp only [len]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : Sum.elim assign x (wire (.mLenZero r) ⟨B_pos, by dsimp only [arity]; omega⟩) =
                assign (.vLenZero r) := by dsimp only [wire]; simp
            rw [ha, hb] at h1; exact h1
          have hActA : ∀ r : Fin R_run, assign (.vActA r) = !decide (len r = 0) := by
            intro r; have h1 := hall (.mActA r); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, hLenZ] at h1
            exact h1
          have hOffZ : ∀ pos : Fin T_buf, assign (.vOffZero pos) = decide (offOut pos = 0) := by
            intro pos; have h1 := hall (.mOffZero pos); change N_z.eval _ = 1 at h1
            rw [hZE, hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mOffZero pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = offOut pos := by
              dsimp only [offOut]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : Sum.elim assign x (wire (.mOffZero pos) ⟨B_pos, by dsimp only [arity]; omega⟩) =
                assign (.vOffZero pos) := by dsimp only [wire]; simp
            rw [ha, hb] at h1; exact h1
          have hActB : ∀ pos : Fin T_buf, assign (.vActB pos) = (act pos && decide (offOut pos = 0)) := by
            intro pos; have h1 := hall (.mActB pos); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, hOffZ] at h1
            exact h1
          have hLeT : ∀ pos : Fin T_buf, assign (.vLeTot pos) = decide (totLen ≤ pos.1) := by
            intro pos; have h1 := hall (.mLeTot pos); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunB] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mLeTot pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = totLen := by
              rw [← hPrefR, ← hPrefVal R_run le_rfl]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mLeTot pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = pos.1 := by
              have hfun : (fun b : Fin B_pos => Sum.elim assign x (wire (.mLeTot pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_pos => Nat.testBit pos.1 b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit pos.1 b.1 <;> simp [hF, hT]
              rw [hfun, bitsToNat_natToBits (lt_trans pos.2 hBp)]
            have hc : Sum.elim assign x (wire (.mLeTot pos) ⟨2 * B_pos, by dsimp only [arity]; omega⟩) =
                assign (.vLeTot pos) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1']
            rw [ha, hb, hc] at h1; exact h1
          have hActSpec : ∀ pos : Fin T_buf, act pos = decide (pos.1 < totLen) := by
            intro pos; have h1 := hall (.mActEq pos); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
              Sum.elim_inr, hLeT] at h1
            change act pos = !decide (totLen ≤ pos.1) at h1
            rw [h1, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            omega
          have hContEq : ∀ pos : Fin T_buf, assign (.vCont pos) = good (.vCont pos) := by
            intro pos; have h1 := hall (.mContDef pos); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            by_cases hp : pos.1 + 1 < T_buf
            · simp only [hp, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, hOffZ] at h1
              simpa [good, hp] using h1
            · simp only [hp, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, hF] at h1
              simpa [good, hp] using h1
          have hOffPlusVal : ∀ pos : Fin T_buf,
              bitsToNat (fun b : Fin B_pos => assign (.vOffPlus pos b)) =
              if pos.1 + 1 < T_buf then offOut pos + 1 else 0 := by
            intro pos; have h1 := hall (.mOffPlus pos); change N_add.eval _ = 1 at h1
            rw [hAddE] at h1; dsimp only [addFunB] at h1; rw [hite1] at h1
            by_cases hp : pos.1 + 1 < T_buf
            · rw [if_pos hp]
              have hB1 : 1 ≤ B_pos := by
                by_contra h0
                have hB0 : B_pos = 0 := by omega
                have hpow : 2 ^ B_pos = 1 := by rw [hB0]; rfl
                omega
              have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = offOut pos := by
                dsimp only [offOut]; congr 1; funext b; dsimp only [wire]; simp [hp, b.2]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 1 := by
                rw [← hOneBits hB1]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [hp, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left]
                split_ifs <;> simp [hF, hT]
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun b : Fin B_pos => assign (.vOffPlus pos b)) := by
                congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
                have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                simp [hp, h1', h2']
              rw [ha, hb, hc] at h1; exact h1.symm
            · rw [if_neg hp]
              have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h2' : b.1 < 2 * B_pos := by omega
                  simp [hp, h2', hF]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h2' : B_pos + b.1 < 2 * B_pos := by omega
                  simp [hp, h2', hF]
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mOffPlus pos) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun b : Fin B_pos => assign (.vOffPlus pos b)) := by
                congr 1; funext b; dsimp only [wire]
                have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                simp [hp, h2']
              rw [ha, hb, hc] at h1; exact h1.symm
          have hOffPlusEq : ∀ (pos : Fin T_buf) (b : Fin B_pos),
              assign (.vOffPlus pos b) = good (.vOffPlus pos b) := by
            intro pos b
            have hv := hOffPlusVal pos
            by_cases hp : pos.1 + 1 < T_buf
            · rw [if_pos hp] at hv
              have hlt : offOut pos + 1 < 2 ^ B_pos := hv ▸ bitsToNat_lt _
              have hfun := bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)
              simpa [good, hp] using congrFun hfun b
            · rw [if_neg hp] at hv
              have hz := (bitsToNat_eq_zero_iff _).mp hv b
              simpa [good, hp] using hz
          have hAss : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vPref r b => exact hPrefEq r b
            | vLenZero r => exact hLenZ r
            | vActA r => exact hActA r
            | vOffZero p => exact hOffZ p
            | vActB p => exact hActB p
            | vLeTot p => exact hLeT p
            | vCont p => exact hContEq p
            | vOffPlus p b => exact hOffPlusEq p b
          -- Matching clauses
          obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ :=
            reMatchWire_eval R_run T_buf B_pos W_tag hBp x assign hF hT
          have hMt := hall .mMatch
          change N_mt.eval (fun p => Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag p)) = 1 at hMt
          rw [hMtE] at hMt; dsimp only [matchFun, recW] at hMt; rw [hite1] at hMt
          obtain ⟨_, _, hAB_raw, hBA_raw⟩ := hMt
          have hStepSpec : ∀ (pos : Fin T_buf) (hp : pos.1 + 1 < T_buf),
              act ⟨pos.1 + 1, hp⟩ = true → offOut ⟨pos.1 + 1, hp⟩ ≠ 0 →
              offOut ⟨pos.1 + 1, hp⟩ = offOut pos + 1 ∧ tagOut ⟨pos.1 + 1, hp⟩ = tagOut pos := by
            intro pos hp ha' hne0
            have hcont : assign (.vCont pos) = true := by
              rw [hContEq pos]; dsimp only [good]; rw [dif_pos hp, ha']
              simp [decide_eq_false hne0]
            have hO := hall (.mStepOff pos); change N_eqB.eval _ = 1 at hO; rw [hEqBE, hite1] at hO
            have hO0 : Sum.elim assign x (wire (.mStepOff pos) ⟨0, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire]; simp [hp, hcont]
            have hObits := hO hO0
            have hOffEq : offOut ⟨pos.1 + 1, hp⟩ = offOut pos + 1 := by
              have h1 := hOffPlusVal pos; rw [if_pos hp] at h1; rw [← h1]
              dsimp only [offOut]; congr 1; funext b
              have hb := hObits b; dsimp only [wire] at hb
              have h1' : 1 + b.1 ≠ 0 := by omega
              have h2' : 1 + b.1 < 1 + B_pos := by omega
              have h3' : 1 + B_pos + b.1 ≠ 0 := by omega
              have h4' : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
              simp only [hp, ↓reduceDIte, h1', h2', h3', h4', Nat.add_sub_cancel_left,
                Sum.elim_inl, Sum.elim_inr] at hb
              exact hb
            have hTg := hall (.mStepTag pos); change N_eqW.eval _ = 1 at hTg; rw [hEqWE, hite1] at hTg
            have hTg0 : Sum.elim assign x (wire (.mStepTag pos) ⟨0, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire]; simp [hp, hcont]
            have hTgbits := hTg hTg0
            have hTagEq : tagOut ⟨pos.1 + 1, hp⟩ = tagOut pos := by
              funext b; have hb := hTgbits b; dsimp only [wire] at hb
              have h1' : 1 + b.1 ≠ 0 := by omega
              have h2' : 1 + b.1 < 1 + W_tag := by omega
              have h3' : 1 + W_tag + b.1 ≠ 0 := by omega
              have h4' : ¬ (1 + W_tag + b.1 < 1 + W_tag) := by omega
              simp only [hp, ↓reduceDIte, h1', h2', h3', h4', Nat.add_sub_cancel_left, Sum.elim_inr] at hb
              exact hb
            exact ⟨hOffEq, hTagEq⟩
          have hPosSpec : ∀ pos : Fin T_buf,
              if pos.1 < totLen then
                act pos = true ∧
                ∃ r : Fin R_run, pref r.1 ≤ pos.1 ∧ pos.1 < pref r.1 + len r ∧
                  tagOut pos = tag r ∧ offOut pos = pos.1 - pref r.1
              else
                act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0 := by
            have hFZ : ∀ hT : 0 < T_buf, act ⟨0, hT⟩ = true → offOut ⟨0, hT⟩ = 0 := fun hT ha0 => by
              have h1 := hall .mFirstZero; dsimp only [net, wire] at h1
              rw [singleVertNet_eval, hite1] at h1
              simp only [hT, ↓reduceDIte, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
                Sum.elim_inl, Sum.elim_inr, hOffZ] at h1
              exact of_decide_eq_true (h1 ha0)
            have hZO : ∀ pos : Fin T_buf, act pos = false →
                (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0 := fun pos haF => by
              have hzt := hall (.mZeroTag pos); change N_zt.eval _ = 1 at hzt; rw [hZTE, hite1] at hzt
              have hzt0 : Sum.elim assign x (wire (.mZeroTag pos) ⟨0, by dsimp only [arity]; omega⟩) = false := by
                dsimp only [wire]; simp only [↓reduceDIte, Sum.elim_inr]; exact haF
              have hztb := hzt hzt0
              have hzo := hall (.mZeroOff pos); change N_zo.eval _ = 1 at hzo; rw [hZOE, hite1] at hzo
              have hzo0 : Sum.elim assign x (wire (.mZeroOff pos) ⟨0, by dsimp only [arity]; omega⟩) = false := by
                dsimp only [wire]; simp only [↓reduceDIte, Sum.elim_inr]; exact haF
              have hzob := hzo hzo0
              refine ⟨fun b => ?_, (bitsToNat_eq_zero_iff _).mpr fun b => ?_⟩
              · have hb := hztb b; dsimp only [wire] at hb
                have hne : 1 + b.1 ≠ 0 := by omega
                simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr] at hb; exact hb
              · have hb := hzob b; dsimp only [wire] at hb
                have hne : 1 + b.1 ≠ 0 := by omega
                simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr] at hb; exact hb
            have hAB' : ∀ r : Fin R_run, len r ≠ 0 →
                ∃ pos : Fin T_buf, act pos = true ∧ offOut pos = 0 ∧
                  pos.1 = (∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r') ∧
                  tagOut pos = tag r := fun r hrNe => by
              have hAr : Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag
                  ⟨r.1 * (1 + B_pos + W_tag), by
                    have h1 := Nat.mul_le_mul_right (1 + B_pos + W_tag) (show r.1 + 1 ≤ R_run + T_buf by omega)
                    rw [Nat.add_mul, one_mul] at h1; omega⟩) = true := by
                rw [hA_act r, hActA r]; simp [decide_eq_false hrNe]
              obtain ⟨pos', hposB, hposK, hposV⟩ := hAB_raw r hAr
              rw [hB_key pos', hA_key r, hPrefVal r.1 (by omega)] at hposK
              rw [hB_act pos', hActB pos'] at hposB
              obtain ⟨ha', ho'⟩ := Bool.and_eq_true_iff.mp hposB
              exact ⟨pos', ha', of_decide_eq_true ho', hposK, funext fun b => by
                have hb := congrFun hposV b; rw [hB_val pos' b, hA_val r b] at hb; exact hb⟩
            have hBA' : ∀ pos : Fin T_buf, act pos = true → offOut pos = 0 →
                ∃ r : Fin R_run, len r ≠ 0 ∧
                  (∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r') = pos.1 ∧
                  tag r = tagOut pos := fun pos haP ho0 => by
              have hBP : Sum.elim assign x (reMatchWire R_run T_buf B_pos W_tag
                  ⟨(R_run + pos.1) * (1 + B_pos + W_tag), by
                    have h1 := Nat.mul_le_mul_right (1 + B_pos + W_tag) (show R_run + pos.1 + 1 ≤ R_run + T_buf by omega)
                    rw [Nat.add_mul, one_mul] at h1; omega⟩) = true := by
                rw [hB_act pos, hActB pos, haP, ho0]; rfl
              obtain ⟨r, hrA, hrK, hrV⟩ := hBA_raw pos hBP
              rw [hA_act r, hActA r] at hrA
              have hrNe : len r ≠ 0 := by
                have : decide (len r = 0) = false := by revert hrA; cases decide (len r = 0) <;> simp
                exact of_decide_eq_false this
              rw [hA_key r, hB_key pos, hPrefVal r.1 (by omega)] at hrK
              exact ⟨r, hrNe, hrK, funext fun b => by
                have hb := congrFun hrV b; rw [hA_val r b, hB_val pos b] at hb; exact hb⟩
            exact re_fwd_posSpec R_run T_buf W_tag len tag act tagOut offOut
              hActSpec hFZ hZO hStepSpec hAB' hBA'
          exact ⟨hAss, hTotLe, hPosSpec⟩
        · rintro ⟨rfl, hTotLe, hPosSpec⟩ m
          have hPrefLt : ∀ r : Fin (R_run + 1), pref r.1 < 2 ^ B_pos := fun r => by
            have h1 : pref r.1 ≤ totLen := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            omega
          have hPrefBits : ∀ r : Fin (R_run + 1),
              bitsToNat (fun b : Fin B_pos => good (.vPref r b)) = pref r.1 :=
            fun r => bitsToNat_natToBits (hPrefLt r)
          have hActSpec : ∀ pos : Fin T_buf, act pos = decide (pos.1 < totLen) := fun pos => by
            have hp := hPosSpec pos
            by_cases h : pos.1 < totLen
            · rw [if_pos h] at hp; exact hp.1.trans (decide_eq_true h).symm
            · rw [if_neg h] at hp; exact hp.1.trans (decide_eq_false h).symm
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mPref0 b =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            change Nat.testBit (pref 0) b.1 = false; rw [hPref0]; simp
          | mPrefStep r =>
            change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mPrefStep r) ⟨b.1, by dsimp only [arity]; omega⟩)) = pref r.1 := by
              rw [← hPrefBits ⟨r.1, by omega⟩]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mPrefStep r) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = len r := by
              dsimp only [len]; congr 1; funext b; dsimp only [wire]
              have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
              have h2' : B_pos + b.1 < 2 * B_pos := by omega
              simp [h1', h2']
            have hc : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mPrefStep r) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) = pref (r.1 + 1) := by
              rw [← hPrefBits ⟨r.1 + 1, by omega⟩]; congr 1; funext b; dsimp only [wire]
              have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
              have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
              simp [h1', h2']
            rw [ha, hb, hc, hPrefStep r]
          | mTotLe =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire .mTotLe ⟨b.1, by dsimp only [arity]; omega⟩)) = totLen := by
              rw [← hPrefR, ← hPrefBits ⟨R_run, by omega⟩]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire .mTotLe ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = T_buf := by
              have hfun : (fun b : Fin B_pos => Sum.elim good x (wire .mTotLe ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_pos => Nat.testBit T_buf b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit T_buf b.1 <;> rfl
              rw [hfun, bitsToNat_natToBits hBp]
            have hc : Sum.elim good x (wire .mTotLe ⟨2 * B_pos, by dsimp only [arity]; omega⟩) = true := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1', good]
            rw [ha, hb, hc]; exact (decide_eq_true hTotLe).symm
          | mLenZero r =>
            change N_z.eval _ = 1; rw [hZE, hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mLenZero r) ⟨b.1, by dsimp only [arity]; omega⟩)) = len r := by
              dsimp only [len]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : Sum.elim good x (wire (.mLenZero r) ⟨B_pos, by dsimp only [arity]; omega⟩) =
                decide (len r = 0) := by dsimp only [wire]; simp [good]
            rw [ha, hb]
          | mActA r => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mOffZero pos =>
            change N_z.eval _ = 1; rw [hZE, hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mOffZero pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = offOut pos := by
              dsimp only [offOut]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : Sum.elim good x (wire (.mOffZero pos) ⟨B_pos, by dsimp only [arity]; omega⟩) =
                decide (offOut pos = 0) := by dsimp only [wire]; simp [good]
            rw [ha, hb]
          | mActB pos => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mLeTot pos =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mLeTot pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = totLen := by
              rw [← hPrefR, ← hPrefBits ⟨R_run, by omega⟩]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mLeTot pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = pos.1 := by
              have hfun : (fun b : Fin B_pos => Sum.elim good x (wire (.mLeTot pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_pos => Nat.testBit pos.1 b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit pos.1 b.1 <;> rfl
              rw [hfun, bitsToNat_natToBits (lt_trans pos.2 hBp)]
            have hc : Sum.elim good x (wire (.mLeTot pos) ⟨2 * B_pos, by dsimp only [arity]; omega⟩) =
                decide (totLen ≤ pos.1) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1', good]
            rw [ha, hb, hc]
          | mActEq pos =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
              Sum.elim_inr, good]
            change act pos = !decide (totLen ≤ pos.1)
            rw [hActSpec pos, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            omega
          | mZeroTag pos =>
            change N_zt.eval _ = 1; rw [hZTE, hite1]; intro h0 b
            have hge : ¬ (pos.1 < totLen) := by
              dsimp only [wire] at h0; simp only [↓reduceDIte, Sum.elim_inr] at h0
              change act pos = false at h0
              rw [hActSpec pos] at h0; exact of_decide_eq_false h0
            have hp := hPosSpec pos; rw [if_neg hge] at hp
            dsimp only [wire]; have hne : 1 + b.1 ≠ 0 := by omega
            simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]; exact hp.2.1 b
          | mZeroOff pos =>
            change N_zo.eval _ = 1; rw [hZOE, hite1]; intro h0 b
            have hge : ¬ (pos.1 < totLen) := by
              dsimp only [wire] at h0; simp only [↓reduceDIte, Sum.elim_inr] at h0
              change act pos = false at h0
              rw [hActSpec pos] at h0; exact of_decide_eq_false h0
            have hp := hPosSpec pos; rw [if_neg hge] at hp
            have hbi := (bitsToNat_eq_zero_iff _).mp hp.2.2 b
            dsimp only [wire]; have hne : 1 + b.1 ≠ 0 := by omega
            simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]; exact hbi
          | mFirstZero =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            by_cases hTpos : 0 < T_buf
            · simp only [hTpos, ↓reduceDIte, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
                Sum.elim_inl, Sum.elim_inr, good]
              intro ha0
              change act ⟨0, hTpos⟩ = true at ha0
              have hlt : 0 < totLen := by rw [hActSpec ⟨0, hTpos⟩] at ha0; exact of_decide_eq_true ha0
              have hp := hPosSpec ⟨0, hTpos⟩; rw [if_pos hlt] at hp
              obtain ⟨_, r, hr1, _, _, hor⟩ := hp
              exact decide_eq_true (by dsimp only at hor; omega)
            · simp [hTpos, good]
          | mContDef pos =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            by_cases hp : pos.1 + 1 < T_buf
            · simp only [hp, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, good]
              rfl
            · simp only [hp, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, good, Bool.false_and]
          | mOffPlus pos =>
            change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            by_cases hp : pos.1 + 1 < T_buf
            · have hB1 : 1 ≤ B_pos := by
                by_contra h0
                have hB0 : B_pos = 0 := by omega
                have hpow : 2 ^ B_pos = 1 := by rw [hB0]; rfl
                omega
              have hoffLe : offOut pos ≤ pos.1 := by
                have hs := hPosSpec pos
                by_cases h : pos.1 < totLen
                · rw [if_pos h] at hs; obtain ⟨_, r, _, _, _, ho⟩ := hs; omega
                · rw [if_neg h] at hs; omega
              have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = offOut pos := by
                dsimp only [offOut]; congr 1; funext b; dsimp only [wire]; simp [hp, b.2]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 1 := by
                rw [← hOneBits hB1]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [hp, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left]
                split_ifs <;> rfl
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) = offOut pos + 1 := by
                have hfun : (fun b : Fin B_pos => Sum.elim good x (wire (.mOffPlus pos) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                    (fun b : Fin B_pos => Nat.testBit (offOut pos + 1) b.1) := by
                  funext b; dsimp only [wire]
                  have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
                  have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                  simp [hp, h1', h2', good]
                rw [hfun, bitsToNat_natToBits (by omega)]
              rw [ha, hb, hc]
            · have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h2' : b.1 < 2 * B_pos := by omega
                  simp [hp, h2', good]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h2' : B_pos + b.1 < 2 * B_pos := by omega
                  simp [hp, h2', good]
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mOffPlus pos) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  dsimp only [wire]
                  have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                  simp [hp, h2', good]
              rw [ha, hb, hc]
          | mStepOff pos =>
            change N_eqB.eval _ = 1; rw [hEqBE, hite1]; intro hc b
            by_cases hp : pos.1 + 1 < T_buf
            · dsimp only [wire] at hc; simp only [hp, ↓reduceDIte, Sum.elim_inl, good] at hc
              obtain ⟨haS, hne0⟩ := Bool.and_eq_true_iff.mp hc
              have hne0' : offOut ⟨pos.1 + 1, hp⟩ ≠ 0 :=
                of_decide_eq_false (by revert hne0; cases decide (offOut ⟨pos.1 + 1, hp⟩ = 0) <;> simp)
              have hltS : pos.1 + 1 < totLen := by rw [hActSpec ⟨pos.1 + 1, hp⟩] at haS; exact of_decide_eq_true haS
              have hS := hPosSpec ⟨pos.1 + 1, hp⟩; rw [if_pos hltS] at hS
              obtain ⟨_, r, hr1, hr2, _, hoS⟩ := hS
              have hP := hPosSpec pos; rw [if_pos (by omega : pos.1 < totLen)] at hP
              obtain ⟨_, r', hr'1, hr'2, _, hoP⟩ := hP
              have hrEq : r' = r := by
                dsimp only [pref] at hr1 hr2 hr'1 hr'2 hoS
                rcases lt_trichotomy r'.1 r.1 with h1' | h2' | h3'
                · have hm := prefSum_mono len h1'; omega
                · exact Fin.ext h2'
                · have hm := prefSum_mono len h3'; omega
              subst hrEq
              have hEqN : offOut ⟨pos.1 + 1, hp⟩ = offOut pos + 1 := by dsimp only at hoS; omega
              dsimp only [wire]
              have h1' : 1 + b.1 ≠ 0 := by omega
              have h2' : 1 + b.1 < 1 + B_pos := by omega
              have h3' : 1 + B_pos + b.1 ≠ 0 := by omega
              have h4' : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
              simp only [hp, ↓reduceDIte, ↓reduceIte, h1', h2', h3', h4', Nat.add_sub_cancel_left,
                Sum.elim_inl, Sum.elim_inr, good]
              rw [← hEqN]; dsimp only [offOut]
              exact (bitsToNat_testBit (fun b' : Fin B_pos => x ⟨R_run * runW + (pos.1 + 1) * bufW + 1 + W_tag + b'.1, by
                have h3 := Nat.mul_le_mul_right bufW (show pos.1 + 1 + 1 ≤ T_buf by omega)
                rw [Nat.add_mul, one_mul] at h3; dsimp only [totW, runW, bufW] at h3 ⊢; omega⟩) b).symm
            · dsimp only [wire] at hc; simp [hp, good] at hc
          | mStepTag pos =>
            change N_eqW.eval _ = 1; rw [hEqWE, hite1]; intro hc b
            by_cases hp : pos.1 + 1 < T_buf
            · dsimp only [wire] at hc; simp only [hp, ↓reduceDIte, Sum.elim_inl, good] at hc
              obtain ⟨haS, hne0⟩ := Bool.and_eq_true_iff.mp hc
              have hne0' : offOut ⟨pos.1 + 1, hp⟩ ≠ 0 :=
                of_decide_eq_false (by revert hne0; cases decide (offOut ⟨pos.1 + 1, hp⟩ = 0) <;> simp)
              have hltS : pos.1 + 1 < totLen := by rw [hActSpec ⟨pos.1 + 1, hp⟩] at haS; exact of_decide_eq_true haS
              have hS := hPosSpec ⟨pos.1 + 1, hp⟩; rw [if_pos hltS] at hS
              obtain ⟨_, r, hr1, hr2, hTS, hoS⟩ := hS
              have hP := hPosSpec pos; rw [if_pos (by omega : pos.1 < totLen)] at hP
              obtain ⟨_, r', hr'1, hr'2, hTP, _⟩ := hP
              have hrEq : r' = r := by
                dsimp only [pref] at hr1 hr2 hr'1 hr'2 hoS
                rcases lt_trichotomy r'.1 r.1 with h1' | h2' | h3'
                · have hm := prefSum_mono len h1'; omega
                · exact Fin.ext h2'
                · have hm := prefSum_mono len h3'; omega
              subst hrEq
              dsimp only [wire]
              have h1' : 1 + b.1 ≠ 0 := by omega
              have h2' : 1 + b.1 < 1 + W_tag := by omega
              have h3' : 1 + W_tag + b.1 ≠ 0 := by omega
              have h4' : ¬ (1 + W_tag + b.1 < 1 + W_tag) := by omega
              simp only [hp, ↓reduceDIte, h1', h2', h3', h4', Nat.add_sub_cancel_left, Sum.elim_inr]
              exact congrFun (hTS.trans hTP.symm) b
            · dsimp only [wire] at hc; simp [hp, good] at hc
          | mMatch =>
            obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ :=
              reMatchWire_eval R_run T_buf B_pos W_tag hBp x good rfl rfl
            change N_mt.eval (fun p => Sum.elim good x (reMatchWire R_run T_buf B_pos W_tag p)) = 1
            rw [hMtE]; dsimp only [matchFun, recW]; rw [hite1]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro r₁ r₂ ha₁ ha₂ hk
              rw [hA_act r₁] at ha₁; rw [hA_act r₂] at ha₂
              have hl1 : 0 < len r₁ := by
                dsimp only [good] at ha₁
                have : decide (len r₁ = 0) = false := by revert ha₁; cases decide (len r₁ = 0) <;> simp
                have := of_decide_eq_false this; omega
              have hl2 : 0 < len r₂ := by
                dsimp only [good] at ha₂
                have : decide (len r₂ = 0) = false := by revert ha₂; cases decide (len r₂ = 0) <;> simp
                have := of_decide_eq_false this; omega
              rw [hA_key r₁, hA_key r₂, hPrefBits ⟨r₁.1, by omega⟩, hPrefBits ⟨r₂.1, by omega⟩] at hk
              rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
              · have hm := prefSum_mono len hlt; dsimp only [pref] at hk; omega
              · exact Fin.ext heq
              · have hm := prefSum_mono len hgt; dsimp only [pref] at hk; omega
            · intro p₁ p₂ _ _ hk; rw [hB_key p₁, hB_key p₂] at hk; exact Fin.ext hk
            · intro r har
              rw [hA_act r] at har; dsimp only [good] at har
              have hl : 0 < len r := by
                have : decide (len r = 0) = false := by revert har; cases decide (len r = 0) <;> simp
                have := of_decide_eq_false this; omega
              have hltTot : pref r.1 < totLen := lt_of_lt_of_le (by omega : pref r.1 < pref r.1 + len r) (prefSum_add_le_tot len r)
              let pos : Fin T_buf := ⟨pref r.1, lt_of_lt_of_le hltTot hTotLe⟩
              have hp := hPosSpec pos; rw [if_pos hltTot] at hp
              obtain ⟨haP, r', hr'1, hr'2, hTP, hoP⟩ := hp
              have hrEq : r' = r := by
                dsimp only [pref, pos] at hr'1 hr'2
                rcases lt_trichotomy r'.1 r.1 with h1' | h2' | h3'
                · have hm := prefSum_mono len h1'; omega
                · exact Fin.ext h2'
                · have hm := prefSum_mono len h3'; omega
              rw [hrEq] at hTP hoP
              have hPosVal : pos.1 = pref r.1 := rfl
              refine ⟨pos, ?_, ?_, ?_⟩
              · rw [hB_act pos]; dsimp only [good]
                rw [haP, decide_eq_true (by omega)]; rfl
              · rw [hB_key pos, hA_key r, hPrefBits ⟨r.1, by omega⟩]
              · funext b; rw [hB_val pos b, hA_val r b]; exact congrFun hTP b
            · intro pos hbp
              rw [hB_act pos] at hbp; dsimp only [good] at hbp
              obtain ⟨haP, ho0⟩ := Bool.and_eq_true_iff.mp hbp
              have ho0' : offOut pos = 0 := of_decide_eq_true ho0
              have hltTot : pos.1 < totLen := by rw [hActSpec pos] at haP; exact of_decide_eq_true haP
              have hp := hPosSpec pos; rw [if_pos hltTot] at hp
              obtain ⟨_, r, hr1, hr2, hTP, hoP⟩ := hp
              refine ⟨r, ?_, ?_, ?_⟩
              · rw [hA_act r]; dsimp only [good]; simp [decide_eq_false (by omega : len r ≠ 0)]
              · rw [hA_key r, hB_key pos, hPrefBits ⟨r.1, by omega⟩]; dsimp only [pref] at hr1 hoP ⊢; omega
              · funext b; rw [hA_val r b, hB_val pos b]; exact (congrFun hTP b).symm
      by_cases hg : assign = good
      · rw [if_pos hg]
        dsimp only [batcherRunExpandFun]
        by_cases hc : targetCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  -- Size bound
  have hS1 := le_trans (netVol_le_of_exists N hNT hEq) hNSz
  have hModSum : (∑ m : ReMod R_run T_buf B_pos, 3 * (net m).size) =
      6 + 6 + 3 * N_le.size + 9 + 3 * N_mt.size + 6 * B_pos +
      R_run * (3 * N_add.size) + R_run * (3 * N_z.size) + 9 * R_run +
      T_buf * (3 * N_z.size) + 12 * T_buf + T_buf * (3 * N_le.size) + 9 * T_buf +
      T_buf * (3 * N_zt.size) + T_buf * (3 * N_zo.size) + 12 * T_buf +
      T_buf * (3 * N_add.size) + T_buf * (3 * N_eqB.size) + T_buf * (3 * N_eqW.size) := by
    rw [sum_reMod (fun m => 3 * (net m).size)]
    have s1 : (∑ b : Fin B_pos, 3 * (net (.mPref0 b)).size) = 6 * B_pos := by
      have : ∀ b : Fin B_pos, 3 * (net (.mPref0 b)).size = 6 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s2 : (∑ r : Fin R_run, 3 * (net (.mPrefStep r)).size) = R_run * (3 * N_add.size) := by
      have : ∀ r : Fin R_run, 3 * (net (.mPrefStep r)).size = 3 * N_add.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s3 : (∑ r : Fin R_run, 3 * (net (.mLenZero r)).size) = R_run * (3 * N_z.size) := by
      have : ∀ r : Fin R_run, 3 * (net (.mLenZero r)).size = 3 * N_z.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s4 : (∑ r : Fin R_run, 3 * (net (.mActA r)).size) = 9 * R_run := by
      have : ∀ r : Fin R_run, 3 * (net (.mActA r)).size = 9 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s5 : (∑ p : Fin T_buf, 3 * (net (.mOffZero p)).size) = T_buf * (3 * N_z.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mOffZero p)).size = 3 * N_z.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s6 : (∑ p : Fin T_buf, 3 * (net (.mActB p)).size) = 12 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mActB p)).size = 12 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s7 : (∑ p : Fin T_buf, 3 * (net (.mLeTot p)).size) = T_buf * (3 * N_le.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mLeTot p)).size = 3 * N_le.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s8 : (∑ p : Fin T_buf, 3 * (net (.mActEq p)).size) = 9 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mActEq p)).size = 9 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s9 : (∑ p : Fin T_buf, 3 * (net (.mZeroTag p)).size) = T_buf * (3 * N_zt.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mZeroTag p)).size = 3 * N_zt.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s10 : (∑ p : Fin T_buf, 3 * (net (.mZeroOff p)).size) = T_buf * (3 * N_zo.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mZeroOff p)).size = 3 * N_zo.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s11 : (∑ p : Fin T_buf, 3 * (net (.mContDef p)).size) = 12 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mContDef p)).size = 12 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s12 : (∑ p : Fin T_buf, 3 * (net (.mOffPlus p)).size) = T_buf * (3 * N_add.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mOffPlus p)).size = 3 * N_add.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s13 : (∑ p : Fin T_buf, 3 * (net (.mStepOff p)).size) = T_buf * (3 * N_eqB.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mStepOff p)).size = 3 * N_eqB.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s14 : (∑ p : Fin T_buf, 3 * (net (.mStepTag p)).size) = T_buf * (3 * N_eqW.size) := by
      have : ∀ p : Fin T_buf, 3 * (net (.mStepTag p)).size = 3 * N_eqW.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have sF : 3 * (net .mFalse).size = 6 := rfl
    have sT : 3 * (net .mTrue).size = 6 := rfl
    have sTL : 3 * (net .mTotLe).size = 3 * N_le.size := rfl
    have sFZ : 3 * (net .mFirstZero).size = 9 := rfl
    have sM : 3 * (net .mMatch).size = 3 * N_mt.size := rfl
    rw [sF, sT, sTL, sFZ, sM, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  have hCardInt : Fintype.card (ReVar R_run T_buf B_pos) =
      2 + (R_run + 1) * B_pos + 2 * R_run + 4 * T_buf + T_buf * B_pos := by
    rw [Fintype.card_congr (reVarEquiv R_run T_buf B_pos)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]; omega
  exact batcherRunExpand_size_arith C_arith C_bs R_run T_buf B_pos W_tag
    N_add.size N_le.size N_z.size N_zt.size N_zo.size N_eqB.size N_eqW.size N_mt.size
    (netVol K batcherRunExpandFun)
    (by rw [hAddSz]; exact hAdd B_pos) (by rw [hLeSz]; exact hLe B_pos)
    hZSz hZTSz hZOSz hEqBSz hEqWSz (by rw [hMtSz]; exact hMtVol)
    (by rw [hModSum, hCardInt] at hS1; dsimp only [totW, runW, bufW] at hS1; exact hS1)

/-! ## Section 3: Part 2 — Wide-Chunk Stream Packing & Unpacking -/

private lemma totChk_le_K_chk {D_str T_bits w_chk : ℕ} (hw : 1 ≤ w_chk)
    (len : Fin D_str → ℕ) (htot : (∑ d : Fin D_str, len d) ≤ T_bits) :
    (∑ d : Fin D_str, (len d + w_chk - 1) / w_chk) ≤ (T_bits + w_chk - 1) / w_chk + D_str := by
  have hmul : (∑ d : Fin D_str, (len d + w_chk - 1) / w_chk) * w_chk ≤
      ((T_bits + w_chk - 1) / w_chk + D_str) * w_chk := by
    rw [Finset.sum_mul, Nat.add_mul]
    have h1 : (∑ d : Fin D_str, (len d + w_chk - 1) / w_chk * w_chk) ≤
        ∑ d : Fin D_str, (len d + w_chk) :=
      Finset.sum_le_sum fun d _ => by
        have := Nat.div_mul_le_self (len d + w_chk - 1) w_chk
        omega
    have h2 : (∑ d : Fin D_str, (len d + w_chk)) = (∑ d : Fin D_str, len d) + D_str * w_chk := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h3 : T_bits ≤ (T_bits + w_chk - 1) / w_chk * w_chk := by
      have hdiv := Nat.div_add_mod (T_bits + w_chk - 1) w_chk
      have hmod := Nat.mod_lt (T_bits + w_chk - 1) (by omega : 0 < w_chk)
      rw [mul_comm] at hdiv; omega
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma divCeil_spec_iff {w L q : ℕ} (hw : 1 ≤ w) :
    (L ≤ q * w ∧ q * w < L + w) ↔ q = (L + w - 1) / w := by
  constructor
  · rintro ⟨h1, h2⟩
    have hdiv := Nat.div_add_mod (L + w - 1) w
    have hmod := Nat.mod_lt (L + w - 1) (by omega : 0 < w)
    rw [mul_comm] at hdiv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q + 1) * w ≤ ((L + w - 1) / w) * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    · have : ((L + w - 1) / w + 1) * w ≤ q * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
  · rintro rfl
    have hdiv := Nat.div_add_mod (L + w - 1) w
    have hmod := Nat.mod_lt (L + w - 1) (by omega : 0 < w)
    rw [mul_comm] at hdiv; omega

private lemma chunkStream_canonical_exists_unique (D_str T_bits w_chk : ℕ) (_hw : 1 ≤ w_chk)
    (len : Fin D_str → ℕ) (_htot : (∑ d : Fin D_str, len d) ≤ T_bits)
    (pay : ∀ d : Fin D_str, Fin (len d) → Bool) :
    let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
    let prefLen (d : Fin D_str) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
    let totBits : ℕ := ∑ d : Fin D_str, len d
    let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
    let prefChk (d : Fin D_str) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
    let totChk : ℕ := ∑ d : Fin D_str, numChk d
    ∃! data :
        ((Fin T_bits → Bool) × (Fin T_bits → ℕ) × (Fin T_bits → ℕ) × (Fin T_bits → Bool)) ×
        ((Fin K_chk → Bool) × (Fin K_chk → ℕ) × (Fin K_chk → ℕ) ×
          (Fin K_chk → Fin w_chk → Bool)),
      let actBit := data.1.1
      let strBit := data.1.2.1
      let offBit := data.1.2.2.1
      let valBit := data.1.2.2.2
      let actChk := data.2.1
      let strChk := data.2.2.1
      let cidxChk := data.2.2.2.1
      let payChk := data.2.2.2.2
      (∀ pos : Fin T_bits,
        if pos.1 < totBits then
          actBit pos = true ∧
          ∃ (d : Fin D_str) (hd : pos.1 - prefLen d < len d),
            prefLen d ≤ pos.1 ∧ strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d ∧
            valBit pos = pay d ⟨pos.1 - prefLen d, hd⟩
        else
          actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
      (∀ k : Fin K_chk,
        if k.1 < totChk then
          actChk k = true ∧
          ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
            strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
            ∀ j : Fin w_chk,
              if hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                payChk k j = pay d ⟨(k.1 - prefChk d) * w_chk + j.1, hj⟩
              else payChk k j = false
        else
          actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
          ∀ j : Fin w_chk, payChk k j = false) := by
  intro K_chk prefLen totBits numChk prefChk totChk
  let runB (pos : Fin T_bits) (h : pos.1 < totBits) : Fin D_str :=
    (exists_unique_run_of_lt_tot len pos.1 h).choose
  have hRunB : ∀ (pos : Fin T_bits) (h : pos.1 < totBits),
      prefLen (runB pos h) ≤ pos.1 ∧ pos.1 < prefLen (runB pos h) + len (runB pos h) :=
    fun pos h => (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.1
  let runC (k : Fin K_chk) (h : k.1 < totChk) : Fin D_str :=
    (exists_unique_run_of_lt_tot numChk k.1 h).choose
  have hRunC : ∀ (k : Fin K_chk) (h : k.1 < totChk),
      prefChk (runC k h) ≤ k.1 ∧ k.1 < prefChk (runC k h) + numChk (runC k h) :=
    fun k h => (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.1
  let actBit0 (pos : Fin T_bits) : Bool := decide (pos.1 < totBits)
  let strBit0 (pos : Fin T_bits) : ℕ := if h : pos.1 < totBits then (runB pos h).1 else 0
  let offBit0 (pos : Fin T_bits) : ℕ := if h : pos.1 < totBits then pos.1 - prefLen (runB pos h) else 0
  let valBit0 (pos : Fin T_bits) : Bool :=
    if h : pos.1 < totBits then
      pay (runB pos h) ⟨pos.1 - prefLen (runB pos h), by have := hRunB pos h; omega⟩
    else false
  let actChk0 (k : Fin K_chk) : Bool := decide (k.1 < totChk)
  let strChk0 (k : Fin K_chk) : ℕ := if h : k.1 < totChk then (runC k h).1 else 0
  let cidxChk0 (k : Fin K_chk) : ℕ := if h : k.1 < totChk then k.1 - prefChk (runC k h) else 0
  let payChk0 (k : Fin K_chk) (j : Fin w_chk) : Bool :=
    if h : k.1 < totChk then
      if hj : (k.1 - prefChk (runC k h)) * w_chk + j.1 < len (runC k h) then
        pay (runC k h) ⟨(k.1 - prefChk (runC k h)) * w_chk + j.1, hj⟩
      else false
    else false
  refine ⟨((actBit0, strBit0, offBit0, valBit0), (actChk0, strChk0, cidxChk0, payChk0)), ⟨?_, ?_⟩, ?_⟩
  · intro pos
    by_cases h : pos.1 < totBits
    · rw [if_pos h]
      refine ⟨decide_eq_true h, runB pos h, by have := hRunB pos h; omega, (hRunB pos h).1, ?_, ?_, ?_⟩
      · dsimp only [strBit0]; rw [dif_pos h]
      · dsimp only [offBit0]; rw [dif_pos h]
      · dsimp only [valBit0]; rw [dif_pos h]
    · rw [if_neg h]
      exact ⟨decide_eq_false h, by dsimp only [strBit0]; rw [dif_neg h],
             by dsimp only [offBit0]; rw [dif_neg h], by dsimp only [valBit0]; rw [dif_neg h]⟩
  · intro k
    by_cases h : k.1 < totChk
    · rw [if_pos h]
      refine ⟨decide_eq_true h, runC k h, (hRunC k h).1, (hRunC k h).2, ?_, ?_, fun j => ?_⟩
      · dsimp only [strChk0]; rw [dif_pos h]
      · dsimp only [cidxChk0]; rw [dif_pos h]
      · dsimp only [payChk0]; rw [dif_pos h]
        split_ifs with hj <;> rfl
    · rw [if_neg h]
      exact ⟨decide_eq_false h, by dsimp only [strChk0]; rw [dif_neg h],
             by dsimp only [cidxChk0]; rw [dif_neg h],
             fun j => by dsimp only [payChk0]; rw [dif_neg h]⟩
  · rintro ⟨⟨ab1, sb1, ob1, vb1⟩, ⟨ac1, sc1, cc1, pc1⟩⟩ ⟨hB, hC⟩
    dsimp only at hB hC
    have hab : ab1 = actBit0 := funext fun pos => by
      have hp := hB pos; by_cases h : pos.1 < totBits
      · rw [if_pos h] at hp; exact hp.1.trans (decide_eq_true h).symm
      · rw [if_neg h] at hp; exact hp.1.trans (decide_eq_false h).symm
    have hsb : sb1 = strBit0 := funext fun pos => by
      have hp := hB pos; by_cases h : pos.1 < totBits
      · rw [if_pos h] at hp; obtain ⟨_, d, hd, hle, hsd, _, _⟩ := hp
        dsimp only [prefLen] at hd hle
        have hdeq : d = runB pos h := (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.2 d ⟨hle, by omega⟩
        dsimp only [strBit0]; rw [dif_pos h, ← hdeq]; exact hsd
      · rw [if_neg h] at hp; dsimp only [strBit0]; rw [dif_neg h]; exact hp.2.1
    have hob : ob1 = offBit0 := funext fun pos => by
      have hp := hB pos; by_cases h : pos.1 < totBits
      · rw [if_pos h] at hp; obtain ⟨_, d, hd, hle, _, hod, _⟩ := hp
        dsimp only [prefLen] at hd hle
        have hdeq : d = runB pos h := (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.2 d ⟨hle, by omega⟩
        dsimp only [offBit0]; rw [dif_pos h, ← hdeq]; exact hod
      · rw [if_neg h] at hp; dsimp only [offBit0]; rw [dif_neg h]; exact hp.2.2.1
    have hvb : vb1 = valBit0 := funext fun pos => by
      have hp := hB pos; by_cases h : pos.1 < totBits
      · rw [if_pos h] at hp; obtain ⟨_, d, hd, hle, _, _, hvd⟩ := hp
        dsimp only [prefLen] at hd hle
        have hdeq : d = runB pos h := (exists_unique_run_of_lt_tot len pos.1 h).choose_spec.2 d ⟨hle, by omega⟩
        subst hdeq; dsimp only [valBit0]; rw [dif_pos h]; exact hvd
      · rw [if_neg h] at hp; dsimp only [valBit0]; rw [dif_neg h]; exact hp.2.2.2
    have hac : ac1 = actChk0 := funext fun k => by
      have hk := hC k; by_cases h : k.1 < totChk
      · rw [if_pos h] at hk; exact hk.1.trans (decide_eq_true h).symm
      · rw [if_neg h] at hk; exact hk.1.trans (decide_eq_false h).symm
    have hsc : sc1 = strChk0 := funext fun k => by
      have hk := hC k; by_cases h : k.1 < totChk
      · rw [if_pos h] at hk; obtain ⟨_, d, h1, h2, hsd, _, _⟩ := hk
        have hdeq : d = runC k h := (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
        dsimp only [strChk0]; rw [dif_pos h, ← hdeq]; exact hsd
      · rw [if_neg h] at hk; dsimp only [strChk0]; rw [dif_neg h]; exact hk.2.1
    have hcc : cc1 = cidxChk0 := funext fun k => by
      have hk := hC k; by_cases h : k.1 < totChk
      · rw [if_pos h] at hk; obtain ⟨_, d, h1, h2, _, hcd, _⟩ := hk
        have hdeq : d = runC k h := (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
        dsimp only [cidxChk0]; rw [dif_pos h, ← hdeq]; exact hcd
      · rw [if_neg h] at hk; dsimp only [cidxChk0]; rw [dif_neg h]; exact hk.2.2.1
    have hpc : pc1 = payChk0 := funext fun k => funext fun j => by
      have hk := hC k; by_cases h : k.1 < totChk
      · rw [if_pos h] at hk; obtain ⟨_, d, h1, h2, _, _, hpd⟩ := hk
        have hdeq : d = runC k h := (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
        have hj := hpd j
        dsimp only [payChk0]; rw [dif_pos h, ← hdeq]
        by_cases hlt : (k.1 - prefChk d) * w_chk + j.1 < len d
        · rw [dif_pos hlt] at hj ⊢; exact hj
        · rw [dif_neg hlt] at hj ⊢; exact hj
      · rw [if_neg h] at hk; dsimp only [payChk0]; rw [dif_neg h]; exact hk.2.2.2 j
    simp only [Prod.mk.injEq]; exact ⟨⟨hab, hsb, hob, hvb⟩, ⟨hac, hsc, hcc, hpc⟩⟩

private inductive CsVar (D_str K_chk w_chk B_pos : ℕ) : Type
  | vFalse
  | vTrue
  | vNumChk (d : Fin D_str) (b : Fin B_pos)
  | vLenChk (k : Fin K_chk) (b : Fin B_pos)
  | vBaseOff (k : Fin K_chk) (b : Fin B_pos)
  | vBitOff (k : Fin K_chk) (j : Fin w_chk) (b : Fin B_pos)
  | vGeLen (k : Fin K_chk) (j : Fin w_chk)
  | vBitAct (k : Fin K_chk) (j : Fin w_chk)
  deriving DecidableEq

private def csVarEquiv (D_str K_chk w_chk B_pos : ℕ) :
    CsVar D_str K_chk w_chk B_pos ≃
      (Unit ⊕ Unit) ⊕ (Fin D_str × Fin B_pos) ⊕
      ((Fin K_chk × Fin B_pos) ⊕ (Fin K_chk × Fin B_pos)) ⊕
      (Fin K_chk × Fin w_chk × Fin B_pos) ⊕
      ((Fin K_chk × Fin w_chk) ⊕ (Fin K_chk × Fin w_chk)) where
  toFun
    | .vFalse => Sum.inl (Sum.inl ())
    | .vTrue => Sum.inl (Sum.inr ())
    | .vNumChk d b => Sum.inr (Sum.inl (d, b))
    | .vLenChk k b => Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, b))))
    | .vBaseOff k b => Sum.inr (Sum.inr (Sum.inl (Sum.inr (k, b))))
    | .vBitOff k j b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j, b))))
    | .vGeLen k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))
    | .vBitAct k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))))
  invFun
    | Sum.inl (Sum.inl ()) => .vFalse
    | Sum.inl (Sum.inr ()) => .vTrue
    | Sum.inr (Sum.inl (d, b)) => .vNumChk d b
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, b)))) => .vLenChk k b
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (k, b)))) => .vBaseOff k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j, b)))) => .vBitOff k j b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))) => .vGeLen k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))) => .vBitAct k j
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩) | ⟨d, b⟩ | (⟨k, b⟩ | ⟨k, b⟩) | ⟨k, j, b⟩ | (⟨k, j⟩ | ⟨k, j⟩) <;> rfl

private instance instFintypeCsVar (D_str K_chk w_chk B_pos : ℕ) :
    Fintype (CsVar D_str K_chk w_chk B_pos) :=
  Fintype.ofEquiv _ (csVarEquiv D_str K_chk w_chk B_pos).symm

private lemma card_csVar (D_str K_chk w_chk B_pos : ℕ) :
    Fintype.card (CsVar D_str K_chk w_chk B_pos) =
      2 + D_str * B_pos + 2 * (K_chk * B_pos) + K_chk * w_chk * B_pos + 2 * (K_chk * w_chk) := by
  rw [Fintype.card_congr (csVarEquiv D_str K_chk w_chk B_pos)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]; ring

private inductive CsMod (D_str T_bits K_chk w_chk B_pos : ℕ) : Type
  | mFalse
  | mTrue
  | mExpBit
  | mExpChk
  | mMatch
  | mDivCeil (d : Fin D_str)
  | mPinVal (pos : Fin T_bits)
  | mBaseMul (k : Fin K_chk)
  | mBitOff0 (k : Fin K_chk) (b : Fin B_pos)
  | mBitOffStep (k : Fin K_chk) (j : Fin w_chk)
  | mGeLen (k : Fin K_chk) (j : Fin w_chk)
  | mBitAct (k : Fin K_chk) (j : Fin w_chk)
  | mPinPay (k : Fin K_chk) (j : Fin w_chk)
  deriving DecidableEq

private def csModEquiv (D_str T_bits K_chk w_chk B_pos : ℕ) :
    CsMod D_str T_bits K_chk w_chk B_pos ≃
      (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
      (Fin D_str ⊕ Fin T_bits ⊕ Fin K_chk ⊕ (Fin K_chk × Fin B_pos)) ⊕
      ((Fin K_chk × Fin w_chk) ⊕ (Fin K_chk × Fin w_chk) ⊕
        (Fin K_chk × Fin w_chk) ⊕ (Fin K_chk × Fin w_chk)) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mExpBit => Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))
    | .mExpChk => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    | .mDivCeil d => Sum.inr (Sum.inl (Sum.inl d))
    | .mPinVal p => Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))
    | .mBaseMul k => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
    | .mBitOff0 k b => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (k, b)))))
    | .mBitOffStep k j => Sum.inr (Sum.inr (Sum.inl (k, j)))
    | .mGeLen k j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))
    | .mBitAct k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))
    | .mPinPay k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => .mExpBit
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .mExpChk
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .mMatch
    | Sum.inr (Sum.inl (Sum.inl d)) => .mDivCeil d
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl p))) => .mPinVal p
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k)))) => .mBaseMul k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (k, b))))) => .mBitOff0 k b
    | Sum.inr (Sum.inr (Sum.inl (k, j))) => .mBitOffStep k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))) => .mGeLen k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))) => .mBitAct k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))) => .mPinPay k j
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | (d | p | k | ⟨k, b⟩) |
      (⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩) <;> rfl

private instance instFintypeCsMod (D_str T_bits K_chk w_chk B_pos : ℕ) :
    Fintype (CsMod D_str T_bits K_chk w_chk B_pos) :=
  Fintype.ofEquiv _ (csModEquiv D_str T_bits K_chk w_chk B_pos).symm

private lemma sum_csMod {D_str T_bits K_chk w_chk B_pos : ℕ}
    (f : CsMod D_str T_bits K_chk w_chk B_pos → ℕ) :
    (∑ m : CsMod D_str T_bits K_chk w_chk B_pos, f m) =
      f .mFalse + f .mTrue + f .mExpBit + f .mExpChk + f .mMatch +
      (∑ d : Fin D_str, f (.mDivCeil d)) +
      (∑ p : Fin T_bits, f (.mPinVal p)) +
      (∑ k : Fin K_chk, f (.mBaseMul k)) +
      (∑ kb : Fin K_chk × Fin B_pos, f (.mBitOff0 kb.1 kb.2)) +
      (∑ kj : Fin K_chk × Fin w_chk, f (.mBitOffStep kj.1 kj.2)) +
      (∑ kj : Fin K_chk × Fin w_chk, f (.mGeLen kj.1 kj.2)) +
      (∑ kj : Fin K_chk × Fin w_chk, f (.mBitAct kj.1 kj.2)) +
      (∑ kj : Fin K_chk × Fin w_chk, f (.mPinPay kj.1 kj.2)) := by
  rw [Fintype.sum_equiv (csModEquiv D_str T_bits K_chk w_chk B_pos) f
    (fun y => f ((csModEquiv D_str T_bits K_chk w_chk B_pos).symm y))
    (fun m => by cases m <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, csModEquiv]
  change (f .mFalse + (f .mTrue + (f .mExpBit + (f .mExpChk + f .mMatch)))) +
    (((∑ d : Fin D_str, f (.mDivCeil d)) + ((∑ p : Fin T_bits, f (.mPinVal p)) +
      ((∑ k : Fin K_chk, f (.mBaseMul k)) + (∑ kb : Fin K_chk × Fin B_pos, f (.mBitOff0 kb.1 kb.2))))) +
     ((∑ kj : Fin K_chk × Fin w_chk, f (.mBitOffStep kj.1 kj.2)) +
      ((∑ kj : Fin K_chk × Fin w_chk, f (.mGeLen kj.1 kj.2)) +
       ((∑ kj : Fin K_chk × Fin w_chk, f (.mBitAct kj.1 kj.2)) +
        (∑ kj : Fin K_chk × Fin w_chk, f (.mPinPay kj.1 kj.2)))))) = _
  omega

/-- Extracted wiring for `mExpBit` inside `chunkStreamPack_bound`. -/
private def csExpBitWire (D_str T_bits K_chk w_chk B_s B_pos : ℕ)
    (p : Fin (D_str * (B_pos + B_s) + T_bits * (1 + B_s + B_pos))) :
    CsVar D_str K_chk w_chk B_pos ⊕
      Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) :=
  let runW := B_pos + B_s
  let bufW := 1 + B_s + B_pos
  let bitRecW := 1 + B_s + B_pos + 1
  if hA : p.1 < D_str * runW then
    let d : Fin D_str := ⟨p.1 / runW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm D_str runW))⟩
    let q : ℕ := p.1 % runW
    if hq : q < B_pos then
      Sum.inr ⟨d.1 * B_pos + q, by
        have h1 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    else if Nat.testBit d.1 (q - B_pos) then Sum.inl .vTrue else Sum.inl .vFalse
  else
    let off : ℕ := p.1 - D_str * runW
    have hoff_lt : off < T_bits * bufW := by
      have hp := p.2; dsimp only [off, runW, bufW] at hA hp ⊢; omega
    let pos : Fin T_bits := ⟨off / bufW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm T_bits bufW))⟩
    let q : ℕ := off % bufW
    Sum.inr ⟨D_str * B_pos + pos.1 * bitRecW + q, by
      have hqlt : q < bufW := Nat.mod_lt off (by dsimp only [bufW]; omega)
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [bufW, bitRecW] at h1 hqlt ⊢; omega⟩

/-- Extracted wiring for `mExpChk` inside `chunkStreamPack_bound`. -/
private def csExpChkWire (D_str T_bits K_chk w_chk B_s B_pos : ℕ)
    (p : Fin (D_str * (B_pos + (B_s + B_pos)) + K_chk * (1 + (B_s + B_pos) + B_pos))) :
    CsVar D_str K_chk w_chk B_pos ⊕
      Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) :=
  let runW := B_pos + (B_s + B_pos)
  let bufW := 1 + (B_s + B_pos) + B_pos
  let bitRecW := 1 + B_s + B_pos + 1
  let chkRecW := 1 + B_s + B_pos + w_chk
  if hA : p.1 < D_str * runW then
    let d : Fin D_str := ⟨p.1 / runW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm D_str runW))⟩
    let q : ℕ := p.1 % runW
    if hq1 : q < B_pos then Sum.inl (.vNumChk d ⟨q, hq1⟩)
    else if hq2 : q < B_pos + B_s then
      if Nat.testBit d.1 (q - B_pos) then Sum.inl .vTrue else Sum.inl .vFalse
    else
      Sum.inr ⟨d.1 * B_pos + (q - (B_pos + B_s)), by
        have hRunPos : 0 < runW := by
          by_contra h0; have hr0 : runW = 0 := by omega
          rw [hr0, mul_zero] at hA; omega
        have hqlt : q < runW := Nat.mod_lt p.1 hRunPos
        have h1 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at hqlt; omega⟩
  else
    let off : ℕ := p.1 - D_str * runW
    have hoff_lt : off < K_chk * bufW := by
      have hp := p.2; dsimp only [off, runW, bufW] at hA hp ⊢; omega
    let k : Fin K_chk := ⟨off / bufW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm K_chk bufW))⟩
    let q : ℕ := off % bufW
    if hq0 : q = 0 then
      Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩
    else if hq1 : q < 1 + B_s then
      Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + (q - 1), by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩
    else if hq2 : q < 1 + B_s + B_pos then
      Sum.inl (.vLenChk k ⟨q - (1 + B_s), by omega⟩)
    else
      Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + (q - (1 + B_s + B_pos)), by
        have hqlt : q < bufW := Nat.mod_lt off (by dsimp only [bufW]; omega)
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW, bufW] at h1 hqlt ⊢; omega⟩

/-- Extracted wiring for `mMatch` inside `chunkStreamPack_bound`. -/
private def csMatchWire (D_str T_bits K_chk w_chk B_s B_pos : ℕ) (hw : 1 ≤ w_chk)
    (p : Fin ((T_bits + K_chk * w_chk) * (1 + (B_s + B_pos) + 1))) :
    CsVar D_str K_chk w_chk B_pos ⊕
      Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) :=
  let recW := 1 + (B_s + B_pos) + 1
  let bitRecW := 1 + B_s + B_pos + 1
  let chkRecW := 1 + B_s + B_pos + w_chk
  if hA : p.1 < T_bits * recW then
    let pos : Fin T_bits := ⟨p.1 / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm T_bits recW))⟩
    let q : ℕ := p.1 % recW
    Sum.inr ⟨D_str * B_pos + pos.1 * bitRecW + q, by
      have hqlt : q < recW := Nat.mod_lt p.1 (by dsimp only [recW]; omega)
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, bitRecW] at h1 hqlt ⊢; omega⟩
  else
    let off : ℕ := p.1 - T_bits * recW
    have hoff_lt : off < (K_chk * w_chk) * recW := by
      have hp : p.1 < T_bits * recW + (K_chk * w_chk) * recW :=
        lt_of_lt_of_eq p.2 (Nat.add_mul T_bits (K_chk * w_chk) recW)
      dsimp only [off]; omega
    let idx : Fin (K_chk * w_chk) :=
      ⟨off / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm (K_chk * w_chk) recW))⟩
    let q : ℕ := off % recW
    let k : Fin K_chk := ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
    let j : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
    if hq0 : q = 0 then Sum.inl (.vBitAct k j)
    else if hq1 : q < 1 + B_s then
      Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + (q - 1), by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩
    else if hq2 : q < 1 + B_s + B_pos then
      Sum.inl (.vBitOff k j ⟨q - (1 + B_s), by omega⟩)
    else
      Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩

private lemma csExpBitWire_eval (D_str T_bits K_chk w_chk B_s B_pos : ℕ) (_hBs : D_str ≤ 2 ^ B_s)
    (x : Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) → Bool)
    (assign : CsVar D_str K_chk w_chk B_pos → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    let runW := B_pos + B_s
    let bufW := 1 + B_s + B_pos
    let bitRecW := 1 + B_s + B_pos + 1
    (∀ d : Fin D_str, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos ⟨d.1 * runW + b.1, by
          have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_pos => x ⟨d.1 * B_pos + b.1, by
        have h1 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩) ∧
    (∀ (d : Fin D_str) (b : Fin B_s),
        Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos ⟨d.1 * runW + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩) =
        Nat.testBit d.1 b.1) ∧
    (∀ pos : Fin T_bits,
        Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + pos.1 * bufW, by
          have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩) =
        x ⟨D_str * B_pos + pos.1 * bitRecW, by
          have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) ∧
    (∀ (pos : Fin T_bits) (b : Fin B_s),
        Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + pos.1 * bufW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩) =
        x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) ∧
    (∀ pos : Fin T_bits, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + pos.1 * bufW + 1 + B_s + b.1, by
          have h1 := Nat.mul_le_mul_right bufW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
        have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) := by
  intro runW bufW bitRecW
  have hBufPos : 0 < bufW := by dsimp only [bufW]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d; congr 1; funext b; unfold csExpBitWire
    have hRunPos : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have hlt : d.1 * runW + b.1 < D_str * runW := by
      have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega
    have hd : (d.1 * runW + b.1) / runW = d.1 := by
      rw [Nat.mul_comm d.1 runW, Nat.mul_add_div hRunPos, Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + b.1) % runW = b.1 := by
      rw [Nat.mul_comm d.1 runW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    dsimp only [runW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, b.2, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro d b; unfold csExpBitWire
    have hRunPos : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have hlt : d.1 * runW + B_pos + b.1 < D_str * runW := by
      have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega
    have hd : (d.1 * runW + B_pos + b.1) / runW = d.1 := by
      have heq : d.1 * runW + B_pos + b.1 = d.1 * runW + (B_pos + b.1) := by omega
      rw [heq, Nat.mul_comm d.1 runW, Nat.mul_add_div hRunPos,
        Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + B_pos + b.1) % runW = B_pos + b.1 := by
      have heq : d.1 * runW + B_pos + b.1 = d.1 * runW + (B_pos + b.1) := by omega
      rw [heq, Nat.mul_comm d.1 runW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
    dsimp only [runW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, hnot, Nat.add_sub_cancel_left]
    rw [hd]; cases Nat.testBit d.1 b.1 <;> simp [hF, hT]
  · intro pos; unfold csExpBitWire
    have hge : ¬ (D_str * runW + pos.1 * bufW < D_str * runW) := by omega
    have hsub : D_str * runW + pos.1 * bufW - D_str * runW = pos.1 * bufW := by omega
    have hd : (D_str * runW + pos.1 * bufW - D_str * runW) / bufW = pos.1 := by
      rw [hsub, Nat.mul_div_cancel _ hBufPos]
    have hm : (D_str * runW + pos.1 * bufW - D_str * runW) % bufW = 0 := by
      rw [hsub, Nat.mul_mod_left]
    dsimp only [runW, bufW, bitRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd, add_zero])
  · intro pos b; unfold csExpBitWire
    have hge : ¬ (D_str * runW + pos.1 * bufW + 1 + b.1 < D_str * runW) := by omega
    have hsub : D_str * runW + pos.1 * bufW + 1 + b.1 - D_str * runW = pos.1 * bufW + (1 + b.1) := by omega
    have hd : (D_str * runW + pos.1 * bufW + 1 + b.1 - D_str * runW) / bufW = pos.1 := by
      rw [hsub, Nat.mul_comm pos.1 bufW, Nat.mul_add_div hBufPos,
        Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (D_str * runW + pos.1 * bufW + 1 + b.1 - D_str * runW) % bufW = 1 + b.1 := by
      rw [hsub, Nat.mul_comm pos.1 bufW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    dsimp only [runW, bufW, bitRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro pos; congr 1; funext b; unfold csExpBitWire
    have hge : ¬ (D_str * runW + pos.1 * bufW + 1 + B_s + b.1 < D_str * runW) := by omega
    have hsub : D_str * runW + pos.1 * bufW + 1 + B_s + b.1 - D_str * runW = pos.1 * bufW + (1 + B_s + b.1) := by omega
    have hd : (D_str * runW + pos.1 * bufW + 1 + B_s + b.1 - D_str * runW) / bufW = pos.1 := by
      rw [hsub, Nat.mul_comm pos.1 bufW, Nat.mul_add_div hBufPos,
        Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (D_str * runW + pos.1 * bufW + 1 + B_s + b.1 - D_str * runW) % bufW = 1 + B_s + b.1 := by
      rw [hsub, Nat.mul_comm pos.1 bufW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    dsimp only [runW, bufW, bitRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)

private lemma csExpChkWire_eval (D_str T_bits K_chk w_chk B_s B_pos : ℕ)
    (x : Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) → Bool)
    (assign : CsVar D_str K_chk w_chk B_pos → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    let runW := B_pos + (B_s + B_pos)
    let bufW := 1 + (B_s + B_pos) + B_pos
    let bitRecW := 1 + B_s + B_pos + 1
    let chkRecW := 1 + B_s + B_pos + w_chk
    (∀ d : Fin D_str, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos ⟨d.1 * runW + b.1, by
          have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_pos => assign (.vNumChk d b)) ∧
    (∀ (d : Fin D_str) (b : Fin (B_s + B_pos)),
        Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos ⟨d.1 * runW + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega⟩) =
        if hb : b.1 < B_s then Nat.testBit d.1 b.1
        else x ⟨d.1 * B_pos + (b.1 - B_s), by
          have h1 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩) ∧
    (∀ k : Fin K_chk,
        Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + k.1 * bufW, by
          have h1 := Nat.mul_le_mul_right bufW (show k.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩) =
        x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
          have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩) ∧
    (∀ (k : Fin K_chk) (b : Fin (B_s + B_pos)),
        Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + k.1 * bufW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bufW (show k.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩) =
        if hb : b.1 < B_s then
          x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩
        else assign (.vLenChk k ⟨b.1 - B_s, by omega⟩)) ∧
    (∀ k : Fin K_chk, bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos ⟨D_str * runW + k.1 * bufW + 1 + (B_s + B_pos) + b.1, by
          have h1 := Nat.mul_le_mul_right bufW (show k.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [runW, bufW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩) := by
  intro runW bufW bitRecW chkRecW
  have hBufPos : 0 < bufW := by dsimp only [bufW]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d; congr 1; funext b; unfold csExpChkWire
    have hRunPos : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have hlt : d.1 * runW + b.1 < D_str * runW := by
      have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega
    have hd : (d.1 * runW + b.1) / runW = d.1 := by
      rw [Nat.mul_comm d.1 runW, Nat.mul_add_div hRunPos, Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + b.1) % runW = b.1 := by
      rw [Nat.mul_comm d.1 runW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    dsimp only [runW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, b.2, Sum.elim_inl]
    congr 1; exact congrArg (fun d' => CsVar.vNumChk d' b) (Fin.ext hd)
  · intro d b; unfold csExpChkWire
    have hRunPos : 0 < runW := by have := b.2; dsimp only [runW]; omega
    have hlt : d.1 * runW + B_pos + b.1 < D_str * runW := by
      have h1 := Nat.mul_le_mul_right runW (show d.1 + 1 ≤ D_str by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [runW] at h1 ⊢; omega
    have hd : (d.1 * runW + B_pos + b.1) / runW = d.1 := by
      have heq : d.1 * runW + B_pos + b.1 = d.1 * runW + (B_pos + b.1) := by omega
      rw [heq, Nat.mul_comm d.1 runW, Nat.mul_add_div hRunPos, Nat.div_eq_of_lt (by dsimp only [runW]; omega), add_zero]
    have hm : (d.1 * runW + B_pos + b.1) % runW = B_pos + b.1 := by
      have heq : d.1 * runW + B_pos + b.1 = d.1 * runW + (B_pos + b.1) := by omega
      rw [heq, Nat.mul_comm d.1 runW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [runW]; omega)]
    have hnot1 : ¬ (B_pos + b.1 < B_pos) := by omega
    dsimp only [runW] at hlt hd hm ⊢
    by_cases hb : b.1 < B_s
    · have h2 : B_pos + b.1 < B_pos + B_s := by omega
      simp only [hlt, ↓reduceDIte, hm, hnot1, h2, hb, Nat.add_sub_cancel_left]
      rw [hd]; cases Nat.testBit d.1 b.1 <;> simp [hF, hT]
    · have h2 : ¬ (B_pos + b.1 < B_pos + B_s) := by omega
      have hsub : B_pos + b.1 - (B_pos + B_s) = b.1 - B_s := by omega
      simp only [hlt, ↓reduceDIte, hm, hnot1, h2, hb, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro k; unfold csExpChkWire
    have hge : ¬ (D_str * runW + k.1 * bufW < D_str * runW) := by omega
    have hsub : D_str * runW + k.1 * bufW - D_str * runW = k.1 * bufW := by omega
    have hd : (D_str * runW + k.1 * bufW - D_str * runW) / bufW = k.1 := by
      rw [hsub, Nat.mul_div_cancel _ hBufPos]
    have hm : (D_str * runW + k.1 * bufW - D_str * runW) % bufW = 0 := by
      rw [hsub, Nat.mul_mod_left]
    dsimp only [runW, bufW, bitRecW, chkRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro k b; unfold csExpChkWire
    have hge : ¬ (D_str * runW + k.1 * bufW + 1 + b.1 < D_str * runW) := by omega
    have hsub : D_str * runW + k.1 * bufW + 1 + b.1 - D_str * runW = k.1 * bufW + (1 + b.1) := by omega
    have hd : (D_str * runW + k.1 * bufW + 1 + b.1 - D_str * runW) / bufW = k.1 := by
      rw [hsub, Nat.mul_comm k.1 bufW, Nat.mul_add_div hBufPos, Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (D_str * runW + k.1 * bufW + 1 + b.1 - D_str * runW) % bufW = 1 + b.1 := by
      rw [hsub, Nat.mul_comm k.1 bufW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    have hne0 : 1 + b.1 ≠ 0 := by omega
    dsimp only [runW, bufW, bitRecW, chkRecW] at hge hd hm ⊢
    by_cases hb : b.1 < B_s
    · have h1 : 1 + b.1 < 1 + B_s := by omega
      have hsub1 : 1 + b.1 - 1 = b.1 := by omega
      simp only [hge, ↓reduceDIte, hm, hne0, h1, hb, hsub1, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
    · have h1 : ¬ (1 + b.1 < 1 + B_s) := by omega
      have h2 : 1 + b.1 < 1 + B_s + B_pos := by omega
      have hsub2 : 1 + b.1 - (1 + B_s) = b.1 - B_s := by omega
      simp only [hge, ↓reduceDIte, hm, hne0, h1, h2, hb, hsub2, Sum.elim_inl]
      congr 1; exact congrArg (fun k' => CsVar.vLenChk k' ⟨b.1 - B_s, by have := b.2; omega⟩) (Fin.ext hd)
  · intro k; congr 1; funext b; unfold csExpChkWire
    have hge : ¬ (D_str * runW + k.1 * bufW + 1 + (B_s + B_pos) + b.1 < D_str * runW) := by omega
    have hsub : D_str * runW + k.1 * bufW + 1 + (B_s + B_pos) + b.1 - D_str * runW =
        k.1 * bufW + (1 + B_s + B_pos + b.1) := by omega
    have hd : (D_str * runW + k.1 * bufW + 1 + (B_s + B_pos) + b.1 - D_str * runW) / bufW = k.1 := by
      rw [hsub, Nat.mul_comm k.1 bufW, Nat.mul_add_div hBufPos, Nat.div_eq_of_lt (by dsimp only [bufW]; omega), add_zero]
    have hm : (D_str * runW + k.1 * bufW + 1 + (B_s + B_pos) + b.1 - D_str * runW) % bufW =
        1 + B_s + B_pos + b.1 := by
      rw [hsub, Nat.mul_comm k.1 bufW, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [bufW]; omega)]
    have hne0 : 1 + B_s + B_pos + b.1 ≠ 0 := by omega
    have hnot1 : ¬ (1 + B_s + B_pos + b.1 < 1 + B_s) := by omega
    have hnot2 : ¬ (1 + B_s + B_pos + b.1 < 1 + B_s + B_pos) := by omega
    have hsub3 : 1 + B_s + B_pos + b.1 - (1 + B_s + B_pos) = b.1 := by omega
    dsimp only [runW, bufW, bitRecW, chkRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hnot2, hsub3, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])

private lemma csMatchWire_eval (D_str T_bits K_chk w_chk B_s B_pos : ℕ) (hw : 1 ≤ w_chk)
    (x : Fin (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) → Bool)
    (assign : CsVar D_str K_chk w_chk B_pos → Bool) :
    let recW := 1 + (B_s + B_pos) + 1
    let bitRecW := 1 + B_s + B_pos + 1
    let chkRecW := 1 + B_s + B_pos + w_chk
    (∀ pos : Fin T_bits, Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨pos.1 * recW, by
        have h1 := Nat.mul_le_mul_right recW (show pos.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
      x ⟨D_str * B_pos + pos.1 * bitRecW, by
        have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) ∧
    (∀ pos : Fin T_bits, bitsToNat (fun b : Fin (B_s + B_pos) =>
        Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨pos.1 * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show pos.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩)) =
      (bitsToNat fun b : Fin B_s => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) +
      2 ^ B_s * (bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
          have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩)) ∧
    (∀ pos : Fin T_bits,
        Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨pos.1 * recW + 1 + (B_s + B_pos) + 0, by
          have h1 := Nat.mul_le_mul_right recW (show pos.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
      x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
        have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW] at h1 ⊢; omega⟩) ∧
    (∀ idx : Fin (K_chk * w_chk),
        let k : Fin K_chk := ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
        let j : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
        Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨(T_bits + idx.1) * recW, by
          have h1 := Nat.mul_le_mul_right recW (show T_bits + idx.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
        assign (.vBitAct k j)) ∧
    (∀ idx : Fin (K_chk * w_chk),
        let k : Fin K_chk := ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
        let j : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
        bitsToNat (fun b : Fin (B_s + B_pos) =>
          Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨(T_bits + idx.1) * recW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show T_bits + idx.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩)) =
        (bitsToNat fun b : Fin B_s => x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩) +
        2 ^ B_s * (bitsToNat fun b : Fin B_pos => assign (.vBitOff k j b))) ∧
    (∀ idx : Fin (K_chk * w_chk),
        let k : Fin K_chk := ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
        let j : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
        Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw ⟨(T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0, by
          have h1 := Nat.mul_le_mul_right recW (show T_bits + idx.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩) =
        x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
          have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [bitRecW, chkRecW] at h1 ⊢; omega⟩) := by
  intro recW bitRecW chkRecW
  have hRecPos : 0 < recW := by dsimp only [recW]; omega
  have hA_lt : ∀ (pos : Fin T_bits) (q : ℕ), q < recW → pos.1 * recW + q < T_bits * recW := by
    intro pos q hq; have h1 := Nat.mul_le_mul_right recW (show pos.1 + 1 ≤ T_bits by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hA_div : ∀ (pos : Fin T_bits) (q : ℕ), q < recW → (pos.1 * recW + q) / recW = pos.1 := by
    intro pos q hq; rw [Nat.mul_comm pos.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hA_mod : ∀ (pos : Fin T_bits) (q : ℕ), q < recW → (pos.1 * recW + q) % recW = q := by
    intro pos q hq; rw [Nat.mul_comm pos.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have hB_ge : ∀ (idx : Fin (K_chk * w_chk)) (q : ℕ), ¬ ((T_bits + idx.1) * recW + q < T_bits * recW) := by
    intro idx q; rw [Nat.add_mul]; omega
  have hB_div : ∀ (idx : Fin (K_chk * w_chk)) (q : ℕ), q < recW →
      ((T_bits + idx.1) * recW + q - T_bits * recW) / recW = idx.1 := by
    intro idx q hq; have hs : (T_bits + idx.1) * recW + q - T_bits * recW = idx.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hs, Nat.mul_comm idx.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hB_mod : ∀ (idx : Fin (K_chk * w_chk)) (q : ℕ), q < recW →
      ((T_bits + idx.1) * recW + q - T_bits * recW) % recW = q := by
    intro idx q hq; have hs : (T_bits + idx.1) * recW + q - T_bits * recW = idx.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hs, Nat.mul_comm idx.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pos; unfold csMatchWire
    have hlt := hA_lt pos 0 hRecPos; rw [add_zero] at hlt
    have hd := hA_div pos 0 hRecPos; rw [add_zero] at hd
    have hm := hA_mod pos 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW, bitRecW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd, add_zero])
  · intro pos; rw [bitsToNat_concat]; congr 1
    · congr 1; funext b; unfold csMatchWire
      have hlt : pos.1 * recW + 1 + b.1 < T_bits * recW := by have := hA_lt pos (1 + b.1) (by dsimp only [recW]; omega); omega
      have hd : (pos.1 * recW + 1 + b.1) / recW = pos.1 := by have := hA_div pos (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hm : (pos.1 * recW + 1 + b.1) % recW = 1 + b.1 := by have := hA_mod pos (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      dsimp only [recW, bitRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
    · congr 2; funext b; unfold csMatchWire
      have hlt : pos.1 * recW + 1 + (B_s + b.1) < T_bits * recW := by have := hA_lt pos (1 + B_s + b.1) (by dsimp only [recW]; omega); omega
      have hd : (pos.1 * recW + 1 + (B_s + b.1)) / recW = pos.1 := by
        have := hA_div pos (1 + B_s + b.1) (by dsimp only [recW]; omega)
        have heq : pos.1 * recW + 1 + (B_s + b.1) = pos.1 * recW + (1 + B_s + b.1) := by omega
        rw [heq]; exact this
      have hm : (pos.1 * recW + 1 + (B_s + b.1)) % recW = 1 + B_s + b.1 := by
        have := hA_mod pos (1 + B_s + b.1) (by dsimp only [recW]; omega)
        have heq : pos.1 * recW + 1 + (B_s + b.1) = pos.1 * recW + (1 + B_s + b.1) := by omega
        rw [heq]; exact this
      dsimp only [recW, bitRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro pos; unfold csMatchWire
    have hlt : pos.1 * recW + 1 + (B_s + B_pos) + 0 < T_bits * recW := by
      have := hA_lt pos (1 + B_s + B_pos) (by dsimp only [recW]; omega); omega
    have hd : (pos.1 * recW + 1 + (B_s + B_pos) + 0) / recW = pos.1 := by
      have := hA_div pos (1 + B_s + B_pos) (by dsimp only [recW]; omega)
      have heq : pos.1 * recW + 1 + (B_s + B_pos) + 0 = pos.1 * recW + (1 + B_s + B_pos) := by omega
      rw [heq]; exact this
    have hm : (pos.1 * recW + 1 + (B_s + B_pos) + 0) % recW = 1 + B_s + B_pos := by
      have := hA_mod pos (1 + B_s + B_pos) (by dsimp only [recW]; omega)
      have heq : pos.1 * recW + 1 + (B_s + B_pos) + 0 = pos.1 * recW + (1 + B_s + B_pos) := by omega
      rw [heq]; exact this
    dsimp only [recW, bitRecW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro idx k j; unfold csMatchWire
    have hge := hB_ge idx 0; rw [add_zero] at hge
    have hd := hB_div idx 0 hRecPos; rw [add_zero] at hd
    have hm := hB_mod idx 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inl]
    congr 1; congr 1
    · exact Fin.ext (by dsimp only [k]; rw [hd])
    · exact Fin.ext (by dsimp only [j]; rw [hd])
  · intro idx k j; rw [bitsToNat_concat]; congr 1
    · congr 1; funext b; unfold csMatchWire
      have hge : ¬ ((T_bits + idx.1) * recW + 1 + b.1 < T_bits * recW) := by have := hB_ge idx (1 + b.1); omega
      have hd : ((T_bits + idx.1) * recW + 1 + b.1 - T_bits * recW) / recW = idx.1 := by
        have := hB_div idx (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hm : ((T_bits + idx.1) * recW + 1 + b.1 - T_bits * recW) % recW = 1 + b.1 := by
        have := hB_mod idx (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hne0 : 1 + b.1 ≠ 0 := by omega
      have hlt1 : 1 + b.1 < 1 + B_s := by omega
      have hsub : 1 + b.1 - 1 = b.1 := by omega
      dsimp only [recW, bitRecW, chkRecW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hne0, hlt1, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only [k]; rw [hd])
    · congr 2; funext b; unfold csMatchWire
      have hge : ¬ ((T_bits + idx.1) * recW + 1 + (B_s + b.1) < T_bits * recW) := by
        have := hB_ge idx (1 + B_s + b.1); omega
      have hd : ((T_bits + idx.1) * recW + 1 + (B_s + b.1) - T_bits * recW) / recW = idx.1 := by
        have := hB_div idx (1 + B_s + b.1) (by dsimp only [recW]; omega)
        have heq : (T_bits + idx.1) * recW + 1 + (B_s + b.1) = (T_bits + idx.1) * recW + (1 + B_s + b.1) := by omega
        rw [heq]; exact this
      have hm : ((T_bits + idx.1) * recW + 1 + (B_s + b.1) - T_bits * recW) % recW = 1 + B_s + b.1 := by
        have := hB_mod idx (1 + B_s + b.1) (by dsimp only [recW]; omega)
        have heq : (T_bits + idx.1) * recW + 1 + (B_s + b.1) = (T_bits + idx.1) * recW + (1 + B_s + b.1) := by omega
        rw [heq]; exact this
      have hne0 : 1 + B_s + b.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + B_s + b.1 < 1 + B_s) := by omega
      have hlt2 : 1 + B_s + b.1 < 1 + B_s + B_pos := by omega
      have hsub : 1 + B_s + b.1 - (1 + B_s) = b.1 := by omega
      dsimp only [recW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hlt2, Sum.elim_inl]
      congr 1; congr 1
      · exact Fin.ext (by dsimp only [k]; rw [hd])
      · exact Fin.ext (by dsimp only [j]; rw [hd])
      · exact Fin.ext (by dsimp only; omega)
  · intro idx k j; unfold csMatchWire
    have hge : ¬ ((T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0 < T_bits * recW) := by
      have := hB_ge idx (1 + B_s + B_pos); omega
    have hd : ((T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0 - T_bits * recW) / recW = idx.1 := by
      have := hB_div idx (1 + B_s + B_pos) (by dsimp only [recW]; omega)
      have heq : (T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0 = (T_bits + idx.1) * recW + (1 + B_s + B_pos) := by omega
      rw [heq]; exact this
    have hm : ((T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0 - T_bits * recW) % recW = 1 + B_s + B_pos := by
      have := hB_mod idx (1 + B_s + B_pos) (by dsimp only [recW]; omega)
      have heq : (T_bits + idx.1) * recW + 1 + (B_s + B_pos) + 0 = (T_bits + idx.1) * recW + (1 + B_s + B_pos) := by omega
      rw [heq]; exact this
    have hne0 : 1 + B_s + B_pos ≠ 0 := by omega
    have hnot1 : ¬ (1 + B_s + B_pos < 1 + B_s) := by omega
    have hnot2 : ¬ (1 + B_s + B_pos < 1 + B_s + B_pos) := by omega
    dsimp only [recW, bitRecW, chkRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hnot2, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only [k, j]; rw [hd])

private lemma pow_sq_mul_mono {C k₁ k₂ w₁ w₂ m : ℕ} (hk : k₁ ≤ k₂) (hw : w₁ ≤ m * w₂) :
    C * 2 ^ k₁ * (k₁ + 1) ^ 2 * w₁ ≤ m * C * 2 ^ k₂ * (k₂ + 1) ^ 2 * w₂ := by
  have h1 : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk
  have h2 : (k₁ + 1) ^ 2 ≤ (k₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc C * 2 ^ k₁ * (k₁ + 1) ^ 2 * w₁
      ≤ C * 2 ^ k₂ * (k₂ + 1) ^ 2 * (m * w₂) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2) hw
    _ = m * C * 2 ^ k₂ * (k₂ + 1) ^ 2 * w₂ := by ring

private lemma chunkStream_size_arith (C_arith C_bs D_str T_bits K_chk w_chk B_s B_pos
    N_eb_sz N_ec_sz N_mt_sz N_dc_sz N_bm_sz N_add_sz N_le_sz N_sz : ℕ)
    (hw : 1 ≤ w_chk)
    (hEB : N_eb_sz ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ (max 1 (Nat.clog 2 (D_str + T_bits))) *
      (max 1 (Nat.clog 2 (D_str + T_bits)) + 1) ^ 2 *
      (B_pos + B_s + max 1 (Nat.clog 2 (D_str + T_bits)) + 2))
    (hEC : N_ec_sz ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ (max 1 (Nat.clog 2 (D_str + K_chk))) *
      (max 1 (Nat.clog 2 (D_str + K_chk)) + 1) ^ 2 *
      (B_pos + (B_s + B_pos) + max 1 (Nat.clog 2 (D_str + K_chk)) + 2))
    (hMt : N_mt_sz ≤ C_bs * 2 ^ (max 1 (Nat.clog 2 (T_bits + K_chk * w_chk))) *
      (max 1 (Nat.clog 2 (T_bits + K_chk * w_chk)) + 1) ^ 2 *
      ((B_s + B_pos) + 1 + max 1 (Nat.clog 2 (T_bits + K_chk * w_chk)) + 2))
    (hDC : N_dc_sz ≤ (15 * C_arith + 150) * (B_pos + 1) ^ 2)
    (hBM : N_bm_sz ≤ (3 * C_arith + 40) * (B_pos + 1) ^ 2)
    (hAdd : N_add_sz ≤ C_arith * (B_pos + 1))
    (hLe : N_le_sz ≤ C_arith * (B_pos + 1))
    (hN : N_sz ≤
      6 + 6 + 3 * N_eb_sz + 3 * N_ec_sz + 3 * N_mt_sz +
      D_str * (3 * N_dc_sz) + 9 * T_bits + K_chk * (3 * N_bm_sz) +
      K_chk * B_pos * 9 +
      K_chk * w_chk * (3 * N_add_sz) + K_chk * w_chk * (3 * N_le_sz) +
      K_chk * w_chk * 12 + K_chk * w_chk * 9 +
      (2 + D_str * B_pos + 2 * (K_chk * B_pos) + K_chk * w_chk * B_pos + 2 * (K_chk * w_chk)) +
      (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk))) :
    let k_sp := max 1 (Nat.clog 2 (D_str + T_bits + K_chk * w_chk))
    N_sz ≤ (40 * C_bs + 160 * C_arith + 5000) *
      (2 ^ k_sp * (k_sp + 1) ^ 2 * (B_s + B_pos + k_sp + 2) +
        (D_str + K_chk + 1) * (B_pos + 1) ^ 2) := by
  intro k_sp
  let W := B_s + B_pos + k_sp + 2
  have hKle : K_chk ≤ K_chk * w_chk := Nat.le_mul_of_pos_right K_chk hw
  have hTot : D_str + T_bits + K_chk * w_chk ≤ 2 ^ k_sp :=
    le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hk1 : 1 ≤ k_sp := le_max_left 1 _
  have h2k : 2 ≤ 2 ^ k_sp := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk1)
  have hkSq : 1 ≤ (k_sp + 1) ^ 2 := Nat.one_le_pow 2 (k_sp + 1) (by omega)
  have hWge : 3 ≤ W := by dsimp only [W]; omega
  have hkl1 : max 1 (Nat.clog 2 (D_str + T_bits)) ≤ k_sp :=
    max_le_max_left 1 (Nat.clog_mono_right 2 (by omega))
  have hkl2 : max 1 (Nat.clog 2 (D_str + K_chk)) ≤ k_sp :=
    max_le_max_left 1 (Nat.clog_mono_right 2 (by omega))
  have hkl3 : max 1 (Nat.clog 2 (T_bits + K_chk * w_chk)) ≤ k_sp :=
    max_le_max_left 1 (Nat.clog_mono_right 2 (by omega))
  have hBig1 : 3 * N_eb_sz ≤ 3 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by
    have h1 := le_trans hEB (pow_sq_mul_mono (m := 1) (w₂ := W) hkl1 (by dsimp only [W]; omega))
    calc 3 * N_eb_sz ≤ 3 * (1 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W) :=
          Nat.mul_le_mul_left 3 h1
      _ = 3 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by ring
  have hBig2 : 3 * N_ec_sz ≤ 6 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by
    have h1 := le_trans hEC (pow_sq_mul_mono (m := 2) (w₂ := W) hkl2 (by dsimp only [W]; omega))
    calc 3 * N_ec_sz ≤ 3 * (2 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W) :=
          Nat.mul_le_mul_left 3 h1
      _ = 6 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by ring
  have hBig3 : 3 * N_mt_sz ≤ 6 * C_bs * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by
    have h1 := le_trans hMt (pow_sq_mul_mono (m := 2) (w₂ := W) hkl3 (by dsimp only [W]; omega))
    calc 3 * N_mt_sz ≤ 3 * (2 * C_bs * 2 ^ k_sp * (k_sp + 1) ^ 2 * W) := Nat.mul_le_mul_left 3 h1
      _ = 6 * C_bs * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by ring
  have hQuad : D_str * (3 * N_dc_sz) + K_chk * (3 * N_bm_sz) ≤
      (45 * C_arith + 450) * (D_str + K_chk + 1) * (B_pos + 1) ^ 2 := by
    have h1 : D_str * (3 * N_dc_sz) ≤ (45 * C_arith + 450) * D_str * (B_pos + 1) ^ 2 := by
      calc D_str * (3 * N_dc_sz) ≤ D_str * (3 * ((15 * C_arith + 150) * (B_pos + 1) ^ 2)) :=
            Nat.mul_le_mul_left D_str (Nat.mul_le_mul_left 3 hDC)
        _ = (45 * C_arith + 450) * D_str * (B_pos + 1) ^ 2 := by ring
    have h2 : K_chk * (3 * N_bm_sz) ≤ (45 * C_arith + 450) * K_chk * (B_pos + 1) ^ 2 := by
      calc K_chk * (3 * N_bm_sz) ≤ K_chk * (3 * ((3 * C_arith + 40) * (B_pos + 1) ^ 2)) :=
            Nat.mul_le_mul_left K_chk (Nat.mul_le_mul_left 3 hBM)
        _ = K_chk * ((9 * C_arith + 120) * (B_pos + 1) ^ 2) := by ring
        _ ≤ K_chk * ((45 * C_arith + 450) * (B_pos + 1) ^ 2) :=
            Nat.mul_le_mul_left K_chk (Nat.mul_le_mul_right _ (by omega))
        _ = (45 * C_arith + 450) * K_chk * (B_pos + 1) ^ 2 := by ring
    have h3 : (45 * C_arith + 450) * D_str * (B_pos + 1) ^ 2 +
        (45 * C_arith + 450) * K_chk * (B_pos + 1) ^ 2 ≤
        (45 * C_arith + 450) * (D_str + K_chk + 1) * (B_pos + 1) ^ 2 := by
      have : (45 * C_arith + 450) * D_str * (B_pos + 1) ^ 2 +
          (45 * C_arith + 450) * K_chk * (B_pos + 1) ^ 2 =
          (45 * C_arith + 450) * (D_str + K_chk) * (B_pos + 1) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hLin : 6 + 6 + 9 * T_bits + K_chk * B_pos * 9 +
      K_chk * w_chk * (3 * N_add_sz) + K_chk * w_chk * (3 * N_le_sz) +
      K_chk * w_chk * 12 + K_chk * w_chk * 9 +
      (2 + D_str * B_pos + 2 * (K_chk * B_pos) + K_chk * w_chk * B_pos + 2 * (K_chk * w_chk)) +
      (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) ≤
      (6 * C_arith + 100) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by
    have hA : K_chk * w_chk * (3 * N_add_sz) ≤ 3 * C_arith * 2 ^ k_sp * W := by
      have : 3 * N_add_sz ≤ 3 * C_arith * W := by
        calc 3 * N_add_sz ≤ 3 * (C_arith * (B_pos + 1)) := Nat.mul_le_mul_left 3 hAdd
          _ = 3 * C_arith * (B_pos + 1) := by ring
          _ ≤ 3 * C_arith * W := Nat.mul_le_mul_left _ (by dsimp only [W]; omega)
      calc K_chk * w_chk * (3 * N_add_sz) ≤ 2 ^ k_sp * (3 * C_arith * W) := Nat.mul_le_mul (by omega) this
        _ = 3 * C_arith * 2 ^ k_sp * W := by ring
    have hL : K_chk * w_chk * (3 * N_le_sz) ≤ 3 * C_arith * 2 ^ k_sp * W := by
      have : 3 * N_le_sz ≤ 3 * C_arith * W := by
        calc 3 * N_le_sz ≤ 3 * (C_arith * (B_pos + 1)) := Nat.mul_le_mul_left 3 hLe
          _ = 3 * C_arith * (B_pos + 1) := by ring
          _ ≤ 3 * C_arith * W := Nat.mul_le_mul_left _ (by dsimp only [W]; omega)
      calc K_chk * w_chk * (3 * N_le_sz) ≤ 2 ^ k_sp * (3 * C_arith * W) := Nat.mul_le_mul (by omega) this
        _ = 3 * C_arith * 2 ^ k_sp * W := by ring
    have hRest : 6 + 6 + 9 * T_bits + K_chk * B_pos * 9 + K_chk * w_chk * 12 + K_chk * w_chk * 9 +
        (2 + D_str * B_pos + 2 * (K_chk * B_pos) + K_chk * w_chk * B_pos + 2 * (K_chk * w_chk)) +
        (D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) + K_chk * (1 + B_s + B_pos + w_chk)) ≤
        100 * 2 ^ k_sp * W := by
      have ha : (D_str + T_bits + K_chk * w_chk) * W ≤ 2 ^ k_sp * W := Nat.mul_le_mul_right W hTot
      have h1_le : 1 ≤ 2 ^ k_sp * W := le_trans (by omega) (Nat.le_mul_of_pos_left W (by omega))
      have hT_le : T_bits ≤ 2 ^ k_sp * W :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_right W (by omega : T_bits ≤ 2 ^ k_sp))
      have hKW_le : K_chk * w_chk ≤ 2 ^ k_sp * W :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_right W (by omega : K_chk * w_chk ≤ 2 ^ k_sp))
      have hDB : D_str * B_pos ≤ 2 ^ k_sp * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hKB : K_chk * B_pos ≤ 2 ^ k_sp * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hKWB : K_chk * w_chk * B_pos ≤ 2 ^ k_sp * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hTW : T_bits * (1 + B_s + B_pos + 1) ≤ 2 ^ k_sp * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hK1 : K_chk * (1 + B_s + B_pos) ≤ 2 ^ k_sp * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hd : K_chk * (1 + B_s + B_pos + w_chk) = K_chk * (1 + B_s + B_pos) + K_chk * w_chk := by ring
      have hK9 : K_chk * B_pos * 9 = 9 * (K_chk * B_pos) := by ring
      have hKW12 : K_chk * w_chk * 12 = 12 * (K_chk * w_chk) := by ring
      have hKW9 : K_chk * w_chk * 9 = 9 * (K_chk * w_chk) := by ring
      rw [hd, hK9, hKW12, hKW9, Nat.mul_assoc 100 (2 ^ k_sp) W]; omega
    have hBase : (6 * C_arith + 100) * 2 ^ k_sp * W ≤
        (6 * C_arith + 100) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W := by
      calc (6 * C_arith + 100) * 2 ^ k_sp * W
          = (6 * C_arith + 100) * 2 ^ k_sp * 1 * W := by ring
        _ ≤ (6 * C_arith + 100) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W :=
            Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hkSq)
    have hEqA : 3 * C_arith * 2 ^ k_sp * W + 3 * C_arith * 2 ^ k_sp * W + 100 * 2 ^ k_sp * W =
        (6 * C_arith + 100) * 2 ^ k_sp * W := by ring
    omega
  change N_sz ≤ (40 * C_bs + 160 * C_arith + 5000) *
    (2 ^ k_sp * (k_sp + 1) ^ 2 * W + (D_str + K_chk + 1) * (B_pos + 1) ^ 2)
  have hFinal1 : 3 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
      6 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
      6 * C_bs * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
      (6 * C_arith + 100) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W ≤
      (40 * C_bs + 160 * C_arith + 5000) * (2 ^ k_sp * (k_sp + 1) ^ 2 * W) := by
    have : 3 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
        6 * (3 * C_bs + 12 * C_arith + 400) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
        6 * C_bs * 2 ^ k_sp * (k_sp + 1) ^ 2 * W +
        (6 * C_arith + 100) * 2 ^ k_sp * (k_sp + 1) ^ 2 * W =
        (33 * C_bs + 114 * C_arith + 3700) * (2 ^ k_sp * (k_sp + 1) ^ 2 * W) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hFinal2 : (45 * C_arith + 450) * (D_str + K_chk + 1) * (B_pos + 1) ^ 2 ≤
      (40 * C_bs + 160 * C_arith + 5000) * ((D_str + K_chk + 1) * (B_pos + 1) ^ 2) := by
    have : (45 * C_arith + 450) * (D_str + K_chk + 1) * (B_pos + 1) ^ 2 =
        (45 * C_arith + 450) * ((D_str + K_chk + 1) * (B_pos + 1) ^ 2) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hDist : (40 * C_bs + 160 * C_arith + 5000) *
      (2 ^ k_sp * (k_sp + 1) ^ 2 * W + (D_str + K_chk + 1) * (B_pos + 1) ^ 2) =
      (40 * C_bs + 160 * C_arith + 5000) * (2 ^ k_sp * (k_sp + 1) ^ 2 * W) +
      (40 * C_bs + 160 * C_arith + 5000) * ((D_str + K_chk + 1) * (B_pos + 1) ^ 2) := by ring
  rw [hDist]; omega

private lemma cs_bwd_match (D_str T_bits w_chk B_s : ℕ) (hw : 1 ≤ w_chk)
    (len : Fin D_str → ℕ)
    (actBit : Fin T_bits → Bool) (strBit offBit : Fin T_bits → ℕ) (valBit : Fin T_bits → Bool)
    (hStrBitLt : ∀ pos, strBit pos < 2 ^ B_s)
    (actChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → Bool)
    (strChk cidxChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → ℕ)
    (payChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → Fin w_chk → Bool)
    (hStrChkLt : ∀ k, strChk k < 2 ^ B_s)
    (hTotBitsLe : (∑ d : Fin D_str, len d) ≤ T_bits)
    (hBitBufSpec : ∀ pos : Fin T_bits,
      let prefLen (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
      if pos.1 < ∑ d : Fin D_str, len d then
        actBit pos = true ∧
        ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
          strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
      else
        actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false)
    (hChkSpec : ∀ k : Fin ((T_bits + w_chk - 1) / w_chk + D_str),
      let prefLen (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
      let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
      let prefChk (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
      if k.1 < ∑ d : Fin D_str, numChk d then
        actChk k = true ∧
        ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
          strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
          ∀ j : Fin w_chk,
            if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
              ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
            else payChk k j = false
      else
        actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
        ∀ j : Fin w_chk, payChk k j = false) :
    let K_chk := (T_bits + w_chk - 1) / w_chk + D_str
    let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
    let totChk := ∑ d : Fin D_str, numChk d
    let lenOfChk (k : Fin K_chk) : ℕ :=
      if h : k.1 < totChk then len (exists_unique_run_of_lt_tot numChk k.1 h).choose else 0
    let kOf (idx : Fin (K_chk * w_chk)) : Fin K_chk :=
      ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
    let jOf (idx : Fin (K_chk * w_chk)) : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
    let actB (idx : Fin (K_chk * w_chk)) : Bool :=
      actChk (kOf idx) && !decide (lenOfChk (kOf idx) ≤ cidxChk (kOf idx) * w_chk + (jOf idx).1)
    let keyB (idx : Fin (K_chk * w_chk)) : ℕ :=
      strChk (kOf idx) + 2 ^ B_s * (cidxChk (kOf idx) * w_chk + (jOf idx).1)
    (∀ p₁ p₂ : Fin T_bits, actBit p₁ = true → actBit p₂ = true →
        strBit p₁ + 2 ^ B_s * offBit p₁ = strBit p₂ + 2 ^ B_s * offBit p₂ → p₁ = p₂) ∧
    (∀ idx₁ idx₂ : Fin (K_chk * w_chk), actB idx₁ = true → actB idx₂ = true →
        keyB idx₁ = keyB idx₂ → idx₁ = idx₂) ∧
    (∀ pos : Fin T_bits, actBit pos = true →
        ∃ idx : Fin (K_chk * w_chk), actB idx = true ∧
          keyB idx = strBit pos + 2 ^ B_s * offBit pos ∧
          payChk (kOf idx) (jOf idx) = valBit pos) ∧
    (∀ idx : Fin (K_chk * w_chk), actB idx = true →
        ∃ pos : Fin T_bits, actBit pos = true ∧
          strBit pos + 2 ^ B_s * offBit pos = keyB idx ∧
          valBit pos = payChk (kOf idx) (jOf idx)) := by
  intro K_chk numChk totChk lenOfChk kOf jOf actB keyB
  let prefLen (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
  let prefChk (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
  let totBits := ∑ d : Fin D_str, len d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ ha₁ ha₂ hk
    have hlt1 : p₁.1 < totBits := by
      by_contra hge; have hp := hBitBufSpec p₁; rw [if_neg hge] at hp; rw [hp.1] at ha₁; exact Bool.false_ne_true ha₁
    have hlt2 : p₂.1 < totBits := by
      by_contra hge; have hp := hBitBufSpec p₂; rw [if_neg hge] at hp; rw [hp.1] at ha₂; exact Bool.false_ne_true ha₂
    have hp1 := hBitBufSpec p₁; rw [if_pos hlt1] at hp1
    have hp2 := hBitBufSpec p₂; rw [if_pos hlt2] at hp2
    obtain ⟨_, d₁, hd1a, _, hstr1, hoff1⟩ := hp1
    obtain ⟨_, d₂, hd2a, _, hstr2, hoff2⟩ := hp2
    have hpair := div_mod_pair_eq (hStrBitLt p₁) (hStrBitLt p₂) hk
    have hdEq : d₁ = d₂ := Fin.ext (hstr1.symm.trans (hpair.1.trans hstr2))
    subst hdEq
    have : offBit p₁ = offBit p₂ := hpair.2
    exact Fin.ext (by omega)
  · intro idx₁ idx₂ ha₁ ha₂ hk
    let k₁ := kOf idx₁; let j₁ := jOf idx₁; let k₂ := kOf idx₂; let j₂ := jOf idx₂
    have ha1' := (Bool.and_eq_true_iff.mp ha₁).1
    have ha2' := (Bool.and_eq_true_iff.mp ha₂).1
    have hlt1 : k₁.1 < totChk := by
      by_contra hge; have h := hChkSpec k₁; rw [if_neg hge] at h; rw [h.1] at ha1'; exact Bool.false_ne_true ha1'
    have hlt2 : k₂.1 < totChk := by
      by_contra hge; have h := hChkSpec k₂; rw [if_neg hge] at h; rw [h.1] at ha2'; exact Bool.false_ne_true ha2'
    have hc1 := hChkSpec k₁; rw [if_pos hlt1] at hc1
    have hc2 := hChkSpec k₂; rw [if_pos hlt2] at hc2
    obtain ⟨_, d₁, h1a, _, hstr1, hcidx1, _⟩ := hc1
    obtain ⟨_, d₂, h2a, _, hstr2, hcidx2, _⟩ := hc2
    have hpair := div_mod_pair_eq (hStrChkLt k₁) (hStrChkLt k₂) hk
    have hdEq : d₁ = d₂ := Fin.ext (hstr1.symm.trans (hpair.1.trans hstr2))
    subst hdEq
    have hcj := div_mod_pair_eq j₁.2 j₂.2 (show j₁.1 + w_chk * cidxChk k₁ = j₂.1 + w_chk * cidxChk k₂ by
      rw [add_comm j₁.1, mul_comm w_chk, add_comm j₂.1, mul_comm w_chk]; exact hpair.2)
    have hcidxEq : cidxChk k₁ = cidxChk k₂ := hcj.2
    have hkEq : idx₁.1 / w_chk = idx₂.1 / w_chk := by
      dsimp only [k₁, k₂, kOf] at h1a h2a hcidx1 hcidx2 hcidxEq; omega
    have hmulK : w_chk * (idx₁.1 / w_chk) = w_chk * (idx₂.1 / w_chk) := congrArg (w_chk * ·) hkEq
    have hdiv1 := Nat.div_add_mod idx₁.1 w_chk
    have hdiv2 := Nat.div_add_mod idx₂.1 w_chk
    have hjEq : idx₁.1 % w_chk = idx₂.1 % w_chk := hcj.1
    exact Fin.ext (by omega)
  · intro pos hpa
    have hlt : pos.1 < totBits := by
      by_contra hge; have hp := hBitBufSpec pos; rw [if_neg hge] at hp; rw [hp.1] at hpa; exact Bool.false_ne_true hpa
    have hp := hBitBufSpec pos; rw [if_pos hlt] at hp
    obtain ⟨_, d, hd1, hd2, hstrP, hoffP⟩ := hp
    let off := pos.1 - prefLen d
    have hoff_lt : off < len d := by dsimp only [off, prefLen] at hd1 hd2 ⊢; omega
    have hc_lt : off / w_chk < numChk d := by
      have h1 := ((divCeil_spec_iff hw (L := len d) (q := numChk d)).mpr rfl).1
      have h2 := Nat.div_mul_le_self off w_chk
      by_contra hge
      have : numChk d * w_chk ≤ (off / w_chk) * w_chk := Nat.mul_le_mul_right w_chk (by omega)
      omega
    have hk_lt_tot : prefChk d + off / w_chk < totChk :=
      lt_of_lt_of_le (by dsimp only [prefChk]; omega) (prefSum_add_le_tot numChk d)
    have hk_lt : prefChk d + off / w_chk < K_chk :=
      lt_of_lt_of_le hk_lt_tot (totChk_le_K_chk hw len hTotBitsLe)
    let k : Fin K_chk := ⟨prefChk d + off / w_chk, hk_lt⟩
    let j : Fin w_chk := ⟨off % w_chk, Nat.mod_lt off (by omega)⟩
    let idx : Fin (K_chk * w_chk) := ⟨k.1 * w_chk + j.1, by
      have h1' := Nat.mul_le_mul_right w_chk (show k.1 + 1 ≤ K_chk by omega)
      rw [Nat.add_mul, one_mul] at h1'; omega⟩
    have hkIdx : kOf idx = k :=
      Fin.ext (by dsimp only [kOf, idx]; rw [Nat.mul_comm k.1 w_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero])
    have hjIdx : jOf idx = j :=
      Fin.ext (by dsimp only [jOf, idx]; rw [Nat.mul_comm k.1 w_chk, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2])
    have hck := hChkSpec k; rw [if_pos hk_lt_tot] at hck
    obtain ⟨haK, d', hd'1, hd'2, hstrK, hcidxK, hpayK⟩ := hck
    have hkVal : k.1 = prefChk d + off / w_chk := rfl
    have hdEq : d' = d := (exists_unique_run_of_lt_tot numChk k.1 hk_lt_tot).choose_spec.2 d' ⟨hd'1, hd'2⟩
      |>.trans ((exists_unique_run_of_lt_tot numChk k.1 hk_lt_tot).choose_spec.2 d
        ⟨by rw [hkVal]; exact Nat.le_add_right _ _, by rw [hkVal]; exact Nat.add_lt_add_left hc_lt _⟩).symm
    subst hdEq
    have hlenOf : lenOfChk k = len d' := by
      dsimp only [lenOfChk]; rw [dif_pos hk_lt_tot]
      have := (exists_unique_run_of_lt_tot numChk k.1 hk_lt_tot).choose_spec.2 d' ⟨hd'1, hd'2⟩
      rw [← this]
    have hcidxEq0 : cidxChk k = k.1 - prefChk d' := hcidxK
    have hmulOff : cidxChk k * w_chk + j.1 = off := by
      have hdiv := Nat.div_add_mod off w_chk
      have : cidxChk k = off / w_chk := by rw [hcidxEq0, hkVal, Nat.add_sub_cancel_left]
      rw [this, mul_comm]; exact hdiv
    refine ⟨idx, ?_, ?_, ?_⟩
    · dsimp only [actB]; rw [hkIdx, hjIdx, haK, hlenOf, hmulOff, decide_eq_false (Nat.not_le.mpr hoff_lt)]; rfl
    · dsimp only [keyB]; rw [hkIdx, hjIdx, hmulOff, hstrK, hstrP, hoffP]
    · rw [hkIdx, hjIdx]
      have hpj := hpayK j
      have hjlt : (k.1 - prefChk d') * w_chk + j.1 < len d' := by rw [← hcidxEq0, hmulOff]; exact hoff_lt
      rw [dif_pos hjlt] at hpj
      obtain ⟨hpos', heqP⟩ := hpj
      have hposEqVal : prefLen d' + ((k.1 - prefChk d') * w_chk + j.1) = pos.1 := by
        rw [← hcidxEq0, hmulOff]; dsimp only [off, prefLen] at hd1 ⊢; omega
      have hposEq : (⟨prefLen d' + ((k.1 - prefChk d') * w_chk + j.1), hpos'⟩ : Fin T_bits) = pos :=
        Fin.ext hposEqVal
      rw [hposEq] at heqP; exact heqP
  · intro idx hbi
    let k := kOf idx; let j := jOf idx
    obtain ⟨haK, hnotGe⟩ := Bool.and_eq_true_iff.mp hbi
    have hltK : k.1 < totChk := by
      by_contra hge; have hk := hChkSpec k; rw [if_neg hge] at hk; rw [hk.1] at haK; exact Bool.false_ne_true haK
    have hck := hChkSpec k; rw [if_pos hltK] at hck
    obtain ⟨_, d, hd1, hd2, hstrK, hcidxK, hpayK⟩ := hck
    have hlenOf : lenOfChk k = len d := by
      dsimp only [lenOfChk]; rw [dif_pos hltK]
      have := (exists_unique_run_of_lt_tot numChk k.1 hltK).choose_spec.2 d ⟨hd1, hd2⟩
      rw [← this]
    have hjlt : (k.1 - prefChk d) * w_chk + j.1 < len d := by
      rw [hlenOf, hcidxK] at hnotGe
      have : decide (len d ≤ (k.1 - prefChk d) * w_chk + j.1) = false := by
        revert hnotGe; cases decide (len d ≤ (k.1 - prefChk d) * w_chk + j.1) <;> simp
      have := of_decide_eq_false this; omega
    have hpj := hpayK j; rw [dif_pos hjlt] at hpj
    obtain ⟨hpos, heqP⟩ := hpj
    let pos : Fin T_bits := ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
    have hposLtTot : pos.1 < totBits :=
      lt_of_lt_of_le (by dsimp only [pos, prefLen]; omega) (prefSum_add_le_tot len d)
    have hps := hBitBufSpec pos; rw [if_pos hposLtTot] at hps
    obtain ⟨haP, d', hd'1, hd'2, hstrP, hoffP⟩ := hps
    have hdEq : d' = d := (exists_unique_run_of_lt_tot len pos.1 hposLtTot).choose_spec.2 d' ⟨hd'1, hd'2⟩
      |>.trans ((exists_unique_run_of_lt_tot len pos.1 hposLtTot).choose_spec.2 d
        ⟨by dsimp only [pos, prefLen]; omega, by dsimp only [pos, prefLen]; omega⟩).symm
    subst hdEq
    refine ⟨pos, haP, ?_, heqP.symm⟩
    dsimp only [keyB]
    rw [hstrP, hstrK, hoffP, hcidxK]
    congr 1; congr 1
    dsimp only [pos, prefLen, prefChk, numChk]
    omega

private lemma cs_fwd_chkSpec (D_str T_bits w_chk B_s : ℕ)
    (len : Fin D_str → ℕ)
    (actBit : Fin T_bits → Bool) (strBit offBit : Fin T_bits → ℕ) (valBit : Fin T_bits → Bool)
    (hStrBitLt : ∀ pos, strBit pos < 2 ^ B_s)
    (actChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → Bool)
    (strChk cidxChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → ℕ)
    (payChk : Fin ((T_bits + w_chk - 1) / w_chk + D_str) → Fin w_chk → Bool)
    (hStrChkLt : ∀ k, strChk k < 2 ^ B_s)
    (hTotBitsLe : (∑ d : Fin D_str, len d) ≤ T_bits)
    (hBitBufSpec : ∀ pos : Fin T_bits,
      let prefLen (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
      if pos.1 < ∑ d : Fin D_str, len d then
        actBit pos = true ∧
        ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
          strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
      else
        actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false)
    (hChkHdr : ∀ k : Fin ((T_bits + w_chk - 1) / w_chk + D_str),
      let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
      let prefChk (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
      if k.1 < ∑ d : Fin D_str, numChk d then
        actChk k = true ∧
        ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
          strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d
      else
        actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0)
    (hPinPay : ∀ (k : Fin ((T_bits + w_chk - 1) / w_chk + D_str)) (j : Fin w_chk),
      let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
      let lenOfChk (k : Fin ((T_bits + w_chk - 1) / w_chk + D_str)) : ℕ :=
        if h : k.1 < ∑ d : Fin D_str, numChk d then len (exists_unique_run_of_lt_tot numChk k.1 h).choose else 0
      (actChk k && !decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)) = false → payChk k j = false)
    (hBA : ∀ (k : Fin ((T_bits + w_chk - 1) / w_chk + D_str)) (j : Fin w_chk),
      let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
      let lenOfChk (k : Fin ((T_bits + w_chk - 1) / w_chk + D_str)) : ℕ :=
        if h : k.1 < ∑ d : Fin D_str, numChk d then len (exists_unique_run_of_lt_tot numChk k.1 h).choose else 0
      (actChk k && !decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)) = true →
      ∃ pos : Fin T_bits, actBit pos = true ∧
        strBit pos + 2 ^ B_s * offBit pos = strChk k + 2 ^ B_s * (cidxChk k * w_chk + j.1) ∧
        valBit pos = payChk k j) :
    let K_chk := (T_bits + w_chk - 1) / w_chk + D_str
    let prefLen (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
    let numChk (d : Fin D_str) := (len d + w_chk - 1) / w_chk
    let prefChk (d : Fin D_str) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
    let totChk := ∑ d : Fin D_str, numChk d
    ∀ k : Fin K_chk,
      if k.1 < totChk then
        actChk k = true ∧
        ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
          strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
          ∀ j : Fin w_chk,
            if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
              ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
            else payChk k j = false
      else
        actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
        ∀ j : Fin w_chk, payChk k j = false := by
  intro K_chk prefLen numChk prefChk totChk k
  let totBits := ∑ d : Fin D_str, len d
  have hk := hChkHdr k
  by_cases h : k.1 < totChk
  · rw [if_pos h] at hk ⊢
    obtain ⟨ha, d, h1, h2, hstr, hcidx⟩ := hk
    have hcidx' : cidxChk k = k.1 - prefChk d := hcidx
    have hdeq : d = (exists_unique_run_of_lt_tot numChk k.1 h).choose :=
      (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
    refine ⟨ha, d, h1, h2, hstr, hcidx', fun j => ?_⟩
    by_cases hj : (k.1 - prefChk d) * w_chk + j.1 < len d
    · rw [dif_pos hj]
      have hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits :=
        lt_of_lt_of_le (by dsimp only [prefLen]; omega) (le_trans (prefSum_add_le_tot len d) hTotBitsLe)
      refine ⟨hpos, ?_⟩
      have hActT : (actChk k && !decide ((if h' : k.1 < totChk then len (exists_unique_run_of_lt_tot numChk k.1 h').choose else 0) ≤
          cidxChk k * w_chk + j.1)) = true := by
        rw [ha, dif_pos h, ← hdeq, hcidx']; rw [decide_eq_false (by omega)]; rfl
      obtain ⟨pos, hPa, hPk, hPv⟩ := hBA k j hActT
      have hPlt : pos.1 < totBits := by
        have hps := hBitBufSpec pos
        by_contra hge; rw [if_neg hge] at hps; rw [hps.1] at hPa; exact Bool.false_ne_true hPa
      have hps := hBitBufSpec pos; rw [if_pos hPlt] at hps
      obtain ⟨_, d', hd'1, _, hstrP, hoffP⟩ := hps
      have hpair := div_mod_pair_eq (hStrBitLt pos) (hStrChkLt k) hPk
      have hdEq : d' = d := Fin.ext (hstrP.symm.trans (hpair.1.trans hstr))
      subst hdEq
      have hposEq : pos = ⟨prefLen d' + ((k.1 - prefChk d') * w_chk + j.1), hpos⟩ := by
        have h1' : offBit pos = cidxChk k * w_chk + j.1 := hpair.2
        have hd1' : prefLen d' ≤ pos.1 := hd'1
        have hoffP' : offBit pos = pos.1 - prefLen d' := hoffP
        rw [hoffP', hcidx'] at h1'
        exact Fin.ext (by dsimp only; omega)
      subst hposEq; exact hPv.symm
    · rw [dif_neg hj]
      apply hPinPay k j
      change (actChk k && !decide ((if h' : k.1 < totChk then len (exists_unique_run_of_lt_tot numChk k.1 h').choose else 0) ≤
          cidxChk k * w_chk + j.1)) = false
      rw [ha, dif_pos h, ← hdeq, hcidx']; rw [decide_eq_true (by omega)]; rfl
  · rw [if_neg h] at hk ⊢
    obtain ⟨ha, hstr0, hcidx0⟩ := hk
    refine ⟨ha, hstr0, hcidx0, fun j => ?_⟩
    apply hPinPay k j; rw [ha]; rfl

private lemma cs_sub_nets {K : Type} [Field K] (C_arith C_bs : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hMatchB : ∀ N_A N_B lkey v : ℕ,
      let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
      let recW : ℕ := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool :=
          input ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨i.1 * recW + 1 + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool :=
          input ⟨i.1 * recW + 1 + lkey + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool :=
          input ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨(N_A + j.1) * recW + 1 + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool :=
          input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true →
             ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true →
             ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      netVol K matchPairsFun ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2))
    (D_str T_bits w_chk B_s B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hBpos : T_bits + w_chk + D_str < 2 ^ B_pos) :
    let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
    let recW : ℕ := 1 + (B_s + B_pos) + 1
    (∃ N_eb : TensorNet K (D_str * (B_pos + B_s) + T_bits * (1 + B_s + B_pos)),
      N_eb.isTrivalent ∧
      N_eb.eval = (fun input =>
        let rW := B_pos + B_s; let bW := 1 + B_s + B_pos
        let len' (r : Fin D_str) : ℕ := bitsToNat fun b : Fin B_pos => input ⟨r.1 * rW + b.1, by
          have h1 := Nat.mul_le_mul_right rW (show r.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW] at h1 ⊢; omega⟩
        let tag' (r : Fin D_str) (b : Fin B_s) : Bool := input ⟨r.1 * rW + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right rW (show r.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW] at h1 ⊢; omega⟩
        let act' (pos : Fin T_bits) : Bool := input ⟨D_str * rW + pos.1 * bW, by
          have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let tagOut' (pos : Fin T_bits) (b : Fin B_s) : Bool := input ⟨D_str * rW + pos.1 * bW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ T_bits by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let offOut' (pos : Fin T_bits) : ℕ := bitsToNat fun b : Fin B_pos =>
          input ⟨D_str * rW + pos.1 * bW + 1 + B_s + b.1, by
            have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ T_bits by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let pref' (r : Fin D_str) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin D_str => r'.1 < r.1), len' r'
        let tot' : ℕ := ∑ r : Fin D_str, len' r
        if tot' ≤ T_bits ∧
           (∀ pos : Fin T_bits,
             if pos.1 < tot' then
               act' pos = true ∧ ∃ r : Fin D_str, pref' r ≤ pos.1 ∧ pos.1 < pref' r + len' r ∧
                 tagOut' pos = tag' r ∧ offOut' pos = pos.1 - pref' r
             else act' pos = false ∧ (∀ b : Fin B_s, tagOut' pos b = false) ∧ offOut' pos = 0)
        then 1 else 0) ∧
      N_eb.size ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ (max 1 (Nat.clog 2 (D_str + T_bits))) *
        (max 1 (Nat.clog 2 (D_str + T_bits)) + 1) ^ 2 *
        (B_pos + B_s + max 1 (Nat.clog 2 (D_str + T_bits)) + 2)) ∧
    (∃ N_ec : TensorNet K (D_str * (B_pos + (B_s + B_pos)) + K_chk * (1 + (B_s + B_pos) + B_pos)),
      N_ec.isTrivalent ∧
      N_ec.eval = (fun input =>
        let rW := B_pos + (B_s + B_pos); let bW := 1 + (B_s + B_pos) + B_pos
        let len' (r : Fin D_str) : ℕ := bitsToNat fun b : Fin B_pos => input ⟨r.1 * rW + b.1, by
          have h1 := Nat.mul_le_mul_right rW (show r.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW] at h1 ⊢; omega⟩
        let tag' (r : Fin D_str) (b : Fin (B_s + B_pos)) : Bool := input ⟨r.1 * rW + B_pos + b.1, by
          have h1 := Nat.mul_le_mul_right rW (show r.1 + 1 ≤ D_str by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW] at h1 ⊢; omega⟩
        let act' (pos : Fin K_chk) : Bool := input ⟨D_str * rW + pos.1 * bW, by
          have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let tagOut' (pos : Fin K_chk) (b : Fin (B_s + B_pos)) : Bool := input ⟨D_str * rW + pos.1 * bW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ K_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let offOut' (pos : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_pos =>
          input ⟨D_str * rW + pos.1 * bW + 1 + (B_s + B_pos) + b.1, by
            have h1 := Nat.mul_le_mul_right bW (show pos.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rW, bW] at h1 ⊢; omega⟩
        let pref' (r : Fin D_str) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin D_str => r'.1 < r.1), len' r'
        let tot' : ℕ := ∑ r : Fin D_str, len' r
        if tot' ≤ K_chk ∧
           (∀ pos : Fin K_chk,
             if pos.1 < tot' then
               act' pos = true ∧ ∃ r : Fin D_str, pref' r ≤ pos.1 ∧ pos.1 < pref' r + len' r ∧
                 tagOut' pos = tag' r ∧ offOut' pos = pos.1 - pref' r
             else act' pos = false ∧ (∀ b : Fin (B_s + B_pos), tagOut' pos b = false) ∧ offOut' pos = 0)
        then 1 else 0) ∧
      N_ec.size ≤ (3 * C_bs + 12 * C_arith + 400) * 2 ^ (max 1 (Nat.clog 2 (D_str + K_chk))) *
        (max 1 (Nat.clog 2 (D_str + K_chk)) + 1) ^ 2 *
        (B_pos + (B_s + B_pos) + max 1 (Nat.clog 2 (D_str + K_chk)) + 2)) ∧
    (∃ N_mt : TensorNet K ((T_bits + K_chk * w_chk) * recW),
      N_mt.isTrivalent ∧
      N_mt.eval = (fun input =>
        let actA (i : Fin T_bits) : Bool := input ⟨i.1 * recW, by
          have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin T_bits) : ℕ := bitsToNat fun b : Fin (B_s + B_pos) =>
          input ⟨i.1 * recW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin T_bits) (b : Fin 1) : Bool :=
          input ⟨i.1 * recW + 1 + (B_s + B_pos) + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin (K_chk * w_chk)) : Bool := input ⟨(T_bits + j.1) * recW, by
          have h1 := Nat.mul_le_mul_right recW (show T_bits + j.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin (K_chk * w_chk)) : ℕ := bitsToNat fun b : Fin (B_s + B_pos) =>
          input ⟨(T_bits + j.1) * recW + 1 + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show T_bits + j.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin (K_chk * w_chk)) (b : Fin 1) : Bool :=
          input ⟨(T_bits + j.1) * recW + 1 + (B_s + B_pos) + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show T_bits + j.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin T_bits, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin (K_chk * w_chk), actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin T_bits, actA i = true →
             ∃ j : Fin (K_chk * w_chk), actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin (K_chk * w_chk), actB j = true →
             ∃ i : Fin T_bits, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0) ∧
      N_mt.size ≤ C_bs * 2 ^ (max 1 (Nat.clog 2 (T_bits + K_chk * w_chk))) *
        (max 1 (Nat.clog 2 (T_bits + K_chk * w_chk)) + 1) ^ 2 *
        ((B_s + B_pos) + 1 + max 1 (Nat.clog 2 (T_bits + K_chk * w_chk)) + 2)) := by
  intro K_chk recW
  have hT_lt : T_bits < 2 ^ B_pos := by omega
  have hK_lt : K_chk < 2 ^ B_pos := by
    have hdiv : (T_bits + w_chk - 1) / w_chk ≤ T_bits + w_chk - 1 := Nat.div_le_self _ _
    dsimp only [K_chk]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hVol := batcherRunExpand_bound (K := K) C_arith C_bs hAdd hLe hMatchB D_str T_bits B_pos B_s hT_lt
    obtain ⟨N, hT, hE, hS⟩ := netVol_exists_optimal (K := K) _
    exact ⟨N, hT, hE, hS ▸ hVol⟩
  · have hVol := batcherRunExpand_bound (K := K) C_arith C_bs hAdd hLe hMatchB D_str K_chk B_pos (B_s + B_pos) hK_lt
    obtain ⟨N, hT, hE, hS⟩ := netVol_exists_optimal (K := K) _
    exact ⟨N, hT, hE, hS ▸ hVol⟩
  · have hVol := hMatchB T_bits (K_chk * w_chk) (B_s + B_pos) 1
    obtain ⟨N, hT, hE, hS⟩ := netVol_exists_optimal (K := K) _
    exact ⟨N, hT, hE, hS ▸ hVol⟩

private lemma chunkStreamPack_bound {K : Type} [Field K] (C_arith C_bs : ℕ)
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩)
        then 1 else 0
      netVol K addFun ≤ C_arith * (B + 1))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hMatchB : ∀ N_A N_B lkey v : ℕ,
      let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
      let recW : ℕ := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool :=
          input ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨i.1 * recW + 1 + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool :=
          input ⟨i.1 * recW + 1 + lkey + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool :=
          input ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨(N_A + j.1) * recW + 1 + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool :=
          input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true →
             ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true →
             ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      netVol K matchPairsFun ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2))
    (D_str T_bits w_chk B_s B_pos : ℕ)
    (hw : 1 ≤ w_chk) (hBs : D_str ≤ 2 ^ B_s) (hBpos : T_bits + w_chk + D_str < 2 ^ B_pos) :
    let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
    let k_sp : ℕ := max 1 (Nat.clog 2 (D_str + T_bits + K_chk * w_chk))
    let bitRecW : ℕ := 1 + B_s + B_pos + 1
    let chkRecW : ℕ := 1 + B_s + B_pos + w_chk
    let totW : ℕ := D_str * B_pos + T_bits * bitRecW + K_chk * chkRecW
    let chunkStreamPackFun : (Fin totW → Bool) → K := fun input =>
      let len (d : Fin D_str) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨d.1 * B_pos + b.1, by
            have h1 : (d.1 + 1) * B_pos ≤ D_str * B_pos := Nat.mul_le_mul_right B_pos (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW] at h1 ⊢; omega⟩
      let actBit (pos : Fin T_bits) : Bool :=
        input ⟨D_str * B_pos + pos.1 * bitRecW, by
          have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW := Nat.mul_le_mul_right bitRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
      let strBit (pos : Fin T_bits) : ℕ :=
        bitsToNat fun b : Fin B_s =>
          input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
            have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW := Nat.mul_le_mul_right bitRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
      let offBit (pos : Fin T_bits) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
            have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW := Nat.mul_le_mul_right bitRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
      let valBit (pos : Fin T_bits) : Bool :=
        input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
          have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW := Nat.mul_le_mul_right bitRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
      let actChk (k : Fin K_chk) : Bool :=
        input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
          have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW := Nat.mul_le_mul_right chkRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
      let strChk (k : Fin K_chk) : ℕ :=
        bitsToNat fun b : Fin B_s =>
          input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
            have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW := Nat.mul_le_mul_right chkRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
      let cidxChk (k : Fin K_chk) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
            have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW := Nat.mul_le_mul_right chkRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
      let payChk (k : Fin K_chk) (j : Fin w_chk) : Bool :=
        input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
          have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW := Nat.mul_le_mul_right chkRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
      let prefLen (d : Fin D_str) : ℕ :=
        ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
      let totBits : ℕ := ∑ d : Fin D_str, len d
      let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
      let prefChk (d : Fin D_str) : ℕ :=
        ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
      let totChk : ℕ := ∑ d : Fin D_str, numChk d
      if totBits ≤ T_bits ∧
         (∀ pos : Fin T_bits,
           if pos.1 < totBits then
             actBit pos = true ∧
             ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
               strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
           else
             actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
         (∀ k : Fin K_chk,
           if k.1 < totChk then
             actChk k = true ∧
             ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
               strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
               ∀ j : Fin w_chk,
                 if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                   ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                     payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
                 else payChk k j = false
           else
             actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
             ∀ j : Fin w_chk, payChk k j = false)
      then 1 else 0
    netVol K chunkStreamPackFun ≤
      (40 * C_bs + 160 * C_arith + 5000) *
        (2 ^ k_sp * (k_sp + 1) ^ 2 * (B_s + B_pos + k_sp + 2) +
          (D_str + K_chk + 1) * (B_pos + 1) ^ 2) := by
  intro K_chk k_sp bitRecW chkRecW totW chunkStreamPackFun
  have hBpos1 : 1 ≤ B_pos := by
    by_contra h0
    have hB0 : B_pos = 0 := by omega
    have hpow : 2 ^ B_pos = 1 := by rw [hB0]; rfl
    omega
  -- Sub-networks (via `cs_sub_nets` to avoid redundant `isDefEq` overhead)
  obtain ⟨⟨N_eb, hEBT, hEBE, hEBVol⟩, ⟨N_ec, hECT, hECE, hECVol⟩, ⟨N_mt, hMtT, hMtE, hMtVol⟩⟩ :=
    cs_sub_nets (K := K) C_arith C_bs hAdd hLe hMatchB D_str T_bits w_chk B_s B_pos hw hBpos
  let recW : ℕ := 1 + (B_s + B_pos) + 1
  obtain ⟨N_dc, hDCT, hDCE, hDCSz⟩ := divCeilConstNet_exists (K := K) C_arith hAdd hLe B_pos w_chk hw
  obtain ⟨N_bm, hBMT, hBME, hBMSz⟩ := mulConstNet_exists (K := K) C_arith hAdd B_pos w_chk
  let addFunB : (Fin (3 * B_pos) → Bool) → K := fun y =>
    if bitsToNat (fun i : Fin B_pos => y ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B_pos => y ⟨B_pos + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B_pos => y ⟨2 * B_pos + i.1, by omega⟩)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addFunB
  let leFunB : (Fin (2 * B_pos + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_pos, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_pos => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_pos => y ⟨B_pos + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunB
  let arity : CsMod D_str T_bits K_chk w_chk B_pos → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mExpBit => D_str * (B_pos + B_s) + T_bits * (1 + B_s + B_pos)
    | .mExpChk => D_str * (B_pos + (B_s + B_pos)) + K_chk * (1 + (B_s + B_pos) + B_pos)
    | .mMatch => (T_bits + K_chk * w_chk) * recW
    | .mDivCeil _ => 2 * B_pos
    | .mPinVal _ => 2
    | .mBaseMul _ => 2 * B_pos
    | .mBitOff0 _ _ => 2
    | .mBitOffStep _ _ => 3 * B_pos
    | .mGeLen _ _ => 2 * B_pos + 1
    | .mBitAct _ _ => 3
    | .mPinPay _ _ => 2
  let net : ∀ m : CsMod D_str T_bits K_chk w_chk B_pos, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mExpBit => N_eb
    | .mExpChk => N_ec
    | .mMatch => N_mt
    | .mDivCeil _ => N_dc
    | .mPinVal _ => singleVertNet 2 (fun a => if a 0 = false → a 1 = false then 1 else 0)
    | .mBaseMul _ => N_bm
    | .mBitOff0 _ _ => singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
    | .mBitOffStep _ _ => N_add
    | .mGeLen _ _ => N_le
    | .mBitAct _ _ => singleVertNet 3 (fun a => if a 2 = (a 0 && !a 1) then 1 else 0)
    | .mPinPay _ _ => singleVertNet 2 (fun a => if a 0 = false → a 1 = false then 1 else 0)
  let wire : ∀ m : CsMod D_str T_bits K_chk w_chk B_pos,
      Fin (arity m) → CsVar D_str K_chk w_chk B_pos ⊕ Fin totW
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mExpBit => csExpBitWire D_str T_bits K_chk w_chk B_s B_pos
    | .mExpChk => csExpChkWire D_str T_bits K_chk w_chk B_s B_pos
    | .mMatch => csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw
    | .mDivCeil d => fun q =>
        if h1 : q.1 < B_pos then
          Sum.inr ⟨d.1 * B_pos + q.1, by
            have h2 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW] at h2 ⊢; omega⟩
        else Sum.inl (.vNumChk d ⟨q.1 - B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
    | .mPinVal pos => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨D_str * B_pos + pos.1 * bitRecW, by
            have h2 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW, bitRecW] at h2 ⊢; omega⟩
        else
          Sum.inr ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
            have h2 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW, bitRecW] at h2 ⊢; omega⟩
    | .mBaseMul k => fun q =>
        if h1 : q.1 < B_pos then
          Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + q.1, by
            have h2 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW, bitRecW, chkRecW] at h2 ⊢; omega⟩
        else Sum.inl (.vBaseOff k ⟨q.1 - B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
    | .mBitOff0 k b => fun q =>
        if q.1 = 0 then Sum.inl (.vBaseOff k b) else Sum.inl (.vBitOff k ⟨0, by omega⟩ b)
    | .mBitOffStep k j => fun q =>
        if hj : j.1 + 1 < w_chk then
          if h1 : q.1 < B_pos then Sum.inl (.vBitOff k j ⟨q.1, h1⟩)
          else if h2 : q.1 < 2 * B_pos then
            if q.1 - B_pos = 0 then Sum.inl .vTrue else Sum.inl .vFalse
          else Sum.inl (.vBitOff k ⟨j.1 + 1, hj⟩ ⟨q.1 - 2 * B_pos, by have := q.2; dsimp only [arity] at this; omega⟩)
        else Sum.inl .vFalse
    | .mGeLen k j => fun q =>
        if h1 : q.1 < B_pos then Sum.inl (.vLenChk k ⟨q.1, h1⟩)
        else if h2 : q.1 < 2 * B_pos then Sum.inl (.vBitOff k j ⟨q.1 - B_pos, by omega⟩)
        else Sum.inl (.vGeLen k j)
    | .mBitAct k j => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
            have h2 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW, bitRecW, chkRecW] at h2 ⊢; omega⟩
        else if q.1 = 1 then Sum.inl (.vGeLen k j)
        else Sum.inl (.vBitAct k j)
    | .mPinPay k j => fun q =>
        if q.1 = 0 then Sum.inl (.vBitAct k j)
        else
          Sum.inr ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
            have h2 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totW, bitRecW, chkRecW] at h2 ⊢; omega⟩
  have hTriv : ∀ m : CsMod D_str T_bits K_chk w_chk B_pos, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [arity, net] <;>
      first | exact singleVertNet_triv (by omega) _ | exact hEBT | exact hECT | exact hMtT
            | exact hDCT | exact hBMT | exact hAddT | exact hLeT
  obtain ⟨N, hNT, hNE, hNSz⟩ := compileTrivModNet
    (CsVar D_str K_chk w_chk B_pos) (CsMod D_str T_bits K_chk w_chk B_pos) arity net hTriv wire
  have hOneBits : bitsToNat (fun b : Fin B_pos => if b.1 = 0 then true else false) = 1 := by
    have hfun : (fun b : Fin B_pos => if b.1 = 0 then true else false) =
        (fun b : Fin B_pos => Nat.testBit 1 b.1) := by
      funext ⟨bv, _⟩; cases bv with | zero => simp | succ _ => simp [Nat.testBit_succ]
    rw [hfun, bitsToNat_natToBits (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hBpos1))]
  have hEq : N.eval = chunkStreamPackFun := by
    funext x; rw [hNE x]
    let len (d : Fin D_str) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨d.1 * B_pos + b.1, by
      have h1 := Nat.mul_le_mul_right B_pos (show d.1 + 1 ≤ D_str by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW] at h1 ⊢; omega⟩
    let actBit (pos : Fin T_bits) : Bool := x ⟨D_str * B_pos + pos.1 * bitRecW, by
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
    let strBit (pos : Fin T_bits) : ℕ := bitsToNat fun b : Fin B_s => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
    let offBit (pos : Fin T_bits) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
    let valBit (pos : Fin T_bits) : Bool := x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
      have h1 := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
    let actChk (k : Fin K_chk) : Bool := x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
      have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
    let strChk (k : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_s => x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
    let cidxChk (k : Fin K_chk) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
      have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
    let payChk (k : Fin K_chk) (j : Fin w_chk) : Bool :=
      x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
        have h1 := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
    let prefLen (d : Fin D_str) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
    let totBits : ℕ := ∑ d : Fin D_str, len d
    let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
    let prefChk (d : Fin D_str) : ℕ := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
    let totChk : ℕ := ∑ d : Fin D_str, numChk d
    let lenOfChk (k : Fin K_chk) : ℕ :=
      if h : k.1 < totChk then len (exists_unique_run_of_lt_tot numChk k.1 h).choose else 0
    let good : CsVar D_str K_chk w_chk B_pos → Bool
      | .vFalse => false
      | .vTrue => true
      | .vNumChk d b => Nat.testBit (numChk d) b.1
      | .vLenChk k b => Nat.testBit (lenOfChk k) b.1
      | .vBaseOff k b => Nat.testBit (cidxChk k * w_chk) b.1
      | .vBitOff k j b => Nat.testBit (cidxChk k * w_chk + j.1) b.1
      | .vGeLen k j => decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)
      | .vBitAct k j => actChk k && !decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)
    let targetCond : Prop :=
      totBits ≤ T_bits ∧
      (∀ pos : Fin T_bits,
        if pos.1 < totBits then
          actBit pos = true ∧
          ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
            strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
        else
          actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
      (∀ k : Fin K_chk,
        if k.1 < totChk then
          actChk k = true ∧
          ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
            strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
            ∀ j : Fin w_chk,
              if hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                  payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
              else payChk k j = false
        else
          actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
          ∀ j : Fin w_chk, payChk k j = false)
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : CsVar D_str K_chk w_chk B_pos → Bool,
        (∏ m : CsMod D_str T_bits K_chk w_chk B_pos, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then chunkStreamPackFun x else 0 := by
      intro assign
      have h01 : ∀ m : CsMod D_str T_bits K_chk w_chk B_pos,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_eb.eval _ = 0 ∨ _; rw [hEBE]; dsimp only; split_ifs <;> simp
        · change N_ec.eval _ = 0 ∨ _; rw [hECE]; dsimp only; split_ifs <;> simp
        · change N_mt.eval _ = 0 ∨ _; rw [hMtE]; dsimp only; split_ifs <;> simp
        · change N_dc.eval _ = 0 ∨ _; rw [hDCE]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_bm.eval _ = 0 ∨ _; rw [hBME]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_add.eval _ = 0 ∨ _; rw [hAddE]; dsimp only [addFunB]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunB]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : CsMod D_str T_bits K_chk w_chk B_pos,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ targetCond) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          -- DivCeil gives vNumChk = numChk
          have hNumChkVal : ∀ d : Fin D_str,
              bitsToNat (fun b : Fin B_pos => assign (.vNumChk d b)) = numChk d := by
            intro d; have h1 := hall (.mDivCeil d); change N_dc.eval _ = 1 at h1; rw [hDCE, hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mDivCeil d) ⟨b.1, by dsimp only [arity]; omega⟩)) = len d := by
              dsimp only [len]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mDivCeil d) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                bitsToNat (fun b : Fin B_pos => assign (.vNumChk d b)) := by
              congr 1; funext b; dsimp only [wire]
              have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
              simp [hnot]
            rw [ha, hb] at h1
            exact (divCeil_spec_iff hw).mp ⟨h1.2.1, h1.2.2⟩
          have hNumChkEq : ∀ d b, assign (.vNumChk d b) = good (.vNumChk d b) := fun d b => by
            have hv := hNumChkVal d
            have hlt : numChk d < 2 ^ B_pos := hv ▸ bitsToNat_lt _
            exact congrFun (bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)) b
          -- ExpBit gives totBits ≤ T_bits and bit-buffer expansion
          obtain ⟨hEB1, hEB2, hEB3, hEB4, hEB5⟩ := csExpBitWire_eval D_str T_bits K_chk w_chk B_s B_pos hBs x assign hF hT
          have hEB := hall .mExpBit
          change N_eb.eval (fun p => Sum.elim assign x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos p)) = 1 at hEB
          rw [hEBE] at hEB; dsimp only at hEB; rw [hite1] at hEB
          simp only [hEB1] at hEB
          have hTotBitsLe : totBits ≤ T_bits := hEB.1
          have hBitBufSpec : ∀ pos : Fin T_bits,
              if pos.1 < totBits then
                actBit pos = true ∧
                ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
                  strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
              else
                actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false := by
            intro pos; have hp := hEB.2 pos
            by_cases h : pos.1 < totBits
            · rw [if_pos h] at hp ⊢
              obtain ⟨ha, d, h1, h2, ht, ho⟩ := hp
              rw [hEB3 pos] at ha; rw [hEB5 pos] at ho
              have hstr : strBit pos = d.1 := by
                have hbits : (fun b : Fin B_s => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
                    have h1' := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW] at h1' ⊢; omega⟩) =
                    (fun b : Fin B_s => Nat.testBit d.1 b.1) := funext fun b => by
                  have := congrFun ht b; rw [hEB4 pos b, hEB2 d b] at this; exact this
                dsimp only [strBit]; rw [hbits, bitsToNat_natToBits (lt_of_lt_of_le d.2 hBs)]
              exact ⟨ha, d, h1, h2, hstr, ho⟩
            · rw [if_neg h] at hp ⊢
              obtain ⟨ha, ht, ho⟩ := hp
              rw [hEB3 pos] at ha; rw [hEB5 pos] at ho
              have hstr0 : strBit pos = 0 := (bitsToNat_eq_zero_iff _).mpr fun b => by
                have := ht b; rwa [hEB4 pos b] at this
              have hpin := hall (.mPinVal pos); dsimp only [net, wire] at hpin
              rw [singleVertNet_eval, hite1] at hpin
              simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inr] at hpin
              exact ⟨ha, hstr0, ho, hpin ha⟩
          -- ExpChk gives chunk header expansion + vLenChk = lenOfChk
          obtain ⟨hEC1, hEC2, hEC3, hEC4, hEC5⟩ := csExpChkWire_eval D_str T_bits K_chk w_chk B_s B_pos x assign hF hT
          have hEC := hall .mExpChk
          change N_ec.eval (fun p => Sum.elim assign x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos p)) = 1 at hEC
          rw [hECE] at hEC; dsimp only at hEC; rw [hite1] at hEC
          simp only [hEC1, hNumChkVal] at hEC
          have hChkHdr : ∀ k : Fin K_chk,
              (if k.1 < totChk then
                actChk k = true ∧
                ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                  strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                  bitsToNat (fun b : Fin B_pos => assign (.vLenChk k b)) = len d
              else
                actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                bitsToNat (fun b : Fin B_pos => assign (.vLenChk k b)) = 0) := by
            intro k; have hk := hEC.2 k
            by_cases h : k.1 < totChk
            · rw [if_pos h] at hk ⊢
              obtain ⟨ha, d, h1, h2, ht, ho⟩ := hk
              rw [hEC3 k] at ha; rw [hEC5 k] at ho
              have hstr : strChk k = d.1 := by
                have hbits : (fun b : Fin B_s => x ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
                    have h1' := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW, chkRecW] at h1' ⊢; omega⟩) =
                    (fun b : Fin B_s => Nat.testBit d.1 b.1) := funext fun b => by
                  have := congrFun ht ⟨b.1, by omega⟩
                  rw [hEC4 k ⟨b.1, by omega⟩, hEC2 d ⟨b.1, by omega⟩] at this
                  simpa [b.2] using this
                dsimp only [strChk]; rw [hbits, bitsToNat_natToBits (lt_of_lt_of_le d.2 hBs)]
              have hlenK : bitsToNat (fun b : Fin B_pos => assign (.vLenChk k b)) = len d := by
                dsimp only [len]; congr 1; funext b
                have := congrFun ht ⟨B_s + b.1, by omega⟩
                rw [hEC4 k ⟨B_s + b.1, by omega⟩, hEC2 d ⟨B_s + b.1, by omega⟩] at this
                have hnot : ¬ (B_s + b.1 < B_s) := by omega
                simpa [hnot] using this
              exact ⟨ha, d, h1, h2, hstr, ho, hlenK⟩
            · rw [if_neg h] at hk ⊢
              obtain ⟨ha, ht, ho⟩ := hk
              rw [hEC3 k] at ha; rw [hEC5 k] at ho
              have hstr0 : strChk k = 0 := (bitsToNat_eq_zero_iff _).mpr fun b => by
                have := ht ⟨b.1, by omega⟩; rw [hEC4 k ⟨b.1, by omega⟩] at this; simpa [b.2] using this
              have hlen0 : bitsToNat (fun b : Fin B_pos => assign (.vLenChk k b)) = 0 :=
                (bitsToNat_eq_zero_iff _).mpr fun b => by
                  have := ht ⟨B_s + b.1, by omega⟩; rw [hEC4 k ⟨B_s + b.1, by omega⟩] at this
                  have hnot : ¬ (B_s + b.1 < B_s) := by omega
                  simpa [hnot] using this
              exact ⟨ha, hstr0, ho, hlen0⟩
          have hLenChkVal : ∀ k : Fin K_chk,
              bitsToNat (fun b : Fin B_pos => assign (.vLenChk k b)) = lenOfChk k := by
            intro k; have hk := hChkHdr k; dsimp only [lenOfChk]
            by_cases h : k.1 < totChk
            · rw [if_pos h] at hk; rw [dif_pos h]
              obtain ⟨_, d, h1, h2, _, _, hl⟩ := hk
              have hdeq : d = (exists_unique_run_of_lt_tot numChk k.1 h).choose :=
                (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
              rw [← hdeq]; exact hl
            · rw [if_neg h] at hk; rw [dif_neg h]; exact hk.2.2.2
          have hLenChkEq : ∀ k b, assign (.vLenChk k b) = good (.vLenChk k b) := fun k b => by
            have hv := hLenChkVal k
            have hlt : lenOfChk k < 2 ^ B_pos := hv ▸ bitsToNat_lt _
            exact congrFun (bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)) b
          -- BaseOff and BitOff
          have hBaseVal : ∀ k : Fin K_chk,
              bitsToNat (fun b : Fin B_pos => assign (.vBaseOff k b)) = cidxChk k * w_chk := by
            intro k; have h1 := hall (.mBaseMul k); change N_bm.eval _ = 1 at h1; rw [hBME, hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mBaseMul k) ⟨b.1, by dsimp only [arity]; omega⟩)) = cidxChk k := by
              dsimp only [cidxChk]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mBaseMul k) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                bitsToNat (fun b : Fin B_pos => assign (.vBaseOff k b)) := by
              congr 1; funext b; dsimp only [wire]
              have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
              simp [hnot]
            rw [ha, hb] at h1; exact h1.symm
          have hBaseEq : ∀ k b, assign (.vBaseOff k b) = good (.vBaseOff k b) := fun k b => by
            have hv := hBaseVal k
            have hlt : cidxChk k * w_chk < 2 ^ B_pos := hv ▸ bitsToNat_lt _
            exact congrFun (bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)) b
          have hBitOffVal : ∀ (k : Fin K_chk) (j : Fin w_chk),
              bitsToNat (fun b : Fin B_pos => assign (.vBitOff k j b)) = cidxChk k * w_chk + j.1 := by
            intro k ⟨jv, hjv⟩
            induction jv with
            | zero =>
              rw [add_zero, ← hBaseVal k]; congr 1; funext b
              have h1 := hall (.mBitOff0 k b); dsimp only [net, wire] at h1
              rw [singleVertNet_eval, hite1] at h1
              simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl] at h1
              exact h1.symm
            | succ m ih =>
              have h1 := hall (.mBitOffStep k ⟨m, by omega⟩); change N_add.eval _ = 1 at h1
              rw [hAddE] at h1; dsimp only [addFunB] at h1; rw [hite1] at h1
              have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mBitOffStep k ⟨m, by omega⟩) ⟨b.1, by dsimp only [arity]; omega⟩)) =
                  cidxChk k * w_chk + m := by
                rw [← ih (by omega)]; congr 1; funext b; dsimp only [wire]; simp [hjv, b.2]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mBitOffStep k ⟨m, by omega⟩) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 1 := by
                rw [← hOneBits]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [hjv, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left]
                split_ifs <;> simp [hF, hT]
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim assign x (wire (.mBitOffStep k ⟨m, by omega⟩) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  bitsToNat (fun b : Fin B_pos => assign (.vBitOff k ⟨m + 1, hjv⟩ b)) := by
                congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
                have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                simp [hjv, h1', h2']
              rw [ha, hb, hc] at h1
              exact h1.symm.trans (Nat.add_assoc _ _ _)
          have hBitOffEq : ∀ k j b, assign (.vBitOff k j b) = good (.vBitOff k j b) := fun k j b => by
            have hv := hBitOffVal k j
            have hlt : cidxChk k * w_chk + j.1 < 2 ^ B_pos := hv ▸ bitsToNat_lt _
            exact congrFun (bitsToNat_injective (hv.trans (bitsToNat_natToBits hlt).symm)) b
          have hGeLenEq : ∀ k j, assign (.vGeLen k j) = good (.vGeLen k j) := fun k j => by
            have h1 := hall (.mGeLen k j); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunB] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mGeLen k j) ⟨b.1, by dsimp only [arity]; omega⟩)) = lenOfChk k := by
              rw [← hLenChkVal k]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim assign x (wire (.mGeLen k j) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                cidxChk k * w_chk + j.1 := by
              rw [← hBitOffVal k j]; congr 1; funext b; dsimp only [wire]
              have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
              have h2' : B_pos + b.1 < 2 * B_pos := by omega
              simp [h1', h2']
            have hc : Sum.elim assign x (wire (.mGeLen k j) ⟨2 * B_pos, by dsimp only [arity]; omega⟩) =
                assign (.vGeLen k j) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1']
            rw [ha, hb, hc] at h1; exact h1
          have hBitActEq : ∀ k j, assign (.vBitAct k j) = good (.vBitAct k j) := fun k j => by
            have h1 := hall (.mBitAct k j); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, hGeLenEq] at h1
            exact h1
          have hAss : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vNumChk d b => exact hNumChkEq d b
            | vLenChk k b => exact hLenChkEq k b
            | vBaseOff k b => exact hBaseEq k b
            | vBitOff k j b => exact hBitOffEq k j b
            | vGeLen k j => exact hGeLenEq k j
            | vBitAct k j => exact hBitActEq k j
          -- Match gives payChk = valBit
          obtain ⟨hMA_a, hMA_k, hMA_v, hMB_a, hMB_k, hMB_v⟩ :=
            csMatchWire_eval D_str T_bits K_chk w_chk B_s B_pos hw x assign
          have hMt := hall .mMatch
          change N_mt.eval (fun p => Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw p)) = 1 at hMt
          rw [hMtE] at hMt; dsimp only [recW] at hMt; rw [hite1] at hMt
          obtain ⟨_, _, _, hBA_raw⟩ := hMt
          have hChkSpec : ∀ k : Fin K_chk,
              if k.1 < totChk then
                actChk k = true ∧
                ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                  strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                  ∀ j : Fin w_chk,
                    if hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                      ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                        payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
                    else payChk k j = false
              else
                actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                ∀ j : Fin w_chk, payChk k j = false := by
            have hHdr' : ∀ k : Fin K_chk,
                if k.1 < totChk then
                  actChk k = true ∧ ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                    strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d
                else actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 := fun k => by
              have hk := hChkHdr k; by_cases h : k.1 < totChk
              · rw [if_pos h] at hk ⊢; obtain ⟨ha, d, h1, h2, hstr, hcidx, _⟩ := hk; exact ⟨ha, d, h1, h2, hstr, hcidx⟩
              · rw [if_neg h] at hk ⊢; exact ⟨hk.1, hk.2.1, hk.2.2.1⟩
            have hPin' : ∀ (k : Fin K_chk) (j : Fin w_chk),
                (actChk k && !decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)) = false → payChk k j = false := fun k j hF' => by
              have hpin := hall (.mPinPay k j); dsimp only [net, wire] at hpin
              rw [singleVertNet_eval, hite1] at hpin
              simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
                Sum.elim_inr, hBitActEq k j] at hpin
              exact hpin hF'
            have hBA' : ∀ (k : Fin K_chk) (j : Fin w_chk),
                (actChk k && !decide (lenOfChk k ≤ cidxChk k * w_chk + j.1)) = true →
                ∃ pos : Fin T_bits, actBit pos = true ∧
                  strBit pos + 2 ^ B_s * offBit pos = strChk k + 2 ^ B_s * (cidxChk k * w_chk + j.1) ∧
                  valBit pos = payChk k j := fun k j hActT => by
              let idx : Fin (K_chk * w_chk) := ⟨k.1 * w_chk + j.1, by
                have h1' := Nat.mul_le_mul_right w_chk (show k.1 + 1 ≤ K_chk by omega)
                rw [Nat.add_mul, one_mul] at h1'; omega⟩
              have hkIdx : (⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩ : Fin K_chk) = k :=
                Fin.ext (by dsimp only [idx]; rw [Nat.mul_comm k.1 w_chk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero])
              have hjIdx : (⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩ : Fin w_chk) = j :=
                Fin.ext (by dsimp only [idx]; rw [Nat.mul_comm k.1 w_chk, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2])
              have hBact : Sum.elim assign x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw
                  ⟨(T_bits + idx.1) * (1 + (B_s + B_pos) + 1), by
                    have h1' := Nat.mul_le_mul_right (1 + (B_s + B_pos) + 1)
                      (show T_bits + idx.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
                    rw [Nat.add_mul, one_mul] at h1'; omega⟩) = true := by
                rw [hMB_a idx, hkIdx, hjIdx, hBitActEq k j]; exact hActT
              obtain ⟨pos, hPa, hPk, hPv⟩ := hBA_raw idx hBact
              rw [hMA_a pos] at hPa; rw [hMA_k pos, hMB_k idx] at hPk
              have hvalK : idx.1 / w_chk = k.1 := congrArg Fin.val hkIdx
              have hvalJ : idx.1 % w_chk = j.1 := congrArg Fin.val hjIdx
              have hPk' : strBit pos + 2 ^ B_s * offBit pos = strChk k + 2 ^ B_s * (cidxChk k * w_chk + j.1) := by
                have hLHS : strBit pos + 2 ^ B_s * offBit pos =
                    (bitsToNat fun b : Fin B_s => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
                      have h1' := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
                      rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW] at h1' ⊢; omega⟩) +
                    2 ^ B_s * (bitsToNat fun b : Fin B_pos => x ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
                      have h1' := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
                      rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW] at h1' ⊢; omega⟩) := rfl
                have hRHS : (bitsToNat fun b : Fin B_s =>
                      x ⟨D_str * B_pos + T_bits * bitRecW + (idx.1 / w_chk) * chkRecW + 1 + b.1, by
                        have h1' := Nat.mul_le_mul_right chkRecW (show idx.1 / w_chk + 1 ≤ K_chk by
                          have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk)); omega)
                        rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW, chkRecW] at h1' ⊢; omega⟩) +
                    2 ^ B_s * (bitsToNat fun b : Fin B_pos => assign (.vBitOff
                      ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
                      ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩ b)) =
                    strChk k + 2 ^ B_s * (cidxChk k * w_chk + j.1) := by
                  congr 1
                  · dsimp only [strChk]; congr 1; funext b; congr 1; exact Fin.ext (by dsimp only; rw [hvalK])
                  · congr 1; rw [← hBitOffVal k j]; congr 1; funext b
                    have h1k : (⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩ : Fin K_chk) = k := hkIdx
                    have h1j : (⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩ : Fin w_chk) = j := hjIdx
                    change assign (.vBitOff _ _ b) = assign (.vBitOff k j b); rw [h1k, h1j]
                exact hLHS.trans (hPk.trans hRHS)
              have hv0 := congrFun hPv 0
              have hv0' : valBit pos =
                  x ⟨D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) +
                    (idx.1 / w_chk) * (1 + B_s + B_pos + w_chk) + 1 + B_s + B_pos + idx.1 % w_chk, by
                      have h1' := Nat.mul_le_mul_right (1 + B_s + B_pos + w_chk) (show idx.1 / w_chk + 1 ≤ K_chk by
                        have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk)); omega)
                      have h2' := Nat.mod_lt idx.1 (by omega : 0 < w_chk)
                      rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW, chkRecW] at h1' ⊢; omega⟩ :=
                (hMA_v pos).symm.trans (hv0.trans (hMB_v idx))
              have hRHSv : x ⟨D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) +
                  (idx.1 / w_chk) * (1 + B_s + B_pos + w_chk) + 1 + B_s + B_pos + idx.1 % w_chk, by
                    have h1' := Nat.mul_le_mul_right (1 + B_s + B_pos + w_chk) (show idx.1 / w_chk + 1 ≤ K_chk by
                      have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk)); omega)
                    have h2' := Nat.mod_lt idx.1 (by omega : 0 < w_chk)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW, chkRecW] at h1' ⊢; omega⟩ =
                  payChk k j := by
                dsimp only [payChk]; congr 1; exact Fin.ext (by dsimp only [bitRecW, chkRecW]; rw [hvalK, hvalJ])
              exact ⟨pos, hPa, hPk', hv0'.trans hRHSv⟩
            exact cs_fwd_chkSpec D_str T_bits w_chk B_s len actBit strBit offBit valBit
              (fun _ => bitsToNat_lt _) actChk strChk cidxChk payChk (fun _ => bitsToNat_lt _)
              hTotBitsLe hBitBufSpec hHdr' hPin' hBA'
          exact ⟨hAss, hTotBitsLe, hBitBufSpec, hChkSpec⟩
        · rintro ⟨rfl, hTotBitsLe, hBitBufSpec, hChkSpec⟩ m
          have hLenLeT : ∀ d : Fin D_str, len d ≤ T_bits := fun d =>
            le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)) hTotBitsLe
          have hNumChkLt : ∀ d : Fin D_str, numChk d < 2 ^ B_pos := fun d => by
            have := Nat.div_le_self (len d + w_chk - 1) w_chk
            have := hLenLeT d; dsimp only [numChk]; omega
          have hNumChkBits : ∀ d : Fin D_str,
              bitsToNat (fun b : Fin B_pos => good (.vNumChk d b)) = numChk d :=
            fun d => bitsToNat_natToBits (hNumChkLt d)
          have hLenOfLt : ∀ k : Fin K_chk, lenOfChk k < 2 ^ B_pos := fun k => by
            dsimp only [lenOfChk]; split_ifs with h
            · have := hLenLeT (exists_unique_run_of_lt_tot numChk k.1 h).choose; omega
            · exact Nat.two_pow_pos B_pos
          have hLenOfBits : ∀ k : Fin K_chk,
              bitsToNat (fun b : Fin B_pos => good (.vLenChk k b)) = lenOfChk k :=
            fun k => bitsToNat_natToBits (hLenOfLt k)
          have hCidxBound : ∀ k : Fin K_chk, cidxChk k * w_chk + w_chk ≤ T_bits + w_chk := fun k => by
            have hk := hChkSpec k
            by_cases h : k.1 < totChk
            · rw [if_pos h] at hk
              obtain ⟨_, d, h1, h2, _, hcidx, _⟩ := hk
              have hle : (cidxChk k + 1) * w_chk ≤ numChk d * w_chk :=
                Nat.mul_le_mul_right w_chk (by omega)
              have hmul : numChk d * w_chk < len d + w_chk := ((divCeil_spec_iff hw).mpr rfl).2
              have := hLenLeT d; rw [Nat.add_mul, one_mul] at hle; omega
            · rw [if_neg h] at hk; rw [hk.2.2.1]; omega
          have hBaseBits : ∀ k : Fin K_chk,
              bitsToNat (fun b : Fin B_pos => good (.vBaseOff k b)) = cidxChk k * w_chk := fun k =>
            bitsToNat_natToBits (by have := hCidxBound k; omega)
          have hBitOffBits : ∀ (k : Fin K_chk) (j : Fin w_chk),
              bitsToNat (fun b : Fin B_pos => good (.vBitOff k j b)) = cidxChk k * w_chk + j.1 := fun k j =>
            bitsToNat_natToBits (by have := hCidxBound k; omega)
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mExpBit =>
            obtain ⟨hEB1, hEB2, hEB3, hEB4, hEB5⟩ := csExpBitWire_eval D_str T_bits K_chk w_chk B_s B_pos hBs x good rfl rfl
            change N_eb.eval (fun p => Sum.elim good x (csExpBitWire D_str T_bits K_chk w_chk B_s B_pos p)) = 1
            rw [hEBE]; dsimp only; rw [hite1]
            simp only [hEB1]
            refine ⟨hTotBitsLe, fun pos => ?_⟩
            have hp := hBitBufSpec pos
            by_cases h : pos.1 < totBits
            · rw [if_pos h] at hp ⊢
              obtain ⟨ha, d, h1, h2, hstr, hoff⟩ := hp
              refine ⟨by rw [hEB3 pos]; exact ha, d, h1, h2, funext fun b => ?_, by rw [hEB5 pos]; exact hoff⟩
              rw [hEB4 pos b, hEB2 d b, ← hstr]; dsimp only [strBit, bitRecW]
              exact (bitsToNat_testBit (fun b' : Fin B_s => x ⟨D_str * B_pos + pos.1 * (1 + B_s + B_pos + 1) + 1 + b'.1, by
                have h1' := Nat.mul_le_mul_right bitRecW (show pos.1 + 1 ≤ T_bits by omega)
                rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW] at h1' ⊢; omega⟩) b).symm
            · rw [if_neg h] at hp ⊢
              obtain ⟨ha, hstr0, hoff0, _⟩ := hp
              refine ⟨by rw [hEB3 pos]; exact ha, fun b => ?_, by rw [hEB5 pos]; exact hoff0⟩
              rw [hEB4 pos b]; exact (bitsToNat_eq_zero_iff _).mp hstr0 b
          | mExpChk =>
            obtain ⟨hEC1, hEC2, hEC3, hEC4, hEC5⟩ := csExpChkWire_eval D_str T_bits K_chk w_chk B_s B_pos x good rfl rfl
            change N_ec.eval (fun p => Sum.elim good x (csExpChkWire D_str T_bits K_chk w_chk B_s B_pos p)) = 1
            rw [hECE]; dsimp only; rw [hite1]
            simp only [hEC1, hNumChkBits]
            refine ⟨totChk_le_K_chk hw len hTotBitsLe, fun k => ?_⟩
            have hk := hChkSpec k
            by_cases h : k.1 < totChk
            · rw [if_pos h] at hk ⊢
              obtain ⟨ha, d, h1, h2, hstr, hcidx, _⟩ := hk
              have hdeq : d = (exists_unique_run_of_lt_tot numChk k.1 h).choose :=
                (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
              refine ⟨by rw [hEC3 k]; exact ha, d, h1, h2, funext fun b => ?_, by rw [hEC5 k]; exact hcidx⟩
              rw [hEC4 k b, hEC2 d b]
              by_cases hb : b.1 < B_s
              · rw [dif_pos hb, dif_pos hb, ← hstr]; dsimp only [strChk, bitRecW, chkRecW]
                exact (bitsToNat_testBit (fun b' : Fin B_s => x ⟨D_str * B_pos + T_bits * (1 + B_s + B_pos + 1) +
                  k.1 * (1 + B_s + B_pos + w_chk) + 1 + b'.1, by
                  have h1' := Nat.mul_le_mul_right chkRecW (show k.1 + 1 ≤ K_chk by omega)
                  rw [Nat.add_mul, one_mul] at h1'; dsimp only [totW, bitRecW, chkRecW] at h1' ⊢; omega⟩) ⟨b.1, hb⟩).symm
              · rw [dif_neg hb, dif_neg hb]; dsimp only [good, lenOfChk]; rw [dif_pos h, ← hdeq]
                exact bitsToNat_testBit _ ⟨b.1 - B_s, by omega⟩
            · rw [if_neg h] at hk ⊢
              obtain ⟨ha, hstr0, hcidx0, _⟩ := hk
              refine ⟨by rw [hEC3 k]; exact ha, fun b => ?_, by rw [hEC5 k]; exact hcidx0⟩
              rw [hEC4 k b]
              by_cases hb : b.1 < B_s
              · rw [dif_pos hb]; exact (bitsToNat_eq_zero_iff _).mp hstr0 ⟨b.1, hb⟩
              · rw [dif_neg hb]; dsimp only [good, lenOfChk]; rw [dif_neg h]; simp
          | mDivCeil d =>
            change N_dc.eval _ = 1; rw [hDCE, hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mDivCeil d) ⟨b.1, by dsimp only [arity]; omega⟩)) = len d := by
              dsimp only [len]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mDivCeil d) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = numChk d := by
              rw [← hNumChkBits d]; congr 1; funext b; dsimp only [wire]
              have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
              simp [hnot]
            rw [ha, hb]
            have hspec := (divCeil_spec_iff hw (L := len d) (q := numChk d)).mpr rfl
            have := hLenLeT d
            exact ⟨by omega, hspec.1, hspec.2⟩
          | mPinVal pos =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inr]
            intro haF
            change actBit pos = false at haF
            have hge : ¬ (pos.1 < totBits) := by
              intro hlt; have hp := hBitBufSpec pos; rw [if_pos hlt] at hp; rw [hp.1] at haF; exact Bool.false_ne_true haF.symm
            have hp := hBitBufSpec pos; rw [if_neg hge] at hp; exact hp.2.2.2
          | mBaseMul k =>
            change N_bm.eval _ = 1; rw [hBME, hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mBaseMul k) ⟨b.1, by dsimp only [arity]; omega⟩)) = cidxChk k := by
              dsimp only [cidxChk]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mBaseMul k) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = cidxChk k * w_chk := by
              rw [← hBaseBits k]; congr 1; funext b; dsimp only [wire]
              have hnot : ¬ (B_pos + b.1 < B_pos) := by omega
              simp [hnot]
            rw [ha, hb]
          | mBitOff0 k b =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, good, add_zero]
          | mBitOffStep k j =>
            change N_add.eval _ = 1; rw [hAddE]; dsimp only [addFunB]; rw [hite1]
            by_cases hj : j.1 + 1 < w_chk
            · have ha : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mBitOffStep k j) ⟨b.1, by dsimp only [arity]; omega⟩)) = cidxChk k * w_chk + j.1 := by
                rw [← hBitOffBits k j]; congr 1; funext b; dsimp only [wire]; simp [hj, b.2]
              have hb : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mBitOffStep k j) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) = 1 := by
                rw [← hOneBits]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
                have h2' : B_pos + b.1 < 2 * B_pos := by omega
                simp only [hj, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left]; split_ifs <;> rfl
              have hc : bitsToNat (fun b : Fin B_pos =>
                  Sum.elim good x (wire (.mBitOffStep k j) ⟨2 * B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                  cidxChk k * w_chk + (j.1 + 1) := by
                rw [← hBitOffBits k ⟨j.1 + 1, hj⟩]; congr 1; funext b; dsimp only [wire]
                have h1' : ¬ (2 * B_pos + b.1 < B_pos) := by omega
                have h2' : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
                simp [hj, h1', h2']
              rw [ha, hb, hc]; omega
            · have hz : ∀ f : Fin B_pos → Bool, (∀ b, f b = false) → bitsToNat f = 0 :=
                fun f hf => (bitsToNat_eq_zero_iff f).mpr hf
              rw [hz _ (fun b => by dsimp only [wire]; simp [hj, good]),
                  hz _ (fun b => by dsimp only [wire]; simp [hj, good]),
                  hz _ (fun b => by dsimp only [wire]; simp [hj, good])]
          | mGeLen k j =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunB]; rw [hite1]
            have ha : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mGeLen k j) ⟨b.1, by dsimp only [arity]; omega⟩)) = lenOfChk k := by
              rw [← hLenOfBits k]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_pos =>
                Sum.elim good x (wire (.mGeLen k j) ⟨B_pos + b.1, by dsimp only [arity]; omega⟩)) =
                cidxChk k * w_chk + j.1 := by
              rw [← hBitOffBits k j]; congr 1; funext b; dsimp only [wire]
              have h1' : ¬ (B_pos + b.1 < B_pos) := by omega
              have h2' : B_pos + b.1 < 2 * B_pos := by omega
              simp [h1', h2']
            have hc : Sum.elim good x (wire (.mGeLen k j) ⟨2 * B_pos, by dsimp only [arity]; omega⟩) =
                decide (lenOfChk k ≤ cidxChk k * w_chk + j.1) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_pos < B_pos) := by omega
              simp [h1', good]
            rw [ha, hb, hc]
          | mBitAct k j => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mPinPay k j =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, good]
            intro hActF
            have hk := hChkSpec k
            by_cases h : k.1 < totChk
            · rw [if_pos h] at hk
              obtain ⟨ha, d, h1, h2, _, hcidx, hpay⟩ := hk
              have hdeq : d = (exists_unique_run_of_lt_tot numChk k.1 h).choose :=
                (exists_unique_run_of_lt_tot numChk k.1 h).choose_spec.2 d ⟨h1, h2⟩
              have hlenOf : lenOfChk k = len d := by dsimp only [lenOfChk]; rw [dif_pos h, ← hdeq]
              rw [ha, hlenOf, hcidx] at hActF
              have hge : ¬ ((k.1 - prefChk d) * w_chk + j.1 < len d) := by
                have : decide (len d ≤ (k.1 - prefChk d) * w_chk + j.1) = true := by
                  revert hActF; cases decide (len d ≤ (k.1 - prefChk d) * w_chk + j.1) <;> simp
                have := of_decide_eq_true this; omega
              have hpj := hpay j; rw [dif_neg hge] at hpj; exact hpj
            · rw [if_neg h] at hk; exact hk.2.2.2 j
          | mMatch =>
            obtain ⟨hMA_a, hMA_k, hMA_v, hMB_a, hMB_k, hMB_v⟩ :=
              csMatchWire_eval D_str T_bits K_chk w_chk B_s B_pos hw x good
            change N_mt.eval (fun p => Sum.elim good x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw p)) = 1
            rw [hMtE]; dsimp only [recW]; rw [hite1]
            obtain ⟨hInjA, hInjB, hFwdM, hBwdM⟩ :=
              cs_bwd_match D_str T_bits w_chk B_s hw len actBit strBit offBit valBit
                (fun _ => bitsToNat_lt _) actChk strChk cidxChk payChk (fun _ => bitsToNat_lt _)
                hTotBitsLe hBitBufSpec hChkSpec
            let kOf (idx : Fin (K_chk * w_chk)) : Fin K_chk :=
              ⟨idx.1 / w_chk, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm K_chk w_chk))⟩
            let jOf (idx : Fin (K_chk * w_chk)) : Fin w_chk := ⟨idx.1 % w_chk, Nat.mod_lt idx.1 (by omega)⟩
            have hKB_eq : ∀ idx : Fin (K_chk * w_chk),
                bitsToNat (fun b : Fin (B_s + B_pos) =>
                  Sum.elim good x (csMatchWire D_str T_bits K_chk w_chk B_s B_pos hw
                    ⟨(T_bits + idx.1) * (1 + (B_s + B_pos) + 1) + 1 + b.1, by
                      have h1' := Nat.mul_le_mul_right (1 + (B_s + B_pos) + 1)
                        (show T_bits + idx.1 + 1 ≤ T_bits + K_chk * w_chk by omega)
                      rw [Nat.add_mul, one_mul] at h1'; omega⟩)) =
                strChk (kOf idx) + 2 ^ B_s * (cidxChk (kOf idx) * w_chk + (jOf idx).1) := fun idx => by
              rw [hMB_k idx]
              change strChk (kOf idx) + 2 ^ B_s * bitsToNat (fun b => good (.vBitOff (kOf idx) (jOf idx) b)) = _
              rw [hBitOffBits (kOf idx) (jOf idx)]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p₁ p₂ ha₁ ha₂ hk
              rw [hMA_a p₁] at ha₁; rw [hMA_a p₂] at ha₂; rw [hMA_k p₁, hMA_k p₂] at hk
              exact hInjA p₁ p₂ ha₁ ha₂ hk
            · intro idx₁ idx₂ ha₁ ha₂ hk
              rw [hMB_a idx₁] at ha₁; rw [hMB_a idx₂] at ha₂; rw [hKB_eq idx₁, hKB_eq idx₂] at hk
              exact hInjB idx₁ idx₂ ha₁ ha₂ hk
            · intro pos hpa
              rw [hMA_a pos] at hpa
              obtain ⟨idx, hba, hbk, hbv⟩ := hFwdM pos hpa
              refine ⟨idx, by rw [hMB_a idx]; exact hba, by rw [hKB_eq idx, hMA_k pos]; exact hbk, funext fun b => ?_⟩
              have hb0 : b = 0 := Fin.ext (by omega); subst hb0
              exact (hMB_v idx).trans (hbv.trans (hMA_v pos).symm)
            · intro idx hbi
              rw [hMB_a idx] at hbi
              obtain ⟨pos, hpa, hpk, hpv⟩ := hBwdM idx hbi
              refine ⟨pos, by rw [hMA_a pos]; exact hpa, by rw [hMA_k pos, hKB_eq idx]; exact hpk, funext fun b => ?_⟩
              have hb0 : b = 0 := Fin.ext (by omega); subst hb0
              exact (hMA_v pos).trans (hpv.trans (hMB_v idx).symm)
      have hTargetEq : chunkStreamPackFun x = if targetCond then 1 else 0 := rfl
      rw [hTargetEq]
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : targetCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  -- Size bound
  have hS1 := le_trans (netVol_le_of_exists N hNT hEq) hNSz
  have hModSum : (∑ m : CsMod D_str T_bits K_chk w_chk B_pos, 3 * (net m).size) =
      6 + 6 + 3 * N_eb.size + 3 * N_ec.size + 3 * N_mt.size +
      D_str * (3 * N_dc.size) + 9 * T_bits + K_chk * (3 * N_bm.size) +
      K_chk * B_pos * 9 +
      K_chk * w_chk * (3 * N_add.size) + K_chk * w_chk * (3 * N_le.size) +
      K_chk * w_chk * 12 + K_chk * w_chk * 9 := by
    rw [sum_csMod (fun m => 3 * (net m).size)]
    have s1 : (∑ d : Fin D_str, 3 * (net (.mDivCeil d)).size) = D_str * (3 * N_dc.size) := by
      have : ∀ d : Fin D_str, 3 * (net (.mDivCeil d)).size = 3 * N_dc.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s2 : (∑ p : Fin T_bits, 3 * (net (.mPinVal p)).size) = 9 * T_bits := by
      have : ∀ p : Fin T_bits, 3 * (net (.mPinVal p)).size = 9 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s3 : (∑ k : Fin K_chk, 3 * (net (.mBaseMul k)).size) = K_chk * (3 * N_bm.size) := by
      have : ∀ k : Fin K_chk, 3 * (net (.mBaseMul k)).size = 3 * N_bm.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s4 : (∑ kb : Fin K_chk × Fin B_pos, 3 * (net (.mBitOff0 kb.1 kb.2)).size) = K_chk * B_pos * 9 := by
      have : ∀ kb : Fin K_chk × Fin B_pos, 3 * (net (.mBitOff0 kb.1 kb.2)).size = 9 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have s5 : (∑ kj : Fin K_chk × Fin w_chk, 3 * (net (.mBitOffStep kj.1 kj.2)).size) =
        K_chk * w_chk * (3 * N_add.size) := by
      have : ∀ kj : Fin K_chk × Fin w_chk, 3 * (net (.mBitOffStep kj.1 kj.2)).size = 3 * N_add.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have s6 : (∑ kj : Fin K_chk × Fin w_chk, 3 * (net (.mGeLen kj.1 kj.2)).size) =
        K_chk * w_chk * (3 * N_le.size) := by
      have : ∀ kj : Fin K_chk × Fin w_chk, 3 * (net (.mGeLen kj.1 kj.2)).size = 3 * N_le.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have s7 : (∑ kj : Fin K_chk × Fin w_chk, 3 * (net (.mBitAct kj.1 kj.2)).size) = K_chk * w_chk * 12 := by
      have : ∀ kj : Fin K_chk × Fin w_chk, 3 * (net (.mBitAct kj.1 kj.2)).size = 12 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have s8 : (∑ kj : Fin K_chk × Fin w_chk, 3 * (net (.mPinPay kj.1 kj.2)).size) = K_chk * w_chk * 9 := by
      have : ∀ kj : Fin K_chk × Fin w_chk, 3 * (net (.mPinPay kj.1 kj.2)).size = 9 := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have sF : 3 * (net .mFalse).size = 6 := rfl
    have sT : 3 * (net .mTrue).size = 6 := rfl
    have sEB : 3 * (net .mExpBit).size = 3 * N_eb.size := rfl
    have sEC : 3 * (net .mExpChk).size = 3 * N_ec.size := rfl
    have sM : 3 * (net .mMatch).size = 3 * N_mt.size := rfl
    rw [sF, sT, sEB, sEC, sM, s1, s2, s3, s4, s5, s6, s7, s8]
  exact chunkStream_size_arith C_arith C_bs D_str T_bits K_chk w_chk B_s B_pos
    N_eb.size N_ec.size N_mt.size N_dc.size N_bm.size N_add.size N_le.size
    (netVol K chunkStreamPackFun) hw
    hEBVol hECVol hMtVol
    hDCSz hBMSz (by rw [hAddSz]; exact hAdd B_pos) (by rw [hLeSz]; exact hLe B_pos)
    (le_trans hS1 (by rw [hModSum, card_csVar]))

/-! ## Section 4: Part 3 — Canonical Per-Kind Dyadic Seat Assignment -/

private def seatOffFn (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap : ℕ) (r : Fin K_seat) : ℕ :=
  ∑ r' ∈ Finset.univ.filter (fun r' : Fin K_seat => r'.1 < r.1), cap / u_seat r'

private lemma seatOffFn_lt (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap : ℕ)
    (r : Fin K_seat) (i : Fin (cap / u_seat r)) :
    seatOffFn K_seat u_seat cap r + i.1 < ∑ r' : Fin K_seat, cap / u_seat r' := by
  have h1 := prefSum_add_le_tot (fun r' : Fin K_seat => cap / u_seat r') r
  have hi : i.1 < cap / u_seat r := i.2
  dsimp only [seatOffFn]; omega

private lemma seatOffFn_mono (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap : ℕ)
    {r₁ r₂ : Fin K_seat} (hlt : r₁.1 < r₂.1) :
    seatOffFn K_seat u_seat cap r₁ + cap / u_seat r₁ ≤ seatOffFn K_seat u_seat cap r₂ :=
  prefSum_mono (fun r' : Fin K_seat => cap / u_seat r') hlt

private def seatIdxEquiv (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap : ℕ) :
    (Σ r : Fin K_seat, Fin (cap / u_seat r)) ≃ Fin (∑ r : Fin K_seat, cap / u_seat r) :=
  Equiv.ofBijective
    (fun q => ⟨seatOffFn K_seat u_seat cap q.1 + q.2.1, seatOffFn_lt K_seat u_seat cap q.1 q.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
      have hv : seatOffFn K_seat u_seat cap r₁ + i₁.1 = seatOffFn K_seat u_seat cap r₂ + i₂.1 :=
        congrArg Fin.val heq
      have hre : r₁ = r₂ := by
        rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hgt
        · have hm := seatOffFn_mono K_seat u_seat cap hlt; have := i₁.2; omega
        · exact Fin.ext heq'
        · have hm := seatOffFn_mono K_seat u_seat cap hgt; have := i₂.2; omega
      subst hre
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv))),
      by simp⟩)

private lemma canonicalSeatAssign_exists_unique (K_seat : ℕ) (u_seat : Fin K_seat → ℕ)
    (hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r) (cap T_cells : ℕ)
    (actC : Fin T_cells → Bool) (vIdC kindC degC : Fin T_cells → ℕ)
    (hKindLt : ∀ c : Fin T_cells, actC c = true → kindC c < K_seat)
    (hInjV : ∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true → vIdC c₁ = vIdC c₂ → c₁ = c₂)
    (hCap : (∑ c : Fin T_cells,
      if h : actC c = true ∧ kindC c < K_seat then u_seat ⟨kindC c, h.2⟩ else 0) ≤ cap) :
    let capR (r : Fin K_seat) : ℕ := cap / u_seat r
    ∃! data :
        (∀ r : Fin K_seat, Fin (capR r) → Bool) ×
        (∀ r : Fin K_seat, Fin (capR r) → ℕ) ×
        (∀ r : Fin K_seat, Fin (capR r) → ℕ),
      let actS := data.1
      let vIdS := data.2.1
      let degS := data.2.2
      (∀ (r : Fin K_seat) (i : Fin (capR r)),
        actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
      (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
        actS r ⟨i.1 + 1, hi⟩ = true →
          actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
      (∀ c : Fin T_cells, actC c = true →
        ∃ (r : Fin K_seat) (i : Fin (capR r)),
          actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
      (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
        ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
          vIdC c = vIdS r i ∧ degC c = degS r i) := by
  intro capR
  let cellSet (r : Fin K_seat) : Finset (Fin T_cells) :=
    Finset.univ.filter fun c : Fin T_cells => actC c = true ∧ kindC c = r.1
  let vIdSet (r : Fin K_seat) : Finset ℕ := (cellSet r).image vIdC
  have hCardEq : ∀ r : Fin K_seat, (vIdSet r).card = (cellSet r).card := fun r =>
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h =>
      hInjV c₁ c₂ (Finset.mem_filter.mp hc₁).2.1 (Finset.mem_filter.mp hc₂).2.1 h
  have hCardLe : ∀ r : Fin K_seat, (vIdSet r).card ≤ capR r := fun r => by
    rw [hCardEq r]; dsimp only [capR]
    rw [Nat.le_div_iff_mul_le (hPos r)]
    calc (cellSet r).card * u_seat r
        = ∑ _c ∈ cellSet r, u_seat r := by simp
      _ = ∑ c ∈ cellSet r,
            (if h : actC c = true ∧ kindC c < K_seat then u_seat ⟨kindC c, h.2⟩ else 0) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          obtain ⟨ha, hk⟩ := (Finset.mem_filter.mp hc).2
          have hlt : kindC c < K_seat := hk ▸ r.2
          rw [dif_pos ⟨ha, hlt⟩]; congr 1; exact Fin.ext hk.symm
      _ ≤ ∑ c : Fin T_cells,
            (if h : actC c = true ∧ kindC c < K_seat then u_seat ⟨kindC c, h.2⟩ else 0) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ cap := hCap
  let emb (r : Fin K_seat) : Fin (vIdSet r).card ↪o ℕ := (vIdSet r).orderEmbOfFin rfl
  have hCellOf : ∀ (r : Fin K_seat) (k : Fin (vIdSet r).card),
      ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧ vIdC c = emb r k := fun r k => by
    have hmem : emb r k ∈ vIdSet r := Finset.orderEmbOfFin_mem (vIdSet r) rfl k
    obtain ⟨c, hc, hvc⟩ := Finset.mem_image.mp hmem
    obtain ⟨ha, hk⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨c, ha, hk, hvc⟩
  let act0 (r : Fin K_seat) (i : Fin (capR r)) : Bool := decide (i.1 < (vIdSet r).card)
  let vId0 (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
    if hi : i.1 < (vIdSet r).card then emb r ⟨i.1, hi⟩ else 0
  let deg0 (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
    if hi : i.1 < (vIdSet r).card then degC (hCellOf r ⟨i.1, hi⟩).choose else 0
  refine ⟨(act0, vId0, deg0), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r i hi
    have hge : ¬ (i.1 < (vIdSet r).card) := of_decide_eq_false hi
    exact ⟨by dsimp only [vId0]; rw [dif_neg hge], by dsimp only [deg0]; rw [dif_neg hge]⟩
  · intro r i hi ha'
    have hlt' : i.1 + 1 < (vIdSet r).card := of_decide_eq_true ha'
    have hlt : i.1 < (vIdSet r).card := by omega
    refine ⟨decide_eq_true hlt, ?_⟩
    dsimp only [vId0]; rw [dif_pos hlt, dif_pos hlt']
    exact (emb r).strictMono (by show i.1 < i.1 + 1; omega)
  · intro c hac
    let r : Fin K_seat := ⟨kindC c, hKindLt c hac⟩
    have hmem : vIdC c ∈ Set.range (emb r) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    let i : Fin (capR r) := ⟨k.1, lt_of_lt_of_le k.2 (hCardLe r)⟩
    refine ⟨r, i, by simp [act0, i, k.2], rfl, ?_, ?_⟩
    · dsimp only [vId0, i]; rw [dif_pos k.2]; exact hk
    · dsimp only [deg0, i]; rw [dif_pos k.2]
      have hsp := (hCellOf r k).choose_spec
      have hceq : (hCellOf r k).choose = c := hInjV _ c hsp.1 hac (hsp.2.2.trans hk)
      rw [hceq]
  · intro r i hi
    have hlt : i.1 < (vIdSet r).card := of_decide_eq_true hi
    have hsp := (hCellOf r ⟨i.1, hlt⟩).choose_spec
    refine ⟨(hCellOf r ⟨i.1, hlt⟩).choose, hsp.1, hsp.2.1, ?_, ?_⟩
    · dsimp only [vId0]; rw [dif_pos hlt]; exact hsp.2.2
    · dsimp only [deg0]; rw [dif_pos hlt]
  · rintro ⟨act1, vId1, deg1⟩ ⟨hZero, hMono, hFwd, hBwd⟩
    dsimp only at hZero hMono hFwd hBwd
    have hPrefix : ∀ (r : Fin K_seat) (i₁ i₂ : Fin (capR r)), i₁ < i₂ →
        act1 r i₂ = true → act1 r i₁ = true ∧ vId1 r i₁ < vId1 r i₂ := by
      intro r i₁ i₂ hlt h2
      cases i₂ with | mk v₂ hv₂ =>
      induction v₂ with
      | zero => exact absurd hlt (by simp [Fin.lt_def])
      | succ m ih =>
        obtain ⟨hm, hpm⟩ := hMono r ⟨m, by omega⟩ hv₂ h2
        by_cases he : i₁.1 = m
        · have hi : i₁ = ⟨m, by omega⟩ := Fin.ext he; rw [hi]; exact ⟨hm, hpm⟩
        · have hlt' : i₁ < ⟨m, by omega⟩ := by simp only [Fin.lt_def] at hlt ⊢; omega
          obtain ⟨h1, hp1⟩ := ih (by omega) hlt' hm
          exact ⟨h1, lt_trans hp1 hpm⟩
    have hSetEq : ∀ r : Fin K_seat,
        (Finset.univ.filter fun i : Fin (capR r) => act1 r i = true).image (vId1 r) = vIdSet r := by
      intro r; ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, vIdSet, cellSet]
      constructor
      · rintro ⟨i, hai, rfl⟩
        obtain ⟨c, hac, hkc, hvc, _⟩ := hBwd r i hai
        exact ⟨c, ⟨hac, hkc⟩, hvc⟩
      · rintro ⟨c, ⟨hac, hkc⟩, rfl⟩
        obtain ⟨r', i, hai, hr', hvi, _⟩ := hFwd c hac
        have hreq : r' = r := Fin.ext (hr'.trans hkc)
        subst hreq; exact ⟨i, hai, hvi⟩
    have hActCard : ∀ r : Fin K_seat,
        (Finset.univ.filter fun i : Fin (capR r) => act1 r i = true).card = (vIdSet r).card := fun r => by
      rw [← hSetEq r, Finset.card_image_of_injOn]
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_trichotomy i₁ i₂ with hlt | heq' | hgt
      · exact absurd heq (ne_of_lt (hPrefix r i₁ i₂ hlt h2).2)
      · exact heq'
      · exact absurd heq.symm (ne_of_lt (hPrefix r i₂ i₁ hgt h1).2)
    have hActEq : act1 = act0 := funext fun r => funext fun i => by
      have hiff : act1 r i = true ↔ i.1 < (vIdSet r).card := by
        constructor
        · intro ha
          have hsub : (Finset.univ.filter fun i' : Fin (capR r) => i'.1 ≤ i.1) ⊆
              Finset.univ.filter fun i' : Fin (capR r) => act1 r i' = true := fun i' hi' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
            by_cases he : i' = i
            · exact he ▸ ha
            · exact (hPrefix r i' i (lt_of_le_of_ne hi' he) ha).1
          have hc := Finset.card_le_card hsub
          have hL : (Finset.univ.filter fun i' : Fin (capR r) => i'.1 ≤ i.1).card = i.1 + 1 := by
            have hfs : Finset.univ.filter (fun i' : Fin (capR r) => i'.1 ≤ i.1) =
                Finset.attachFin (Finset.range (i.1 + 1)) (fun a ha => by
                  have := Finset.mem_range.mp ha; omega) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                Finset.mem_range]; exact Nat.lt_succ_iff.symm
            rw [hfs, Finset.card_attachFin, Finset.card_range]
          rw [hL, hActCard r] at hc; omega
        · intro hlt; by_contra hnot
          have hsub : (Finset.univ.filter fun i' : Fin (capR r) => act1 r i' = true) ⊆
              Finset.univ.filter fun i' : Fin (capR r) => i'.1 < i.1 := fun i' hi' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
            by_contra hge; have hge' : i.1 ≤ i'.1 := Nat.le_of_not_lt hge
            by_cases he : i = i'
            · exact hnot (he ▸ hi')
            · exact hnot (hPrefix r i i' (lt_of_le_of_ne hge' he) hi').1
          have hc := Finset.card_le_card hsub
          have hR : (Finset.univ.filter fun i' : Fin (capR r) => i'.1 < i.1).card = i.1 := by
            have hfs : Finset.univ.filter (fun i' : Fin (capR r) => i'.1 < i.1) =
                Finset.attachFin (Finset.range i.1) (fun a ha => lt_trans (Finset.mem_range.mp ha) i.2) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                Finset.mem_range]
            rw [hfs, Finset.card_attachFin, Finset.card_range]
          rw [hActCard r, hR] at hc; omega
      rw [Bool.eq_iff_iff]; simpa [act0] using hiff
    have hVIdEq : vId1 = vId0 := funext fun r => funext fun i => by
      by_cases hlt : i.1 < (vIdSet r).card
      · have hai : act1 r i = true := by rw [hActEq]; exact decide_eq_true hlt
        let f : Fin (vIdSet r).card ↪o ℕ :=
          OrderEmbedding.ofStrictMono
            (fun k : Fin (vIdSet r).card => vId1 r ⟨k.1, lt_of_lt_of_le k.2 (hCardLe r)⟩)
            (fun k₁ k₂ h => (hPrefix r ⟨k₁.1, _⟩ ⟨k₂.1, _⟩ h (by rw [hActEq]; exact decide_eq_true k₂.2)).2)
        have hrange : Set.range f = (vIdSet r : Set ℕ) := by
          ext v; simp only [Set.mem_range, Finset.mem_coe, ← hSetEq r, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, lt_of_lt_of_le k.2 (hCardLe r)⟩, by rw [hActEq]; exact decide_eq_true k.2, rfl⟩
          · rintro ⟨j, haj, rfl⟩
            have hjlt : j.1 < (vIdSet r).card := by rw [hActEq] at haj; exact of_decide_eq_true haj
            exact ⟨⟨j.1, hjlt⟩, rfl⟩
        have hfeq : f = emb r :=
          Finset.orderEmbOfFin_unique' rfl (fun k => by
            have : f k ∈ Set.range f := ⟨k, rfl⟩; rwa [hrange] at this)
        have hval := congrArg (fun g : Fin (vIdSet r).card ↪o ℕ => g ⟨i.1, hlt⟩) hfeq
        dsimp only [vId0]; rw [dif_pos hlt]; exact hval
      · have hai : act1 r i = false := by rw [hActEq]; exact decide_eq_false hlt
        dsimp only [vId0]; rw [dif_neg hlt]; exact (hZero r i hai).1
    have hDegEq : deg1 = deg0 := funext fun r => funext fun i => by
      by_cases hlt : i.1 < (vIdSet r).card
      · have hai : act1 r i = true := by rw [hActEq]; exact decide_eq_true hlt
        obtain ⟨c, hac, _, hvc, hdc⟩ := hBwd r i hai
        have hsp := (hCellOf r ⟨i.1, hlt⟩).choose_spec
        have hveq : vId1 r i = emb r ⟨i.1, hlt⟩ := by rw [hVIdEq]; dsimp only [vId0]; rw [dif_pos hlt]
        have hceq : c = (hCellOf r ⟨i.1, hlt⟩).choose := hInjV c _ hac hsp.1 (hvc.trans (hveq.trans hsp.2.2.symm))
        dsimp only [deg0]; rw [dif_pos hlt, ← hceq]; exact hdc.symm
      · have hai : act1 r i = false := by rw [hActEq]; exact decide_eq_false hlt
        dsimp only [deg0]; rw [dif_neg hlt]; exact (hZero r i hai).2
    simp only [Prod.mk.injEq]; exact ⟨hActEq, hVIdEq, hDegEq⟩

private inductive SaVar (T_cells : ℕ) : Type
  | vFalse
  | vTrue
  | vKindOk (c : Fin T_cells)
  deriving DecidableEq

private def saVarEquiv (T_cells : ℕ) : SaVar T_cells ≃ Unit ⊕ Unit ⊕ Fin T_cells where
  toFun | .vFalse => Sum.inl () | .vTrue => Sum.inr (Sum.inl ()) | .vKindOk c => Sum.inr (Sum.inr c)
  invFun | Sum.inl () => .vFalse | Sum.inr (Sum.inl ()) => .vTrue | Sum.inr (Sum.inr c) => .vKindOk c
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | c <;> rfl

private instance instFintypeSaVar (T_cells : ℕ) : Fintype (SaVar T_cells) :=
  Fintype.ofEquiv _ (saVarEquiv T_cells).symm

private inductive SaMod (K_seat T_cells S_cap : ℕ) : Type
  | mFalse
  | mTrue
  | mMatch
  | mKindLe (c : Fin T_cells)
  | mKindChk (c : Fin T_cells)
  | mPrefInc (r : Fin K_seat)
  | mZeroV (s : Fin S_cap)
  | mZeroD (s : Fin S_cap)
  deriving DecidableEq

private def saModEquiv (K_seat T_cells S_cap : ℕ) :
    SaMod K_seat T_cells S_cap ≃
      (Unit ⊕ Unit ⊕ Unit) ⊕ (Fin T_cells ⊕ Fin T_cells) ⊕ Fin K_seat ⊕ (Fin S_cap ⊕ Fin S_cap) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr ()))
    | .mKindLe c => Sum.inr (Sum.inl (Sum.inl c))
    | .mKindChk c => Sum.inr (Sum.inl (Sum.inr c))
    | .mPrefInc r => Sum.inr (Sum.inr (Sum.inl r))
    | .mZeroV s => Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
    | .mZeroD s => Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr ())) => .mMatch
    | Sum.inr (Sum.inl (Sum.inl c)) => .mKindLe c
    | Sum.inr (Sum.inl (Sum.inr c)) => .mKindChk c
    | Sum.inr (Sum.inr (Sum.inl r)) => .mPrefInc r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => .mZeroV s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr s))) => .mZeroD s
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩) | (c | c) | r | (s | s) <;> rfl

private instance instFintypeSaMod (K_seat T_cells S_cap : ℕ) : Fintype (SaMod K_seat T_cells S_cap) :=
  Fintype.ofEquiv _ (saModEquiv K_seat T_cells S_cap).symm

private lemma sum_saMod {K_seat T_cells S_cap : ℕ} (f : SaMod K_seat T_cells S_cap → ℕ) :
    (∑ m : SaMod K_seat T_cells S_cap, f m) =
      f .mFalse + f .mTrue + f .mMatch +
      (∑ c : Fin T_cells, f (.mKindLe c)) + (∑ c : Fin T_cells, f (.mKindChk c)) +
      (∑ r : Fin K_seat, f (.mPrefInc r)) +
      (∑ s : Fin S_cap, f (.mZeroV s)) + (∑ s : Fin S_cap, f (.mZeroD s)) := by
  rw [Fintype.sum_equiv (saModEquiv K_seat T_cells S_cap) f
    (fun y => f ((saModEquiv K_seat T_cells S_cap).symm y)) (fun m => by cases m <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, saModEquiv]
  change (f .mFalse + (f .mTrue + f .mMatch)) +
    (((∑ c : Fin T_cells, f (.mKindLe c)) + (∑ c : Fin T_cells, f (.mKindChk c))) +
     ((∑ r : Fin K_seat, f (.mPrefInc r)) +
      ((∑ s : Fin S_cap, f (.mZeroV s)) + (∑ s : Fin S_cap, f (.mZeroD s))))) = _
  omega

/-- Extracted wiring for `mMatch` inside `canonicalSeatAssign_bound`. -/
private def saMatchWire (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap T_cells B_v B_k B_p : ℕ)
    (p : Fin ((T_cells + ∑ r : Fin K_seat, cap / u_seat r) * (1 + B_v + (B_k + B_p)))) :
    SaVar T_cells ⊕
      Fin (T_cells * (1 + B_v + B_k + B_p) + (∑ r : Fin K_seat, cap / u_seat r) * (1 + B_v + B_p)) :=
  let S_cap := ∑ r : Fin K_seat, cap / u_seat r
  let recW := 1 + B_v + (B_k + B_p)
  let cellRecW := 1 + B_v + B_k + B_p
  let seatMetaW := 1 + B_v + B_p
  if hA : p.1 < T_cells * recW then
    let c : Fin T_cells := ⟨p.1 / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm T_cells recW))⟩
    let q : ℕ := p.1 % recW
    Sum.inr ⟨c.1 * cellRecW + q, by
      have hqlt : q < recW := Nat.mod_lt p.1 (by dsimp only [recW]; omega)
      have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, cellRecW] at h1 hqlt ⊢; omega⟩
  else
    let off : ℕ := p.1 - T_cells * recW
    have hoff_lt : off < S_cap * recW := by
      have hp : p.1 < T_cells * recW + S_cap * recW := lt_of_lt_of_eq p.2 (Nat.add_mul T_cells S_cap recW)
      dsimp only [off]; omega
    let s : Fin S_cap := ⟨off / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm S_cap recW))⟩
    let q : ℕ := off % recW
    let ri := (seatIdxEquiv K_seat u_seat cap).symm s
    if hq1 : q < 1 + B_v then
      Sum.inr ⟨T_cells * cellRecW + s.1 * seatMetaW + q, by
        have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, cellRecW, seatMetaW] at h1 ⊢; omega⟩
    else if hq2 : q < 1 + B_v + B_k then
      if Nat.testBit ri.1.1 (q - (1 + B_v)) then Sum.inl .vTrue else Sum.inl .vFalse
    else
      Sum.inr ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + B_v + (q - (1 + B_v + B_k)), by
        have hqlt : q < recW := Nat.mod_lt off (by dsimp only [recW]; omega)
        have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW, cellRecW, seatMetaW] at h1 hqlt ⊢; omega⟩

private lemma saMatchWire_eval (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (cap T_cells B_v B_k B_p : ℕ)
    (hBk : K_seat ≤ 2 ^ B_k)
    (x : Fin (T_cells * (1 + B_v + B_k + B_p) + (∑ r : Fin K_seat, cap / u_seat r) * (1 + B_v + B_p)) → Bool)
    (assign : SaVar T_cells → Bool) (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    let S_cap := ∑ r : Fin K_seat, cap / u_seat r
    let recW := 1 + B_v + (B_k + B_p)
    let cellRecW := 1 + B_v + B_k + B_p
    let seatMetaW := 1 + B_v + B_p
    let eS := seatIdxEquiv K_seat u_seat cap
    (∀ c : Fin T_cells, Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨c.1 * recW, by
        have h1 := Nat.mul_le_mul_right recW (show c.1 + 1 ≤ T_cells + S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩) =
      x ⟨c.1 * cellRecW, by
        have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [cellRecW] at h1 ⊢; omega⟩) ∧
    (∀ c : Fin T_cells, bitsToNat (fun b : Fin B_v =>
        Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨c.1 * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show c.1 + 1 ≤ T_cells + S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_v => x ⟨c.1 * cellRecW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [cellRecW] at h1 ⊢; omega⟩) ∧
    (∀ c : Fin T_cells, bitsToNat (fun b : Fin (B_k + B_p) =>
        Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨c.1 * recW + 1 + B_v + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show c.1 + 1 ≤ T_cells + S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩)) =
      (bitsToNat fun b : Fin B_k => x ⟨c.1 * cellRecW + 1 + B_v + b.1, by
        have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [cellRecW] at h1 ⊢; omega⟩) +
      2 ^ B_k * (bitsToNat fun b : Fin B_p => x ⟨c.1 * cellRecW + 1 + B_v + B_k + b.1, by
        have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [cellRecW] at h1 ⊢; omega⟩)) ∧
    (∀ s : Fin S_cap, Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨(T_cells + s.1) * recW, by
        have h1 := Nat.mul_le_mul_right recW (show T_cells + s.1 + 1 ≤ T_cells + S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩) =
      x ⟨T_cells * cellRecW + s.1 * seatMetaW, by
        have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, cellRecW, seatMetaW] at h1 ⊢; omega⟩) ∧
    (∀ s : Fin S_cap, bitsToNat (fun b : Fin B_v =>
        Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨(T_cells + s.1) * recW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show T_cells + s.1 + 1 ≤ T_cells + S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin B_v => x ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, cellRecW, seatMetaW] at h1 ⊢; omega⟩) ∧
    (∀ s : Fin S_cap, bitsToNat (fun b : Fin (B_k + B_p) =>
        Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p ⟨(T_cells + s.1) * recW + 1 + B_v + b.1, by
          have h1 := Nat.mul_le_mul_right recW (show T_cells + s.1 + 1 ≤ T_cells + S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩)) =
      (eS.symm s).1.1 +
      2 ^ B_k * (bitsToNat fun b : Fin B_p => x ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
        have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, cellRecW, seatMetaW] at h1 ⊢; omega⟩)) := by
  intro S_cap recW cellRecW seatMetaW eS
  have hRecPos : 0 < recW := by dsimp only [recW]; omega
  have hA_lt : ∀ (c : Fin T_cells) (q : ℕ), q < recW → c.1 * recW + q < T_cells * recW := by
    intro c q hq; have h1 := Nat.mul_le_mul_right recW (show c.1 + 1 ≤ T_cells by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hA_div : ∀ (c : Fin T_cells) (q : ℕ), q < recW → (c.1 * recW + q) / recW = c.1 := by
    intro c q hq; rw [Nat.mul_comm c.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hA_mod : ∀ (c : Fin T_cells) (q : ℕ), q < recW → (c.1 * recW + q) % recW = q := by
    intro c q hq; rw [Nat.mul_comm c.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have hB_ge : ∀ (s : Fin S_cap) (q : ℕ), ¬ ((T_cells + s.1) * recW + q < T_cells * recW) := by
    intro s q; rw [Nat.add_mul]; omega
  have hB_div : ∀ (s : Fin S_cap) (q : ℕ), q < recW →
      ((T_cells + s.1) * recW + q - T_cells * recW) / recW = s.1 := by
    intro s q hq; have hs : (T_cells + s.1) * recW + q - T_cells * recW = s.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hs, Nat.mul_comm s.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hq, add_zero]
  have hB_mod : ∀ (s : Fin S_cap) (q : ℕ), q < recW →
      ((T_cells + s.1) * recW + q - T_cells * recW) % recW = q := by
    intro s q hq; have hs : (T_cells + s.1) * recW + q - T_cells * recW = s.1 * recW + q := by rw [Nat.add_mul]; omega
    rw [hs, Nat.mul_comm s.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; unfold saMatchWire
    have hlt := hA_lt c 0 hRecPos; rw [add_zero] at hlt
    have hd := hA_div c 0 hRecPos; rw [add_zero] at hd
    have hm := hA_mod c 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW, cellRecW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd, add_zero])
  · intro c; congr 1; funext b; unfold saMatchWire
    have hlt : c.1 * recW + 1 + b.1 < T_cells * recW := by have := hA_lt c (1 + b.1) (by dsimp only [recW]; omega); omega
    have hd : (c.1 * recW + 1 + b.1) / recW = c.1 := by have := hA_div c (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    have hm : (c.1 * recW + 1 + b.1) % recW = 1 + b.1 := by have := hA_mod c (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    dsimp only [recW, cellRecW] at hlt hd hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro c; rw [bitsToNat_concat]; congr 1
    · congr 1; funext b; unfold saMatchWire
      have hlt : c.1 * recW + 1 + B_v + b.1 < T_cells * recW := by have := hA_lt c (1 + B_v + b.1) (by dsimp only [recW]; omega); omega
      have hd : (c.1 * recW + 1 + B_v + b.1) / recW = c.1 := by
        have := hA_div c (1 + B_v + b.1) (by dsimp only [recW]; omega)
        have heq : c.1 * recW + 1 + B_v + b.1 = c.1 * recW + (1 + B_v + b.1) := by omega
        rw [heq]; exact this
      have hm : (c.1 * recW + 1 + B_v + b.1) % recW = 1 + B_v + b.1 := by
        have := hA_mod c (1 + B_v + b.1) (by dsimp only [recW]; omega)
        have heq : c.1 * recW + 1 + B_v + b.1 = c.1 * recW + (1 + B_v + b.1) := by omega
        rw [heq]; exact this
      dsimp only [recW, cellRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
    · congr 2; funext b; unfold saMatchWire
      have hlt : c.1 * recW + 1 + B_v + (B_k + b.1) < T_cells * recW := by have := hA_lt c (1 + B_v + B_k + b.1) (by dsimp only [recW]; omega); omega
      have hd : (c.1 * recW + 1 + B_v + (B_k + b.1)) / recW = c.1 := by
        have := hA_div c (1 + B_v + B_k + b.1) (by dsimp only [recW]; omega)
        have heq : c.1 * recW + 1 + B_v + (B_k + b.1) = c.1 * recW + (1 + B_v + B_k + b.1) := by omega
        rw [heq]; exact this
      have hm : (c.1 * recW + 1 + B_v + (B_k + b.1)) % recW = 1 + B_v + B_k + b.1 := by
        have := hA_mod c (1 + B_v + B_k + b.1) (by dsimp only [recW]; omega)
        have heq : c.1 * recW + 1 + B_v + (B_k + b.1) = c.1 * recW + (1 + B_v + B_k + b.1) := by omega
        rw [heq]; exact this
      dsimp only [recW, cellRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro s; unfold saMatchWire
    have hge := hB_ge s 0; rw [add_zero] at hge
    have hd := hB_div s 0 hRecPos; rw [add_zero] at hd
    have hm := hB_mod s 0 hRecPos; rw [add_zero] at hm
    have hlt1 : 0 < 1 + B_v := by omega
    dsimp only [recW, cellRecW, seatMetaW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, hlt1, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd, add_zero])
  · intro s; congr 1; funext b; unfold saMatchWire
    have hge : ¬ ((T_cells + s.1) * recW + 1 + b.1 < T_cells * recW) := by have := hB_ge s (1 + b.1); omega
    have hd : ((T_cells + s.1) * recW + 1 + b.1 - T_cells * recW) / recW = s.1 := by
      have := hB_div s (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    have hm : ((T_cells + s.1) * recW + 1 + b.1 - T_cells * recW) % recW = 1 + b.1 := by
      have := hB_mod s (1 + b.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
    have hlt1 : 1 + b.1 < 1 + B_v := by omega
    dsimp only [recW, cellRecW, seatMetaW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, hlt1, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd]; omega)
  · intro s; rw [bitsToNat_concat]; congr 1
    · have hlo : (fun b : Fin B_k => Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p
          ⟨(T_cells + s.1) * recW + 1 + B_v + b.1, by
            have h1 := Nat.mul_le_mul_right recW (show T_cells + s.1 + 1 ≤ T_cells + S_cap by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [S_cap, recW] at h1 ⊢; omega⟩)) =
          (fun b : Fin B_k => Nat.testBit (eS.symm s).1.1 b.1) := by
        funext b; unfold saMatchWire
        have hge : ¬ ((T_cells + s.1) * recW + 1 + B_v + b.1 < T_cells * recW) := by
          have := hB_ge s (1 + B_v + b.1); omega
        have hd : ((T_cells + s.1) * recW + 1 + B_v + b.1 - T_cells * recW) / recW = s.1 := by
          have := hB_div s (1 + B_v + b.1) (by dsimp only [recW]; omega)
          have heq : (T_cells + s.1) * recW + 1 + B_v + b.1 = (T_cells + s.1) * recW + (1 + B_v + b.1) := by omega
          rw [heq]; exact this
        have hm : ((T_cells + s.1) * recW + 1 + B_v + b.1 - T_cells * recW) % recW = 1 + B_v + b.1 := by
          have := hB_mod s (1 + B_v + b.1) (by dsimp only [recW]; omega)
          have heq : (T_cells + s.1) * recW + 1 + B_v + b.1 = (T_cells + s.1) * recW + (1 + B_v + b.1) := by omega
          rw [heq]; exact this
        have hnot1 : ¬ (1 + B_v + b.1 < 1 + B_v) := by omega
        have hlt2 : 1 + B_v + b.1 < 1 + B_v + B_k := by omega
        have hsub : 1 + B_v + b.1 - (1 + B_v) = b.1 := by omega
        dsimp only [recW] at hge hd hm ⊢
        have hs : (⟨((T_cells + s.1) * (1 + B_v + (B_k + B_p)) + 1 + B_v + b.1 -
            T_cells * (1 + B_v + (B_k + B_p))) / (1 + B_v + (B_k + B_p)),
            by omega⟩ : Fin S_cap) = s := Fin.ext hd
        simp only [hge, ↓reduceDIte, hm, hnot1, hlt2, hsub]
        rw [hs]; cases Nat.testBit (eS.symm s).1.1 b.1 <;> simp [hF, hT]
      rw [hlo, bitsToNat_natToBits (lt_of_lt_of_le (eS.symm s).1.2 hBk)]
    · congr 2; funext b; unfold saMatchWire
      have hge : ¬ ((T_cells + s.1) * recW + 1 + B_v + (B_k + b.1) < T_cells * recW) := by
        have := hB_ge s (1 + B_v + B_k + b.1); omega
      have hd : ((T_cells + s.1) * recW + 1 + B_v + (B_k + b.1) - T_cells * recW) / recW = s.1 := by
        have := hB_div s (1 + B_v + B_k + b.1) (by dsimp only [recW]; omega)
        have heq : (T_cells + s.1) * recW + 1 + B_v + (B_k + b.1) = (T_cells + s.1) * recW + (1 + B_v + B_k + b.1) := by omega
        rw [heq]; exact this
      have hm : ((T_cells + s.1) * recW + 1 + B_v + (B_k + b.1) - T_cells * recW) % recW = 1 + B_v + B_k + b.1 := by
        have := hB_mod s (1 + B_v + B_k + b.1) (by dsimp only [recW]; omega)
        have heq : (T_cells + s.1) * recW + 1 + B_v + (B_k + b.1) = (T_cells + s.1) * recW + (1 + B_v + B_k + b.1) := by omega
        rw [heq]; exact this
      have hnot1 : ¬ (1 + B_v + B_k + b.1 < 1 + B_v) := by omega
      have hnot2 : ¬ (1 + B_v + B_k + b.1 < 1 + B_v + B_k) := by omega
      have hsub : 1 + B_v + B_k + b.1 - (1 + B_v + B_k) = b.1 := by omega
      dsimp only [recW, cellRecW, seatMetaW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hnot1, hnot2, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])

private lemma canonicalSeatAssign_size_arith (C_arith C_bs K_seat T_cells S_cap B_v B_k B_p
    N_mt_sz N_le_sz N_zv_sz N_zd_sz N_pi_sum N_sz : ℕ)
    (hMt : N_mt_sz ≤ C_bs * 2 ^ (max 1 (Nat.clog 2 (T_cells + S_cap))) *
      (max 1 (Nat.clog 2 (T_cells + S_cap)) + 1) ^ 2 *
      (B_v + (B_k + B_p) + max 1 (Nat.clog 2 (T_cells + S_cap)) + 2))
    (hLe : N_le_sz ≤ C_arith * (B_k + 1))
    (hZV : N_zv_sz ≤ 12 * (B_v + 1))
    (hZD : N_zd_sz ≤ 12 * (B_p + 1))
    (hPI : N_pi_sum ≤ 3 * (3 * C_arith + 20) * (S_cap + K_seat) * (B_v + 1))
    (hN : N_sz ≤
      6 + 6 + 3 * N_mt_sz + T_cells * (3 * N_le_sz) + 9 * T_cells + N_pi_sum +
      S_cap * (3 * N_zv_sz) + S_cap * (3 * N_zd_sz) +
      (2 + T_cells) + (T_cells * (1 + B_v + B_k + B_p) + S_cap * (1 + B_v + B_p))) :
    let k_sa := max 1 (Nat.clog 2 (T_cells + S_cap))
    N_sz ≤ (12 * C_bs + 20 * C_arith + 200) *
      (2 ^ k_sa * (k_sa + 1) ^ 2 * (B_v + B_k + B_p + k_sa + 2) + K_seat * (B_v + 1)) := by
  intro k_sa
  let W := B_v + B_k + B_p + k_sa + 2
  have hTS : T_cells + S_cap ≤ 2 ^ k_sa :=
    le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hk1 : 1 ≤ k_sa := le_max_left 1 _
  have h2k : 2 ≤ 2 ^ k_sa := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk1)
  have hkSq : 1 ≤ (k_sa + 1) ^ 2 := by nlinarith
  have hWge : 3 ≤ W := by dsimp only [W]; omega
  have hMtB : 3 * N_mt_sz ≤ 3 * C_bs * 2 ^ k_sa * (k_sa + 1) ^ 2 * W := by
    calc 3 * N_mt_sz ≤ 3 * (C_bs * 2 ^ k_sa * (k_sa + 1) ^ 2 * W) := by
          refine Nat.mul_le_mul_left 3 ?_; convert hMt using 1; dsimp only [W]; ring
      _ = 3 * C_bs * 2 ^ k_sa * (k_sa + 1) ^ 2 * W := by ring
  have hPI1 : N_pi_sum ≤ (9 * C_arith + 60) * 2 ^ k_sa * W + (9 * C_arith + 60) * K_seat * (B_v + 1) := by
    have hsplit : 3 * (3 * C_arith + 20) * (S_cap + K_seat) * (B_v + 1) =
        (9 * C_arith + 60) * S_cap * (B_v + 1) + (9 * C_arith + 60) * K_seat * (B_v + 1) := by ring
    have hS : (9 * C_arith + 60) * S_cap * (B_v + 1) ≤ (9 * C_arith + 60) * 2 ^ k_sa * W := by
      have : S_cap * (B_v + 1) ≤ 2 ^ k_sa * W := Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      calc (9 * C_arith + 60) * S_cap * (B_v + 1) = (9 * C_arith + 60) * (S_cap * (B_v + 1)) := by ring
        _ ≤ (9 * C_arith + 60) * (2 ^ k_sa * W) := Nat.mul_le_mul_left _ this
        _ = (9 * C_arith + 60) * 2 ^ k_sa * W := by ring
    omega
  have hRest : 6 + 6 + T_cells * (3 * N_le_sz) + 9 * T_cells +
      S_cap * (3 * N_zv_sz) + S_cap * (3 * N_zd_sz) +
      (2 + T_cells) + (T_cells * (1 + B_v + B_k + B_p) + S_cap * (1 + B_v + B_p)) ≤
      (3 * C_arith + 100) * 2 ^ k_sa * W := by
    have h1 : T_cells * (3 * N_le_sz) ≤ 3 * C_arith * 2 ^ k_sa * W := by
      have : 3 * N_le_sz ≤ 3 * C_arith * W := by dsimp only [W]; nlinarith
      calc T_cells * (3 * N_le_sz) ≤ 2 ^ k_sa * (3 * C_arith * W) := Nat.mul_le_mul (by omega) this
        _ = 3 * C_arith * 2 ^ k_sa * W := by ring
    have h2 : S_cap * (3 * N_zv_sz + 3 * N_zd_sz) ≤ 72 * 2 ^ k_sa * W := by
      have : 3 * N_zv_sz + 3 * N_zd_sz ≤ 72 * W := by dsimp only [W]; omega
      calc S_cap * (3 * N_zv_sz + 3 * N_zd_sz) ≤ 2 ^ k_sa * (72 * W) := Nat.mul_le_mul (by omega) this
        _ = 72 * 2 ^ k_sa * W := by ring
    have h3 : 6 + 6 + 9 * T_cells + (2 + T_cells) +
        (T_cells * (1 + B_v + B_k + B_p) + S_cap * (1 + B_v + B_p)) ≤ 28 * 2 ^ k_sa * W := by
      have h1_le : 1 ≤ 2 ^ k_sa * W := le_trans (by omega) (Nat.le_mul_of_pos_left W (by omega))
      have hT_le : T_cells ≤ 2 ^ k_sa * W :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_right W (by omega : T_cells ≤ 2 ^ k_sa))
      have hTW : T_cells * (1 + B_v + B_k + B_p) ≤ 2 ^ k_sa * W :=
        Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      have hSW : S_cap * (1 + B_v + B_p) ≤ 2 ^ k_sa * W :=
        Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
      rw [Nat.mul_assoc]; omega
    have hEqR : 3 * C_arith * 2 ^ k_sa * W + 72 * 2 ^ k_sa * W + 28 * 2 ^ k_sa * W =
        (3 * C_arith + 100) * 2 ^ k_sa * W := by ring
    have hSsplit : S_cap * (3 * N_zv_sz) + S_cap * (3 * N_zd_sz) = S_cap * (3 * N_zv_sz + 3 * N_zd_sz) := by ring
    omega
  have hUp : (12 * C_arith + 160) * 2 ^ k_sa * W ≤
      (12 * C_arith + 160) * 2 ^ k_sa * (k_sa + 1) ^ 2 * W := by
    calc _ = (12 * C_arith + 160) * 2 ^ k_sa * 1 * W := by ring
      _ ≤ (12 * C_arith + 160) * 2 ^ k_sa * (k_sa + 1) ^ 2 * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hkSq)
  change N_sz ≤ (12 * C_bs + 20 * C_arith + 200) * (2 ^ k_sa * (k_sa + 1) ^ 2 * W + K_seat * (B_v + 1))
  have hF1 : 3 * C_bs * 2 ^ k_sa * (k_sa + 1) ^ 2 * W +
      (12 * C_arith + 160) * 2 ^ k_sa * (k_sa + 1) ^ 2 * W ≤
      (12 * C_bs + 20 * C_arith + 200) * (2 ^ k_sa * (k_sa + 1) ^ 2 * W) := by
    have : 3 * C_bs * 2 ^ k_sa * (k_sa + 1) ^ 2 * W +
        (12 * C_arith + 160) * 2 ^ k_sa * (k_sa + 1) ^ 2 * W =
        (3 * C_bs + 12 * C_arith + 160) * (2 ^ k_sa * (k_sa + 1) ^ 2 * W) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hF2 : (9 * C_arith + 60) * K_seat * (B_v + 1) ≤
      (12 * C_bs + 20 * C_arith + 200) * (K_seat * (B_v + 1)) := by
    have : (9 * C_arith + 60) * K_seat * (B_v + 1) = (9 * C_arith + 60) * (K_seat * (B_v + 1)) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hEqW : (9 * C_arith + 60) * 2 ^ k_sa * W + (3 * C_arith + 100) * 2 ^ k_sa * W =
      (12 * C_arith + 160) * 2 ^ k_sa * W := by ring
  have hDist : (12 * C_bs + 20 * C_arith + 200) * (2 ^ k_sa * (k_sa + 1) ^ 2 * W + K_seat * (B_v + 1)) =
      (12 * C_bs + 20 * C_arith + 200) * (2 ^ k_sa * (k_sa + 1) ^ 2 * W) +
      (12 * C_bs + 20 * C_arith + 200) * (K_seat * (B_v + 1)) := by ring
  rw [hDist]; omega

private lemma canonicalSeatAssign_bound {K : Type} [Field K] (C_arith C_bs : ℕ)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hMatchB : ∀ N_A N_B lkey v : ℕ,
      let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
      let recW : ℕ := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool :=
          input ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨i.1 * recW + 1 + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool :=
          input ⟨i.1 * recW + 1 + lkey + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool :=
          input ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨(N_A + j.1) * recW + 1 + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool :=
          input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true →
             ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true →
             ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      netVol K matchPairsFun ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2))
    (K_seat : ℕ) (u_seat : Fin K_seat → ℕ)
    (cap T_cells B_v B_k B_p : ℕ) (hBk : K_seat ≤ 2 ^ B_k) :
    let capR (r : Fin K_seat) : ℕ := cap / u_seat r
    let S_cap : ℕ := ∑ r : Fin K_seat, capR r
    let seatOff (r : Fin K_seat) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin K_seat => r'.1 < r.1), capR r'
    let k_sa : ℕ := max 1 (Nat.clog 2 (T_cells + S_cap))
    let cellRecW : ℕ := 1 + B_v + B_k + B_p
    let seatMetaW : ℕ := 1 + B_v + B_p
    let totIn : ℕ := T_cells * cellRecW + S_cap * seatMetaW
    let canonicalSeatAssignFun : (Fin totIn → Bool) → K := fun x =>
      let actC (c : Fin T_cells) : Bool :=
        x ⟨c.1 * cellRecW, by
          have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW := Nat.mul_le_mul_right cellRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
      let vIdC (c : Fin T_cells) : ℕ :=
        bitsToNat fun b : Fin B_v =>
          x ⟨c.1 * cellRecW + 1 + b.1, by
            have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW := Nat.mul_le_mul_right cellRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
      let kindC (c : Fin T_cells) : ℕ :=
        bitsToNat fun b : Fin B_k =>
          x ⟨c.1 * cellRecW + 1 + B_v + b.1, by
            have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW := Nat.mul_le_mul_right cellRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
      let degC (c : Fin T_cells) : ℕ :=
        bitsToNat fun b : Fin B_p =>
          x ⟨c.1 * cellRecW + 1 + B_v + B_k + b.1, by
            have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW := Nat.mul_le_mul_right cellRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
      let actS (r : Fin K_seat) (i : Fin (capR r)) : Bool :=
        x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW, by
          have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
          have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
      let vIdS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
        bitsToNat fun b : Fin B_v =>
          x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + b.1, by
            have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
            have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
      let degS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
        bitsToNat fun b : Fin B_p =>
          x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + B_v + b.1, by
            have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
            have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
      if (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) ∧
         (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true → vIdC c₁ = vIdC c₂ → c₁ = c₂) ∧
         (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
         (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
           actS r ⟨i.1 + 1, hi⟩ = true → actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
         (∀ c : Fin T_cells, actC c = true →
           ∃ (r : Fin K_seat) (i : Fin (capR r)),
             actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
         (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
           ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
             vIdC c = vIdS r i ∧ degC c = degS r i)
      then 1 else 0
    netVol K canonicalSeatAssignFun ≤
      (12 * C_bs + 20 * C_arith + 200) *
        (2 ^ k_sa * (k_sa + 1) ^ 2 * (B_v + B_k + B_p + k_sa + 2) + K_seat * (B_v + 1)) := by
  intro capR S_cap seatOff k_sa cellRecW seatMetaW totIn canonicalSeatAssignFun
  let eS := seatIdxEquiv K_seat u_seat cap
  have hKm1_lt : K_seat - 1 < 2 ^ B_k := by have := Nat.two_pow_pos B_k; omega
  let leFunBk : (Fin (2 * B_k + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_k, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_k => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_k => y ⟨B_k + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunBk
  obtain ⟨N_zv, hZVT, hZVE, hZVSz⟩ := condZeroPinNet_exists (K := K) B_v
  obtain ⟨N_zd, hZDT, hZDE, hZDSz⟩ := condZeroPinNet_exists (K := K) B_p
  have hPI_each (r : Fin K_seat) := prefixIncNet_exists (K := K) C_arith hLe (capR r) B_v
  let N_pi (r : Fin K_seat) : TensorNet K (capR r * (1 + B_v)) := (hPI_each r).choose
  have hPI_spec (r : Fin K_seat) := (hPI_each r).choose_spec
  let recW : ℕ := 1 + B_v + (B_k + B_p)
  let matchFun : (Fin ((T_cells + S_cap) * recW) → Bool) → K := fun input =>
    let actA (i : Fin T_cells) : Bool := input ⟨i.1 * recW, by
      have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyA (i : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_v => input ⟨i.1 * recW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valA (i : Fin T_cells) (b : Fin (B_k + B_p)) : Bool := input ⟨i.1 * recW + 1 + B_v + b.1, by
      have h1 := Nat.mul_le_mul_right recW (show i.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let actB (j : Fin S_cap) : Bool := input ⟨(T_cells + j.1) * recW, by
      have h1 := Nat.mul_le_mul_right recW (show T_cells + j.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyB (j : Fin S_cap) : ℕ := bitsToNat fun b : Fin B_v => input ⟨(T_cells + j.1) * recW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right recW (show T_cells + j.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valB (j : Fin S_cap) (b : Fin (B_k + B_p)) : Bool := input ⟨(T_cells + j.1) * recW + 1 + B_v + b.1, by
      have h1 := Nat.mul_le_mul_right recW (show T_cells + j.1 + 1 ≤ T_cells + S_cap by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    if (∀ i₁ i₂ : Fin T_cells, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
       (∀ j₁ j₂ : Fin S_cap, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
       (∀ i : Fin T_cells, actA i = true → ∃ j : Fin S_cap, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
       (∀ j : Fin S_cap, actB j = true → ∃ i : Fin T_cells, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
    then 1 else 0
  obtain ⟨N_mt, hMtT, hMtE, hMtSz⟩ := netVol_exists_optimal matchFun
  have hMtVol := hMatchB T_cells S_cap B_v (B_k + B_p)
  let arity : SaMod K_seat T_cells S_cap → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mMatch => (T_cells + S_cap) * recW
    | .mKindLe _ => 2 * B_k + 1
    | .mKindChk _ => 2
    | .mPrefInc r => capR r * (1 + B_v)
    | .mZeroV _ => 1 + B_v
    | .mZeroD _ => 1 + B_p
  let net : ∀ m : SaMod K_seat T_cells S_cap, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mMatch => N_mt
    | .mKindLe _ => N_le
    | .mKindChk _ =>
        if K_seat = 0 then singleVertNet 2 (fun a => if a 0 = false then 1 else 0)
        else singleVertNet 2 (fun a => if a 0 = true → a 1 = true then 1 else 0)
    | .mPrefInc r => N_pi r
    | .mZeroV _ => N_zv
    | .mZeroD _ => N_zd
  let wire : ∀ m : SaMod K_seat T_cells S_cap, Fin (arity m) → SaVar T_cells ⊕ Fin totIn
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mMatch => saMatchWire K_seat u_seat cap T_cells B_v B_k B_p
    | .mKindLe c => fun q =>
        if h1 : q.1 < B_k then
          Sum.inr ⟨c.1 * cellRecW + 1 + B_v + q.1, by
            have h2 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totIn, cellRecW] at h2 ⊢; omega⟩
        else if h2 : q.1 < 2 * B_k then
          if Nat.testBit (K_seat - 1) (q.1 - B_k) then Sum.inl .vTrue else Sum.inl .vFalse
        else Sum.inl (.vKindOk c)
    | .mKindChk c => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨c.1 * cellRecW, by
            have h2 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
            rw [Nat.add_mul, one_mul] at h2; dsimp only [totIn, cellRecW] at h2 ⊢; omega⟩
        else Sum.inl (.vKindOk c)
    | .mPrefInc r => fun q =>
        let slotW := 1 + B_v
        have hpos : 0 < slotW := by dsimp only [slotW]; omega
        have hq : q.1 < capR r * slotW := q.2
        let i : Fin (capR r) := ⟨q.1 / slotW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm (capR r) slotW))⟩
        let b : ℕ := q.1 % slotW
        Sum.inr ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + b, by
          have hblt : b < slotW := Nat.mod_lt q.1 hpos
          have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
          have h1 := Nat.mul_le_mul_right seatMetaW (show seatOff r + i.1 + 1 ≤ S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW, slotW] at h1 hblt ⊢; omega⟩
    | .mZeroV s => fun q =>
        Sum.inr ⟨T_cells * cellRecW + s.1 * seatMetaW + q.1, by
          have hq : q.1 < 1 + B_v := q.2
          have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
    | .mZeroD s => fun q =>
        if hq0 : q.1 = 0 then
          Sum.inr ⟨T_cells * cellRecW + s.1 * seatMetaW, by
            have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        else
          Sum.inr ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + B_v + (q.1 - 1), by
            have hq : q.1 < 1 + B_p := q.2
            have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
  have hTriv : ∀ m : SaMod K_seat T_cells S_cap, (net m).isTrivalent := fun m => by
    cases m with
    | mKindChk _ =>
      dsimp only [arity, net]; by_cases h0 : K_seat = 0 <;> simp only [h0, ↓reduceIte] <;>
        exact singleVertNet_triv (by omega) _
    | mPrefInc r => exact (hPI_spec r).1
    | _ =>
      dsimp only [arity, net]
      first | exact singleVertNet_triv (by omega) _ | exact hMtT | exact hLeT | exact hZVT | exact hZDT
  obtain ⟨N, hNT, hNE, hNSz⟩ :=
    compileTrivModNet (SaVar T_cells) (SaMod K_seat T_cells S_cap) arity net hTriv wire
  have hEq : N.eval = canonicalSeatAssignFun := by
    funext x; rw [hNE x]
    let actC (c : Fin T_cells) : Bool := x ⟨c.1 * cellRecW, by
      have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
    let vIdC (c : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_v => x ⟨c.1 * cellRecW + 1 + b.1, by
      have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
    let kindC (c : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_k => x ⟨c.1 * cellRecW + 1 + B_v + b.1, by
      have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
    let degC (c : Fin T_cells) : ℕ := bitsToNat fun b : Fin B_p => x ⟨c.1 * cellRecW + 1 + B_v + B_k + b.1, by
      have h1 := Nat.mul_le_mul_right cellRecW (show c.1 + 1 ≤ T_cells by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
    let actS (r : Fin K_seat) (i : Fin (capR r)) : Bool :=
      x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW, by
        have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
        have h1 := Nat.mul_le_mul_right seatMetaW (show seatOff r + i.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
    let vIdS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
      bitsToNat fun b : Fin B_v => x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + b.1, by
        have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
        have h1 := Nat.mul_le_mul_right seatMetaW (show seatOff r + i.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
    let degS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
      bitsToNat fun b : Fin B_p => x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + B_v + b.1, by
        have hlt : seatOff r + i.1 < S_cap := seatOffFn_lt K_seat u_seat cap r i
        have h1 := Nat.mul_le_mul_right seatMetaW (show seatOff r + i.1 + 1 ≤ S_cap by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
    let good : SaVar T_cells → Bool
      | .vFalse => false
      | .vTrue => true
      | .vKindOk c => decide (kindC c ≤ K_seat - 1)
    let targetCond : Prop :=
      (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) ∧
      (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true → vIdC c₁ = vIdC c₂ → c₁ = c₂) ∧
      (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
      (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
        actS r ⟨i.1 + 1, hi⟩ = true → actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
      (∀ c : Fin T_cells, actC c = true →
        ∃ (r : Fin K_seat) (i : Fin (capR r)),
          actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
      (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
        ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
          vIdC c = vIdS r i ∧ degC c = degS r i)
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hSeatVal : ∀ q : Σ r : Fin K_seat, Fin (capR r), (eS q).1 = seatOff q.1 + q.2.1 := fun _ => rfl
    have hActSSymm : ∀ s : Fin S_cap,
        x ⟨T_cells * cellRecW + s.1 * seatMetaW, by
          have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩ =
        actS (eS.symm s).1 (eS.symm s).2 := fun s => by
      dsimp only [actS]; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eS.apply_symm_apply s); rw [hSeatVal] at he; dsimp only; rw [he])
    have hVIdSSymm : ∀ s : Fin S_cap,
        (bitsToNat fun b : Fin B_v => x ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩) =
        vIdS (eS.symm s).1 (eS.symm s).2 := fun s => by
      dsimp only [vIdS]; congr 1; funext b; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eS.apply_symm_apply s); rw [hSeatVal] at he; dsimp only; rw [he])
    have hDegSSymm : ∀ s : Fin S_cap,
        (bitsToNat fun b : Fin B_p => x ⟨T_cells * cellRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
          have h1 := Nat.mul_le_mul_right seatMetaW (show s.1 + 1 ≤ S_cap by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩) =
        degS (eS.symm s).1 (eS.symm s).2 := fun s => by
      dsimp only [degS]; congr 1; funext b; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eS.apply_symm_apply s); rw [hSeatVal] at he; dsimp only; rw [he])
    have hPI_wire_act : ∀ (assign : SaVar T_cells → Bool) (r : Fin K_seat) (i : Fin (capR r)),
        Sum.elim assign x (wire (.mPrefInc r) ⟨i.1 * (1 + B_v), by
          have h1 := Nat.mul_le_mul_right (1 + B_v) (show i.1 + 1 ≤ capR r by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [arity] at h1 ⊢; omega⟩) = actS r i := by
      intro assign r i; dsimp only [wire, actS]
      have hpos : 0 < 1 + B_v := by omega
      have hd : i.1 * (1 + B_v) / (1 + B_v) = i.1 := Nat.mul_div_cancel i.1 hpos
      have hm : i.1 * (1 + B_v) % (1 + B_v) = 0 := Nat.mul_mod_left i.1 (1 + B_v)
      exact congrArg x (Fin.ext (by
        show T_cells * cellRecW + (seatOff r + i.1 * (1 + B_v) / (1 + B_v)) * seatMetaW +
            i.1 * (1 + B_v) % (1 + B_v) = T_cells * cellRecW + (seatOff r + i.1) * seatMetaW
        rw [hd, hm]; exact Nat.add_zero _))
    have hPI_wire_vid : ∀ (assign : SaVar T_cells → Bool) (r : Fin K_seat) (i : Fin (capR r)),
        bitsToNat (fun b : Fin B_v => Sum.elim assign x (wire (.mPrefInc r) ⟨i.1 * (1 + B_v) + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right (1 + B_v) (show i.1 + 1 ≤ capR r by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [arity] at h1 ⊢; omega⟩)) = vIdS r i := by
      intro assign r i; dsimp only [vIdS]; congr 1; funext b; dsimp only [wire]
      have hpos : 0 < 1 + B_v := by omega
      have heq : i.1 * (1 + B_v) + 1 + b.1 = i.1 * (1 + B_v) + (1 + b.1) := by omega
      have hd : (i.1 * (1 + B_v) + 1 + b.1) / (1 + B_v) = i.1 := by
        rw [heq, Nat.mul_comm i.1 (1 + B_v), Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
      have hm : (i.1 * (1 + B_v) + 1 + b.1) % (1 + B_v) = 1 + b.1 := by
        rw [heq, Nat.mul_comm i.1 (1 + B_v), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact congrArg x (Fin.ext (by
        show T_cells * cellRecW + (seatOff r + (i.1 * (1 + B_v) + 1 + b.1) / (1 + B_v)) * seatMetaW +
            (i.1 * (1 + B_v) + 1 + b.1) % (1 + B_v) =
          T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + b.1
        rw [hd, hm]; omega))
    have hprod : ∀ assign : SaVar T_cells → Bool,
        (∏ m : SaMod K_seat T_cells S_cap, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then canonicalSeatAssignFun x else 0 := by
      intro assign
      have h01 : ∀ m : SaMod K_seat T_cells S_cap,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m with
        | mFalse => dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        | mTrue => dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        | mMatch => change N_mt.eval _ = 0 ∨ _; rw [hMtE]; dsimp only [matchFun]; split_ifs <;> simp
        | mKindLe _ => change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunBk]; split_ifs <;> simp
        | mKindChk _ =>
          dsimp only [net, arity]; by_cases h0 : K_seat = 0 <;>
            simp only [h0, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        | mPrefInc r => change (N_pi r).eval _ = 0 ∨ _; rw [(hPI_spec r).2.1]; split_ifs <;> simp
        | mZeroV _ => change N_zv.eval _ = 0 ∨ _; rw [hZVE]; split_ifs <;> simp
        | mZeroD _ => change N_zd.eval _ = 0 ∨ _; rw [hZDE]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : SaMod K_seat T_cells S_cap,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ targetCond) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hKindOk : ∀ c : Fin T_cells, assign (.vKindOk c) = decide (kindC c ≤ K_seat - 1) := by
            intro c; have h1 := hall (.mKindLe c); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunBk] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun b : Fin B_k =>
                Sum.elim assign x (wire (.mKindLe c) ⟨b.1, by dsimp only [arity]; omega⟩)) = kindC c := by
              dsimp only [kindC]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_k =>
                Sum.elim assign x (wire (.mKindLe c) ⟨B_k + b.1, by dsimp only [arity]; omega⟩)) = K_seat - 1 := by
              have hfun : (fun b : Fin B_k => Sum.elim assign x (wire (.mKindLe c) ⟨B_k + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_k => Nat.testBit (K_seat - 1) b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_k + b.1 < B_k) := by omega
                have h2' : B_k + b.1 < 2 * B_k := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit (K_seat - 1) b.1 <;> simp [hF, hT]
              rw [hfun, bitsToNat_natToBits hKm1_lt]
            have hc : Sum.elim assign x (wire (.mKindLe c) ⟨2 * B_k, by dsimp only [arity]; omega⟩) =
                assign (.vKindOk c) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_k < B_k) := by omega
              simp [h1']
            rw [ha, hb, hc] at h1; exact h1
          have hAss : assign = good := by
            funext u; cases u with | vFalse => exact hF | vTrue => exact hT | vKindOk c => exact hKindOk c
          have hKindLt : ∀ c : Fin T_cells, actC c = true → kindC c < K_seat := by
            intro c hac; have h1 := hall (.mKindChk c); dsimp only [net, wire] at h1
            by_cases h0 : K_seat = 0
            · simp only [h0, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr] at h1
              exact absurd (h1.symm.trans hac) Bool.false_ne_true
            · simp only [h0, ↓reduceIte] at h1; rw [singleVertNet_eval, hite1] at h1
              simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
                Sum.elim_inr, hKindOk] at h1
              have hle := of_decide_eq_true (h1 hac); omega
          have hZeroOk : ∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = false → vIdS r i = 0 ∧ degS r i = 0 := by
            intro r i haF
            let s := eS ⟨r, i⟩
            have hV := hall (.mZeroV s); change N_zv.eval _ = 1 at hV; rw [hZVE, hite1] at hV
            have hV0 : Sum.elim assign x (wire (.mZeroV s) ⟨0, by dsimp only [arity]; omega⟩) = false := by
              dsimp only [wire]; exact haF
            have hVbits := hV hV0
            have hV0' : vIdS r i = 0 := (bitsToNat_eq_zero_iff _).mpr fun b => by
              have hb := hVbits b; dsimp only [wire] at hb
              exact (congrArg x (Fin.ext (Nat.add_assoc _ _ _))).trans hb
            have hD := hall (.mZeroD s); change N_zd.eval _ = 1 at hD; rw [hZDE, hite1] at hD
            have hD0 : Sum.elim assign x (wire (.mZeroD s) ⟨0, by dsimp only [arity]; omega⟩) = false := by
              dsimp only [wire]; simp only [↓reduceDIte, Sum.elim_inr]; exact haF
            have hDbits := hD hD0
            have hD0' : degS r i = 0 := (bitsToNat_eq_zero_iff _).mpr fun b => by
              have hb := hDbits b; dsimp only [wire] at hb
              have hne : 1 + b.1 ≠ 0 := by omega
              simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr] at hb; exact hb
            exact ⟨hV0', hD0'⟩
          have hMonoOk : ∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
              actS r ⟨i.1 + 1, hi⟩ = true → actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩ := by
            intro r i hi ha'
            have h1 := hall (.mPrefInc r); change (N_pi r).eval _ = 1 at h1
            rw [(hPI_spec r).2.1, hite1] at h1
            have h2 := h1 i hi; dsimp only at h2
            rw [hPI_wire_act assign r ⟨i.1 + 1, hi⟩, hPI_wire_act assign r i,
                hPI_wire_vid assign r i, hPI_wire_vid assign r ⟨i.1 + 1, hi⟩] at h2
            exact h2 ha'
          obtain ⟨hA_a, hA_k, hA_v, hB_a, hB_k, hB_v⟩ :=
            saMatchWire_eval K_seat u_seat cap T_cells B_v B_k B_p hBk x assign hF hT
          have hMt := hall .mMatch
          change N_mt.eval (fun p => Sum.elim assign x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p p)) = 1 at hMt
          rw [hMtE] at hMt; dsimp only [matchFun, recW] at hMt; rw [hite1] at hMt
          obtain ⟨hInjA_raw, _, hAB_raw, hBA_raw⟩ := hMt
          have hInjV : ∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true → vIdC c₁ = vIdC c₂ → c₁ = c₂ := by
            intro c₁ c₂ ha₁ ha₂ hv
            exact hInjA_raw c₁ c₂ (by rw [hA_a c₁]; exact ha₁) (by rw [hA_a c₂]; exact ha₂)
              (by rw [hA_k c₁, hA_k c₂]; exact hv)
          have hFwd : ∀ c : Fin T_cells, actC c = true →
              ∃ (r : Fin K_seat) (i : Fin (capR r)),
                actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c := by
            intro c hac
            obtain ⟨s, hsB, hsK, hsV⟩ := hAB_raw c (by rw [hA_a c]; exact hac)
            rw [hB_a s, hActSSymm s] at hsB
            rw [hB_k s, hA_k c, hVIdSSymm s] at hsK
            have hvEq := congrArg bitsToNat hsV
            rw [hB_v s, hA_v c, hDegSSymm s] at hvEq
            have hp := div_mod_pair_eq (lt_of_lt_of_le (eS.symm s).1.2 hBk) (bitsToNat_lt _) hvEq
            exact ⟨(eS.symm s).1, (eS.symm s).2, hsB, hp.1, hsK, hp.2⟩
          have hBwd : ∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
              ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧ vIdC c = vIdS r i ∧ degC c = degS r i := by
            intro r i hai
            let s := eS ⟨r, i⟩
            have hs : eS.symm s = ⟨r, i⟩ := eS.symm_apply_apply _
            obtain ⟨c, hcA, hcK, hcV⟩ := hBA_raw s (by rw [hB_a s]; exact hai)
            rw [hA_a c] at hcA
            rw [hA_k c, hB_k s] at hcK
            have hvEq := congrArg bitsToNat hcV
            rw [hA_v c, hB_v s] at hvEq
            have hkeyRHS : (eS.symm s).1.1 = r.1 := congrArg (fun q : Σ r, Fin (capR r) => q.1.1) hs
            rw [hkeyRHS] at hvEq
            have hp := div_mod_pair_eq (bitsToNat_lt _) (lt_of_lt_of_le r.2 hBk) hvEq
            exact ⟨c, hcA, hp.1, hcK, hp.2⟩
          exact ⟨hAss, hKindLt, hInjV, hZeroOk, hMonoOk, hFwd, hBwd⟩
        · rintro ⟨rfl, hKindLt, hInjV, hZeroOk, hMonoOk, hFwd, hBwd⟩ m
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mKindLe c =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunBk]; rw [hite1]
            have ha : bitsToNat (fun b : Fin B_k =>
                Sum.elim good x (wire (.mKindLe c) ⟨b.1, by dsimp only [arity]; omega⟩)) = kindC c := by
              dsimp only [kindC]; congr 1; funext b; dsimp only [wire]; simp [b.2]
            have hb : bitsToNat (fun b : Fin B_k =>
                Sum.elim good x (wire (.mKindLe c) ⟨B_k + b.1, by dsimp only [arity]; omega⟩)) = K_seat - 1 := by
              have hfun : (fun b : Fin B_k => Sum.elim good x (wire (.mKindLe c) ⟨B_k + b.1, by dsimp only [arity]; omega⟩)) =
                  (fun b : Fin B_k => Nat.testBit (K_seat - 1) b.1) := by
                funext b; dsimp only [wire]
                have h1' : ¬ (B_k + b.1 < B_k) := by omega
                have h2' : B_k + b.1 < 2 * B_k := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit (K_seat - 1) b.1 <;> rfl
              rw [hfun, bitsToNat_natToBits hKm1_lt]
            have hc : Sum.elim good x (wire (.mKindLe c) ⟨2 * B_k, by dsimp only [arity]; omega⟩) =
                decide (kindC c ≤ K_seat - 1) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_k < B_k) := by omega
              simp [h1', good]
            rw [ha, hb, hc]
          | mKindChk c =>
            dsimp only [net, wire]
            by_cases h0 : K_seat = 0
            · simp only [h0, ↓reduceIte]; rw [singleVertNet_eval, hite1]
              simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr]
              change actC c = false
              cases ha : actC c
              · rfl
              · exact absurd (hKindLt c ha) (by omega)
            · simp only [h0, ↓reduceIte]; rw [singleVertNet_eval, hite1]
              simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
                Sum.elim_inr, good]
              intro hac; exact decide_eq_true (by have := hKindLt c hac; omega)
          | mPrefInc r =>
            change (N_pi r).eval _ = 1; rw [(hPI_spec r).2.1, hite1]; intro i hi; dsimp only
            rw [hPI_wire_act good r ⟨i.1 + 1, hi⟩, hPI_wire_act good r i,
                hPI_wire_vid good r i, hPI_wire_vid good r ⟨i.1 + 1, hi⟩]
            exact hMonoOk r i hi
          | mZeroV s =>
            change N_zv.eval _ = 1; rw [hZVE, hite1]; intro h0 b
            have haF : actS (eS.symm s).1 (eS.symm s).2 = false := by
              rw [← hActSSymm s]; dsimp only [wire] at h0; exact h0
            have hv0 := (hZeroOk _ _ haF).1
            rw [← hVIdSSymm s] at hv0
            have hbi := (bitsToNat_eq_zero_iff _).mp hv0 b
            dsimp only [wire]; exact (congrArg x (Fin.ext (Nat.add_assoc _ _ _).symm)).trans hbi
          | mZeroD s =>
            change N_zd.eval _ = 1; rw [hZDE, hite1]; intro h0 b
            have haF : actS (eS.symm s).1 (eS.symm s).2 = false := by
              rw [← hActSSymm s]; dsimp only [wire] at h0; simp only [↓reduceDIte, Sum.elim_inr] at h0; exact h0
            have hd0 := (hZeroOk _ _ haF).2
            rw [← hDegSSymm s] at hd0
            have hbi := (bitsToNat_eq_zero_iff _).mp hd0 b
            dsimp only [wire]; have hne : 1 + b.1 ≠ 0 := by omega
            simp only [hne, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]; exact hbi
          | mMatch =>
            obtain ⟨hA_a, hA_k, hA_v, hB_a, hB_k, hB_v⟩ :=
              saMatchWire_eval K_seat u_seat cap T_cells B_v B_k B_p hBk x good rfl rfl
            change N_mt.eval (fun p => Sum.elim good x (saMatchWire K_seat u_seat cap T_cells B_v B_k B_p p)) = 1
            rw [hMtE]; dsimp only [matchFun, recW]; rw [hite1]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro c₁ c₂ ha₁ ha₂ hk
              rw [hA_a c₁] at ha₁; rw [hA_a c₂] at ha₂; rw [hA_k c₁, hA_k c₂] at hk
              exact hInjV c₁ c₂ ha₁ ha₂ hk
            · intro s₁ s₂ ha₁ ha₂ hk
              rw [hB_a s₁, hActSSymm s₁] at ha₁; rw [hB_a s₂, hActSSymm s₂] at ha₂
              rw [hB_k s₁, hB_k s₂, hVIdSSymm s₁, hVIdSSymm s₂] at hk
              obtain ⟨c₁, hc1a, hc1k, hc1v, _⟩ := hBwd _ _ ha₁
              obtain ⟨c₂, hc2a, hc2k, hc2v, _⟩ := hBwd _ _ ha₂
              have hceq : c₁ = c₂ := hInjV c₁ c₂ hc1a hc2a (hc1v.trans (hk.trans hc2v.symm))
              subst hceq
              have hq : eS.symm s₁ = eS.symm s₂ := by
                generalize eS.symm s₁ = q₁ at ha₁ hk hc1k
                generalize eS.symm s₂ = q₂ at ha₂ hk hc2k
                rcases q₁ with ⟨r₁, i₁⟩; rcases q₂ with ⟨r₂, i₂⟩
                dsimp only at ha₁ ha₂ hk hc1k hc2k
                have hre : r₁ = r₂ := Fin.ext (hc1k.symm.trans hc2k)
                subst hre
                have hPrefix : ∀ (a b : Fin (capR r₁)), a < b → actS r₁ b = true → vIdS r₁ a < vIdS r₁ b := by
                  intro a b; cases b with | mk bv hbv =>
                  induction bv with
                  | zero => intro h; exact absurd h (by simp [Fin.lt_def])
                  | succ m ih =>
                    intro hlt h2; obtain ⟨hm, hpm⟩ := hMonoOk r₁ ⟨m, by omega⟩ hbv h2
                    by_cases he : a.1 = m
                    · have : a = ⟨m, by omega⟩ := Fin.ext he; rw [this]; exact hpm
                    · exact lt_trans (ih (by omega) (by simp only [Fin.lt_def] at hlt ⊢; omega) hm) hpm
                have hieq : i₁ = i₂ := by
                  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
                  · exact absurd hk (ne_of_lt (hPrefix i₁ i₂ hlt ha₂))
                  · exact heq
                  · exact absurd hk.symm (ne_of_lt (hPrefix i₂ i₁ hgt ha₁))
                subst hieq; rfl
              exact eS.symm.injective hq
            · intro c hac
              rw [hA_a c] at hac
              obtain ⟨r, i, hai, hrk, hvi, hdi⟩ := hFwd c hac
              let s := eS ⟨r, i⟩
              have hs : eS.symm s = ⟨r, i⟩ := eS.symm_apply_apply _
              have hr1 : (eS.symm s).1.1 = r.1 := congrArg (fun q : Σ r, Fin (capR r) => q.1.1) hs
              refine ⟨s, by rw [hB_a s]; exact hai, by rw [hB_k s, hA_k c]; exact hvi, ?_⟩
              apply bitsToNat_injective
              rw [hB_v s, hA_v c, hr1]
              change r.1 + 2 ^ B_k * degS r i = kindC c + 2 ^ B_k * degC c
              rw [hrk, hdi]
            · intro s has
              rw [hB_a s, hActSSymm s] at has
              obtain ⟨c, hac, hkc, hvc, hdc⟩ := hBwd (eS.symm s).1 (eS.symm s).2 has
              refine ⟨c, by rw [hA_a c]; exact hac, by rw [hA_k c, hB_k s, hVIdSSymm s]; exact hvc, ?_⟩
              apply bitsToNat_injective
              rw [hA_v c, hB_v s, hDegSSymm s]
              change kindC c + 2 ^ B_k * degC c = (eS.symm s).1.1 + 2 ^ B_k * degS (eS.symm s).1 (eS.symm s).2
              rw [hkc, hdc]
      by_cases hg : assign = good
      · rw [if_pos hg]
        dsimp only [canonicalSeatAssignFun]
        by_cases hc : targetCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  -- Size bound
  have hS1 := le_trans (netVol_le_of_exists N hNT hEq) hNSz
  have hModSum : (∑ m : SaMod K_seat T_cells S_cap, 3 * (net m).size) =
      6 + 6 + 3 * N_mt.size + T_cells * (3 * N_le.size) + 9 * T_cells +
      (∑ r : Fin K_seat, 3 * (N_pi r).size) +
      S_cap * (3 * N_zv.size) + S_cap * (3 * N_zd.size) := by
    rw [sum_saMod (fun m => 3 * (net m).size)]
    have s1 : (∑ c : Fin T_cells, 3 * (net (.mKindLe c)).size) = T_cells * (3 * N_le.size) := by
      have : ∀ c : Fin T_cells, 3 * (net (.mKindLe c)).size = 3 * N_le.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s2 : (∑ c : Fin T_cells, 3 * (net (.mKindChk c)).size) = 9 * T_cells := by
      have : ∀ c : Fin T_cells, 3 * (net (.mKindChk c)).size = 9 := fun _ => by
        dsimp only [net, arity]; by_cases h0 : K_seat = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have s3 : (∑ s : Fin S_cap, 3 * (net (.mZeroV s)).size) = S_cap * (3 * N_zv.size) := by
      have : ∀ s : Fin S_cap, 3 * (net (.mZeroV s)).size = 3 * N_zv.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have s4 : (∑ s : Fin S_cap, 3 * (net (.mZeroD s)).size) = S_cap * (3 * N_zd.size) := by
      have : ∀ s : Fin S_cap, 3 * (net (.mZeroD s)).size = 3 * N_zd.size := fun _ => rfl
      simp_rw [this]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have sF : 3 * (net .mFalse).size = 6 := rfl
    have sT : 3 * (net .mTrue).size = 6 := rfl
    have sM : 3 * (net .mMatch).size = 3 * N_mt.size := rfl
    rw [sF, sT, sM, s1, s2, s3, s4]
  have hPIsum : (∑ r : Fin K_seat, 3 * (N_pi r).size) ≤ 3 * (3 * C_arith + 20) * (S_cap + K_seat) * (B_v + 1) := by
    calc (∑ r : Fin K_seat, 3 * (N_pi r).size)
        ≤ ∑ r : Fin K_seat, 3 * ((3 * C_arith + 20) * (capR r + 1) * (B_v + 1)) :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left 3 (hPI_spec r).2.2
      _ = 3 * (3 * C_arith + 20) * (∑ r : Fin K_seat, (capR r + 1)) * (B_v + 1) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = 3 * (3 * C_arith + 20) * (S_cap + K_seat) * (B_v + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hCardInt : Fintype.card (SaVar T_cells) = 2 + T_cells := by
    rw [Fintype.card_congr (saVarEquiv T_cells)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  exact canonicalSeatAssign_size_arith C_arith C_bs K_seat T_cells S_cap B_v B_k B_p
    N_mt.size N_le.size N_zv.size N_zd.size (∑ r : Fin K_seat, 3 * (N_pi r).size)
    (netVol K canonicalSeatAssignFun)
    (by rw [hMtSz]; exact hMtVol) (by rw [hLeSz]; exact hLe B_k) hZVSz hZDSz hPIsum
    (by rw [hModSum, hCardInt] at hS1; dsimp only [totIn, cellRecW, seatMetaW] at hS1; exact hS1)

end SimpleOmega94.StreamPack

/-! ## Section 5: Top-Level `theorem solution` -/

open SimpleOmega94

theorem solution :
    ∃ C_sp : ℕ, 1 ≤ C_sp ∧
      -- =======================================================================
      -- PART 1: Unconditional Batcher run-length expansion (`batcherRunExpandFun`)
      -- =======================================================================
      ((∀ (R_run T_buf W_tag : ℕ)
          (len : Fin R_run → ℕ) (tag : Fin R_run → (Fin W_tag → Bool)),
          let prefSum (r : Fin R_run) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
          let totLen : ℕ := ∑ r : Fin R_run, len r
          totLen ≤ T_buf →
          ∃! data : (Fin T_buf → Bool) × (Fin T_buf → (Fin W_tag → Bool)) × (Fin T_buf → ℕ),
            let act := data.1
            let tagOut := data.2.1
            let offOut := data.2.2
            ∀ pos : Fin T_buf,
              if pos.1 < totLen then
                act pos = true ∧
                ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
                  tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
              else
                act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0) ∧
       (∀ (K : Type) [Field K] (R_run T_buf B_pos W_tag : ℕ),
          T_buf < 2 ^ B_pos →
          let k : ℕ := max 1 (Nat.clog 2 (R_run + T_buf))
          let runW : ℕ := B_pos + W_tag
          let bufW : ℕ := 1 + W_tag + B_pos
          let totW : ℕ := R_run * runW + T_buf * bufW
          let batcherRunExpandFun : (Fin totW → Bool) → K := fun input =>
            let len (r : Fin R_run) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨r.1 * runW + b.1, by
                  have h1 : (r.1 + 1) * runW ≤ R_run * runW :=
                    Nat.mul_le_mul_right runW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
            let tag (r : Fin R_run) (b : Fin W_tag) : Bool :=
              input ⟨r.1 * runW + B_pos + b.1, by
                have h1 : (r.1 + 1) * runW ≤ R_run * runW :=
                  Nat.mul_le_mul_right runW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
            let act (pos : Fin T_buf) : Bool :=
              input ⟨R_run * runW + pos.1 * bufW, by
                have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                  Nat.mul_le_mul_right bufW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
              input ⟨R_run * runW + pos.1 * bufW + 1 + b.1, by
                have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                  Nat.mul_le_mul_right bufW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let offOut (pos : Fin T_buf) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + b.1, by
                  have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                    Nat.mul_le_mul_right bufW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let prefSum (r : Fin R_run) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
            let totLen : ℕ := ∑ r : Fin R_run, len r
            if totLen ≤ T_buf ∧
               (∀ pos : Fin T_buf,
                 if pos.1 < totLen then
                   act pos = true ∧
                   ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
                     tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
                 else
                   act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0)
            then 1 else 0
          netVol K batcherRunExpandFun ≤
            C_sp * 2 ^ k * (k + 1) ^ 2 * (B_pos + W_tag + k + 2))) ∧
      -- =======================================================================
      -- PART 2: Wide-chunk stream packing & unpacking (`chunkStreamPackFun`)
      -- =======================================================================
      ((∀ (D_str T_bits w_chk : ℕ),
          1 ≤ w_chk →
          let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
          ∀ (len : Fin D_str → ℕ),
            let prefLen (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
            let totBits : ℕ := ∑ d : Fin D_str, len d
            let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
            let prefChk (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
            let totChk : ℕ := ∑ d : Fin D_str, numChk d
            totBits ≤ T_bits →
            totChk ≤ K_chk ∧
            ∀ (pay : ∀ d : Fin D_str, Fin (len d) → Bool),
              ∃! data :
                  ((Fin T_bits → Bool) × (Fin T_bits → ℕ) × (Fin T_bits → ℕ) × (Fin T_bits → Bool)) ×
                  ((Fin K_chk → Bool) × (Fin K_chk → ℕ) × (Fin K_chk → ℕ) ×
                    (Fin K_chk → Fin w_chk → Bool)),
                let actBit := data.1.1
                let strBit := data.1.2.1
                let offBit := data.1.2.2.1
                let valBit := data.1.2.2.2
                let actChk := data.2.1
                let strChk := data.2.2.1
                let cidxChk := data.2.2.2.1
                let payChk := data.2.2.2.2
                (∀ pos : Fin T_bits,
                  if pos.1 < totBits then
                    actBit pos = true ∧
                    ∃ (d : Fin D_str) (hd : pos.1 - prefLen d < len d),
                      prefLen d ≤ pos.1 ∧ strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d ∧
                      valBit pos = pay d ⟨pos.1 - prefLen d, hd⟩
                  else
                    actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
                (∀ k : Fin K_chk,
                  if k.1 < totChk then
                    actChk k = true ∧
                    ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                      strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                      ∀ j : Fin w_chk,
                        if hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                          payChk k j = pay d ⟨(k.1 - prefChk d) * w_chk + j.1, hj⟩
                        else payChk k j = false
                  else
                    actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                    ∀ j : Fin w_chk, payChk k j = false)) ∧
       (∀ (K : Type) [Field K] (D_str T_bits w_chk B_s B_pos : ℕ),
          1 ≤ w_chk → D_str ≤ 2 ^ B_s → T_bits + w_chk + D_str < 2 ^ B_pos →
          let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
          let k_sp : ℕ := max 1 (Nat.clog 2 (D_str + T_bits + K_chk * w_chk))
          let bitRecW : ℕ := 1 + B_s + B_pos + 1
          let chkRecW : ℕ := 1 + B_s + B_pos + w_chk
          let totW : ℕ := D_str * B_pos + T_bits * bitRecW + K_chk * chkRecW
          let chunkStreamPackFun : (Fin totW → Bool) → K := fun input =>
            let len (d : Fin D_str) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨d.1 * B_pos + b.1, by
                  have h1 : (d.1 + 1) * B_pos ≤ D_str * B_pos :=
                    Nat.mul_le_mul_right B_pos (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW] at h1 ⊢; omega⟩
            let actBit (pos : Fin T_bits) : Bool :=
              input ⟨D_str * B_pos + pos.1 * bitRecW, by
                have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                  Nat.mul_le_mul_right bitRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let strBit (pos : Fin T_bits) : ℕ :=
              bitsToNat fun b : Fin B_s =>
                input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
                  have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                    Nat.mul_le_mul_right bitRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let offBit (pos : Fin T_bits) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
                  have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                    Nat.mul_le_mul_right bitRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let valBit (pos : Fin T_bits) : Bool :=
              input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
                have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                  Nat.mul_le_mul_right bitRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let actChk (k : Fin K_chk) : Bool :=
              input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
                have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                  Nat.mul_le_mul_right chkRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let strChk (k : Fin K_chk) : ℕ :=
              bitsToNat fun b : Fin B_s =>
                input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
                  have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                    Nat.mul_le_mul_right chkRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let cidxChk (k : Fin K_chk) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
                  have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                    Nat.mul_le_mul_right chkRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let payChk (k : Fin K_chk) (j : Fin w_chk) : Bool :=
              input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
                have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                  Nat.mul_le_mul_right chkRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let prefLen (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
            let totBits : ℕ := ∑ d : Fin D_str, len d
            let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
            let prefChk (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
            let totChk : ℕ := ∑ d : Fin D_str, numChk d
            if totBits ≤ T_bits ∧
               (∀ pos : Fin T_bits,
                 if pos.1 < totBits then
                   actBit pos = true ∧
                   ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
                     strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
                 else
                   actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
               (∀ k : Fin K_chk,
                 if k.1 < totChk then
                   actChk k = true ∧
                   ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                     strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                     ∀ j : Fin w_chk,
                       if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                         ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                           payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
                       else payChk k j = false
                 else
                   actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                   ∀ j : Fin w_chk, payChk k j = false)
            then 1 else 0
          netVol K chunkStreamPackFun ≤
            C_sp * (2 ^ k_sp * (k_sp + 1) ^ 2 * (B_s + B_pos + k_sp + 2) +
              (D_str + K_chk + 1) * (B_pos + 1) ^ 2))) ∧
      -- =======================================================================
      -- PART 3: Canonical per-kind dyadic seat assignment (`canonicalSeatAssignFun`)
      -- =======================================================================
      (∀ (K_seat : ℕ) (u_seat : Fin K_seat → ℕ),
        (∀ r : Fin K_seat, 1 ≤ u_seat r) →
        ∀ (cap T_cells B_v B_k B_p : ℕ),
          K_seat ≤ 2 ^ B_k → (∀ r : Fin K_seat, u_seat r < 2 ^ B_p) →
          let capR (r : Fin K_seat) : ℕ := cap / u_seat r
          let S_cap : ℕ := ∑ r : Fin K_seat, capR r
          let seatOff (r : Fin K_seat) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin K_seat => r'.1 < r.1), capR r'
          let k_sa : ℕ := max 1 (Nat.clog 2 (T_cells + S_cap))
          -- (3a) Unique canonical seat-meta assignment for every feasible cell-request vector
          (∀ (actC : Fin T_cells → Bool) (vIdC kindC degC : Fin T_cells → ℕ),
            (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) →
            (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true →
              vIdC c₁ = vIdC c₂ → c₁ = c₂) →
            (∑ c : Fin T_cells,
              if h : actC c = true ∧ kindC c < K_seat then u_seat ⟨kindC c, h.2⟩ else 0) ≤ cap →
            ∃! data :
                (∀ r : Fin K_seat, Fin (capR r) → Bool) ×
                (∀ r : Fin K_seat, Fin (capR r) → ℕ) ×
                (∀ r : Fin K_seat, Fin (capR r) → ℕ),
              let actS := data.1
              let vIdS := data.2.1
              let degS := data.2.2
              (∀ (r : Fin K_seat) (i : Fin (capR r)),
                actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
              (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
                actS r ⟨i.1 + 1, hi⟩ = true →
                  actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
              (∀ c : Fin T_cells, actC c = true →
                ∃ (r : Fin K_seat) (i : Fin (capR r)),
                  actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
              (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
                ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
                  vIdC c = vIdS r i ∧ degC c = degS r i)) ∧
          -- (3b) Trivalent indicator network bound
          (∀ (K : Type) [Field K],
            let cellRecW : ℕ := 1 + B_v + B_k + B_p
            let seatMetaW : ℕ := 1 + B_v + B_p
            let totIn : ℕ := T_cells * cellRecW + S_cap * seatMetaW
            let canonicalSeatAssignFun : (Fin totIn → Bool) → K := fun x =>
              let actC (c : Fin T_cells) : Bool :=
                x ⟨c.1 * cellRecW, by
                  have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                    Nat.mul_le_mul_right cellRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let vIdC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_v =>
                  x ⟨c.1 * cellRecW + 1 + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let kindC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_k =>
                  x ⟨c.1 * cellRecW + 1 + B_v + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let degC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_p =>
                  x ⟨c.1 * cellRecW + 1 + B_v + B_k + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let actS (r : Fin K_seat) (i : Fin (capR r)) : Bool :=
                x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW, by
                  have hlt : seatOff r + i.1 < S_cap := by
                    have hsplit : S_cap =
                        (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                        (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                      dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                    have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                      simpa using Finset.single_le_sum
                        (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                      dsimp only [seatOff]; rw [Finset.sum_filter]
                    have hi : i.1 < capR r := i.2
                    omega
                  have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              let vIdS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
                bitsToNat fun b : Fin B_v =>
                  x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + b.1, by
                    have hlt : seatOff r + i.1 < S_cap := by
                      have hsplit : S_cap =
                          (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                          (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                        dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                      have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                        simpa using Finset.single_le_sum
                          (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                      have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                        dsimp only [seatOff]; rw [Finset.sum_filter]
                      have hi : i.1 < capR r := i.2
                      omega
                    have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              let degS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
                bitsToNat fun b : Fin B_p =>
                  x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + B_v + b.1, by
                    have hlt : seatOff r + i.1 < S_cap := by
                      have hsplit : S_cap =
                          (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                          (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                        dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                      have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                        simpa using Finset.single_le_sum
                          (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                      have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                        dsimp only [seatOff]; rw [Finset.sum_filter]
                      have hi : i.1 < capR r := i.2
                      omega
                    have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              if (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) ∧
                 (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true →
                   vIdC c₁ = vIdC c₂ → c₁ = c₂) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)),
                   actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
                   actS r ⟨i.1 + 1, hi⟩ = true →
                     actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
                 (∀ c : Fin T_cells, actC c = true →
                   ∃ (r : Fin K_seat) (i : Fin (capR r)),
                     actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
                   ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
                     vIdC c = vIdS r i ∧ degC c = degS r i)
              then 1 else 0
            netVol K canonicalSeatAssignFun ≤
              C_sp * (2 ^ k_sa * (k_sa + 1) ^ 2 * (B_v + B_k + B_p + k_sa + 2) +
                K_seat * (B_v + 1)))) := by
  obtain ⟨C_arith, hCa1, hArith⟩ := SimpleOmega94.compression_prep.2.2.2.1
  obtain ⟨C_bs, hCbs1, _, hBatchMatch, _⟩ := SimpleOmega94.compression_batcher
  let C_sp : ℕ := 40 * C_bs + 160 * C_arith + 5000
  refine ⟨C_sp, by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro R_run T_buf W_tag len tag prefSum totLen htot
    exact StreamPack.runExpand_canonical_exists_unique R_run T_buf W_tag len tag htot
  · intro K _ R_run T_buf B_pos W_tag hBp
    have h1 := StreamPack.batcherRunExpand_bound (K := K) C_arith C_bs
      (fun B => (hArith K).1 B) (fun B => (hArith K).2.1 B) (fun a b c d => hBatchMatch K a b c d)
      R_run T_buf B_pos W_tag hBp
    refine le_trans h1 ?_
    have hC : 3 * C_bs + 12 * C_arith + 400 ≤ C_sp := by dsimp only [C_sp]; omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  · intro D_str T_bits w_chk hw K_chk len prefLen totBits numChk prefChk totChk htot
    exact ⟨StreamPack.totChk_le_K_chk hw len htot,
      fun pay => StreamPack.chunkStream_canonical_exists_unique D_str T_bits w_chk hw len htot pay⟩
  · intro K _ D_str T_bits w_chk B_s B_pos hw hBs hBpos
    exact StreamPack.chunkStreamPack_bound (K := K) C_arith C_bs
      (fun B => (hArith K).1 B) (fun B => (hArith K).2.1 B) (fun a b c d => hBatchMatch K a b c d)
      D_str T_bits w_chk B_s B_pos hw hBs hBpos
  · intro K_seat u_seat hPos cap T_cells B_v B_k B_p hBk _
    refine ⟨?_, ?_⟩
    · intro actC vIdC kindC degC hKindLt hInjV hCap
      exact StreamPack.canonicalSeatAssign_exists_unique K_seat u_seat hPos cap T_cells
        actC vIdC kindC degC hKindLt hInjV hCap
    · intro K _
      have h1 := StreamPack.canonicalSeatAssign_bound (K := K) C_arith C_bs
        (fun B => (hArith K).2.1 B) (fun a b c d => hBatchMatch K a b c d)
        K_seat u_seat cap T_cells B_v B_k B_p hBk
      refine le_trans h1 ?_
      have hC : 12 * C_bs + 20 * C_arith + 200 ≤ C_sp := by dsimp only [C_sp]; omega
      exact Nat.mul_le_mul_right _ hC
