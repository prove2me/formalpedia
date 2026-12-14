-- Prove2me | solution 1 for SimpleOmega94.compression_batcher
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T21:20:53.484385+00:00
-- url     : https://prove2.me/submissions/9944bfbd-6a07-436d-ac8a-53e76eab3b23

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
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

namespace SimpleOmega94.Batcher

/-! ## Section 1: Core Modular Compilation, Bit-Vector Utilities, and Primitive Gadgets -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _ : Fin 1, Fin d =>
        Sum.inr vp.2 = (Sum.inr b : Fin 0 ⊕ Fin d)) ⊆ {⟨0, b⟩} := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hvp ⊢
      cases vp with
      | mk v p =>
        have hv : v = 0 := Subsingleton.elim v 0
        subst hv; subst hvp; rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ y => f y

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton]
  rfl

private lemma singleVertNet_triv {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma singleVertNet_size {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    (singleVertNet d f).size = 1 + d := rfl

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x = ∑ assign : IntVar → Bool,
          ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  have hPrep3 := (SimpleOmega94.compression_prep).2.2.1
  obtain ⟨N, hDeg, hEv, hSz⟩ := hPrep3 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    rcases hDeg v with hv | ⟨r, _, _⟩
    · exact hv
    · exact r.elim0
  · intro x; simpa using hEv x
  · refine le_trans hSz (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : (net m).numVerts + (net m).numIntEdges + 3 * arity m ≤ 3 * (net m).size := by
      unfold TensorNet.size; omega
    exact h1

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type} [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    have hz : f i₀ = 0 := (h01 i₀).resolve_right hi₀
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hz

private lemma sum_ite_eq_val {K : Type} [Field K] {α : Type} {finst : Fintype α}
    (a : α) (c : K) {d : ∀ x : α, Decidable (x = a)} :
    (∑ x : α, @ite K (x = a) (d x) c 0) = c := by
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
  · intro x _ hxa; simp only [hxa, ↓reduceIte]
  · intro ha; exact absurd (@Finset.mem_univ α finst a) ha

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ}
    {f : (Fin n → Bool) → K} (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = f) :
    netVol K f ≤ N.size := by
  unfold netVol
  exact Nat.sInf_le ⟨N, hT, hE, rfl⟩

private lemma exists_trivalent_netVol {K : Type} [Field K] {n : ℕ}
    (f : (Fin n → Bool) → K)
    (hEx : ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = f) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = f ∧ N.size = netVol K f := by
  have hne : {s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = f ∧ N.size = s}.Nonempty := by
    obtain ⟨N, hT, hE⟩ := hEx; exact ⟨N.size, N, hT, hE, rfl⟩
  obtain ⟨N, hT, hE, hS⟩ := Nat.sInf_mem hne
  exact ⟨N, hT, hE, hS⟩

private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), (Fin k.1 → Bool)
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let rootNode : Node := ⟨0, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let arity : Mod → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 3) (fun _ => 1))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) =>
        singleVertNet 1 (fun a => if a 0 then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩) => fun q =>
        if q.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if q.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z) => fun _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z <;>
      · dsimp only [arity, net, Sum.elim]; exact singleVertNet_triv (by omega) _
  obtain ⟨N, hNtriv, hNeval, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hNtriv, ?_⟩
  funext x; rw [hNeval x]
  let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, x ⟨i.1, by omega⟩ = w i)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hint : (∏ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
        (net (Sum.inr (Sum.inl p))).eval
          (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h1 : ∀ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl p))).eval
            (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q)) =
          if assign (childNode p.1 p.2.1 p.2.2) =
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) then 1 else 0 := fun _ =>
        singleVertNet_eval 3 _ _
      simp_rw [h1]
      by_cases hall : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos hall]; exact Finset.prod_eq_one fun ⟨k, w, bit⟩ _ => if_pos (hall k w bit)
      · rw [if_neg hall]
        have hex : ∃ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
            assign (childNode p.1 p.2.1 p.2.2) ≠
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) := by
          by_contra hno; apply hall; intro k w bit; by_contra hne; exact hno ⟨⟨k, (w, bit)⟩, hne⟩
        obtain ⟨p, hp⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
    rw [hroot, hint]
    by_cases hgood : assign = good
    · rw [if_pos hgood]; subst hgood
      have hr : good rootNode = true := by simp [good, rootNode]
      have hi : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit; dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
          · simpa [Fin.snoc] using h ⟨k.1, by omega⟩
        · rintro ⟨hw, hbit⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq; simpa [Fin.snoc] using hbit
      rw [if_pos hr, if_pos hi, one_mul, one_mul]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hstep := singleVertNet_eval 1 (fun a => if a 0 then f z else 1)
          (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p))
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by
          simp only [good, decide_eq_true_eq]
          exact ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
        have hval : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := hstep
        rw [hval]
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
          have hnode : (⟨⟨k + 1, hkv⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ w0 bit := by
            dsimp only [childNode]; congr 1
          rw [hnode, hcond.2 ⟨k, by omega⟩ w0 bit, ih (by omega) w0]
          dsimp only [good, childNode]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨h1, h2⟩ ⟨i, hi⟩
            by_cases hlt : i < k
            · simpa [Fin.snoc, hlt, w0] using h1 ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; simpa [Fin.snoc, bit] using h2
          · intro h
            exact ⟨fun i => by simpa [Fin.snoc, i.2, w0] using h ⟨i.1, by omega⟩,
                   by simpa [Fin.snoc, bit] using h ⟨k, by omega⟩⟩
      · by_cases h1 : assign rootNode = true
        · have h2 : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h => hcond ⟨h1, h⟩
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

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
        cases a 0 <;> simp <;> omega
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

private lemma condEqVecNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + 2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + 2 * B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = true →
              ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
          then 1 else 0) ∧
      N.size ≤ 15 * (B + 1) := by
  let net : Fin B → TensorNet K 3 := fun _ =>
    singleVertNet 3 (fun a => if a 0 = true → a 1 = a 2 then 1 else 0)
  let wire : ∀ i : Fin B, Fin 3 → Empty ⊕ Fin (1 + 2 * B) := fun i q =>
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
        if x ⟨0, by omega⟩ = true →
            x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩ then 1 else 0 := fun _ _ =>
      singleVertNet_eval 3 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = true →
        ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B, ¬ (x ⟨0, by omega⟩ = true →
          x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 12 := fun _ => rfl
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_empty]
    omega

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

/-- Conditional `W`-bit vector swap: `(sw, a, b, a', b')` checks
    `a' = (if sw then b else a)` and `b' = (if sw then a else b)`. -/
private lemma condSwapVecNet_exists {K : Type} [Field K] (W : ℕ) :
    ∃ N : TensorNet K (1 + 4 * W),
      N.isTrivalent ∧
      (∀ x : Fin (1 + 4 * W) → Bool,
        let sw : Bool := x ⟨0, by omega⟩
        let a (i : Fin W) : Bool := x ⟨1 + i.1, by omega⟩
        let b (i : Fin W) : Bool := x ⟨1 + W + i.1, by omega⟩
        let a' (i : Fin W) : Bool := x ⟨1 + 2 * W + i.1, by omega⟩
        let b' (i : Fin W) : Bool := x ⟨1 + 3 * W + i.1, by omega⟩
        N.eval x =
          if (∀ i : Fin W, a' i = if sw then b i else a i) ∧
             (∀ i : Fin W, b' i = if sw then a i else b i)
          then 1 else 0) ∧
      N.size ≤ 85 * (W + 1) := by
  let IntVar := Fin W × Bool × Bool
  let Mod := Fin W × Bool × (Unit ⊕ Unit ⊕ Unit)
  let net : Mod → TensorNet K 3 := fun ⟨_, _, g⟩ =>
    match g with
    | Sum.inl () => singleVertNet 3 (fun y => if y 2 = (!y 0 && y 1) then 1 else 0)
    | Sum.inr (Sum.inl ()) => singleVertNet 3 (fun y => if y 2 = (y 0 && y 1) then 1 else 0)
    | Sum.inr (Sum.inr ()) => singleVertNet 3 (fun y => if y 2 = (y 0 || y 1) then 1 else 0)
  let wire : Mod → Fin 3 → IntVar ⊕ Fin (1 + 4 * W) := fun ⟨i, side, g⟩ q =>
    match g with
    | Sum.inl () =>
        if q.1 = 0 then Sum.inr ⟨0, by omega⟩
        else if q.1 = 1 then
          if side then Sum.inr ⟨1 + W + i.1, by omega⟩ else Sum.inr ⟨1 + i.1, by omega⟩
        else Sum.inl (i, side, false)
    | Sum.inr (Sum.inl ()) =>
        if q.1 = 0 then Sum.inr ⟨0, by omega⟩
        else if q.1 = 1 then
          if side then Sum.inr ⟨1 + i.1, by omega⟩ else Sum.inr ⟨1 + W + i.1, by omega⟩
        else Sum.inl (i, side, true)
    | Sum.inr (Sum.inr ()) =>
        if q.1 = 0 then Sum.inl (i, side, false)
        else if q.1 = 1 then Sum.inl (i, side, true)
        else
          if side then Sum.inr ⟨1 + 3 * W + i.1, by omega⟩ else Sum.inr ⟨1 + 2 * W + i.1, by omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun ⟨_, _, g⟩ => by
    rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> exact singleVertNet_triv (by omega) _
  obtain ⟨N, hT, hE, hS⟩ := compileTrivModNet IntVar Mod (fun _ => 3) net hTriv wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x]
    let sw : Bool := x ⟨0, by omega⟩
    let a (i : Fin W) : Bool := x ⟨1 + i.1, by omega⟩
    let b (i : Fin W) : Bool := x ⟨1 + W + i.1, by omega⟩
    let a' (i : Fin W) : Bool := x ⟨1 + 2 * W + i.1, by omega⟩
    let b' (i : Fin W) : Bool := x ⟨1 + 3 * W + i.1, by omega⟩
    let good : IntVar → Bool := fun ⟨i, side, which⟩ =>
      match side, which with
      | false, false => !sw && a i
      | false, true => sw && b i
      | true, false => !sw && b i
      | true, true => sw && a i
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if (∀ i : Fin W, a' i = if sw then b i else a i) ∧
             (∀ i : Fin W, b' i = if sw then a i else b i)
          then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun ⟨_, _, g⟩ => by
        rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> (dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp)
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hiff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧
           (∀ i : Fin W, a' i = if sw then b i else a i) ∧
           (∀ i : Fin W, b' i = if sw then a i else b i)) := by
        constructor
        · intro hall
          have h0 : ∀ i, assign (i, false, false) = (!sw && a i) := fun i => by
            have := hall (i, false, Sum.inl ()); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have h1 : ∀ i, assign (i, false, true) = (sw && b i) := fun i => by
            have := hall (i, false, Sum.inr (Sum.inl ())); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have h2 : ∀ i, a' i = (assign (i, false, false) || assign (i, false, true)) := fun i => by
            have := hall (i, false, Sum.inr (Sum.inr ())); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have h3 : ∀ i, assign (i, true, false) = (!sw && b i) := fun i => by
            have := hall (i, true, Sum.inl ()); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have h4 : ∀ i, assign (i, true, true) = (sw && a i) := fun i => by
            have := hall (i, true, Sum.inr (Sum.inl ())); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have h5 : ∀ i, b' i = (assign (i, true, false) || assign (i, true, true)) := fun i => by
            have := hall (i, true, Sum.inr (Sum.inr ())); dsimp only [net, wire] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          refine ⟨funext fun ⟨i, side, which⟩ => ?_, fun i => ?_, fun i => ?_⟩
          · cases side <;> cases which
            · exact h0 i
            · exact h1 i
            · exact h3 i
            · exact h4 i
          · rw [h2 i, h0 i, h1 i]; cases sw <;> simp
          · rw [h5 i, h3 i, h4 i]; cases sw <;> simp
        · rintro ⟨rfl, ha', hb'⟩ ⟨i, side, g⟩
          cases side <;> rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            change a' i = ((!sw && a i) || (sw && b i))
            rw [ha' i]; cases sw <;> simp
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            change b' i = ((!sw && b i) || (sw && a i))
            rw [hb' i]; cases sw <;> simp
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : (∀ i : Fin W, a' i = if sw then b i else a i) ∧
            (∀ i : Fin W, b' i = if sw then a i else b i)
        · rw [if_pos (hiff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hiff.mp h).1)]
    simp_rw [hprod]
    exact sum_ite_eq_val good _
  · refine le_trans hS ?_
    have hsz : ∀ m : Mod, 3 * (net m).size = 12 := fun ⟨_, _, g⟩ => by
      rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_sum, Fintype.card_unit, smul_eq_mul, IntVar, Mod]
    omega

/-- Single comparator-swap module on two `W`-bit records (`B_k ≤ W`), comparing their first
    `B_k` bits in direction `asc : Bool` and outputting `(a', b')`. -/
private lemma compSwapNet_exists {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (B_k W : ℕ) (hBW : B_k ≤ W) (asc : Bool) :
    ∃ N : TensorNet K (4 * W),
      N.isTrivalent ∧
      (∀ x : Fin (4 * W) → Bool,
        let a (i : Fin W) : Bool := x ⟨i.1, by omega⟩
        let b (i : Fin W) : Bool := x ⟨W + i.1, by omega⟩
        let a' (i : Fin W) : Bool := x ⟨2 * W + i.1, by omega⟩
        let b' (i : Fin W) : Bool := x ⟨3 * W + i.1, by omega⟩
        let ka : ℕ := bitsToNat fun i : Fin B_k => a ⟨i.1, by omega⟩
        let kb : ℕ := bitsToNat fun i : Fin B_k => b ⟨i.1, by omega⟩
        let doSwap : Bool := if asc then decide (kb < ka) else decide (ka < kb)
        N.eval x =
          if a' = (if doSwap then b else a) ∧ b' = (if doSwap then a else b)
          then 1 else 0) ∧
      N.size ≤ (3 * C_arith + 300) * (W + 1) := by
  let leF : (Fin (2 * B_k + 1) → Bool) → K := fun x =>
    if x ⟨2 * B_k, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_k => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_k => x ⟨B_k + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := exists_trivalent_netVol leF (exists_trivalent_any _ _)
  obtain ⟨N_sw, hSwT, hSwE, hSwSz⟩ := condSwapVecNet_exists (K := K) W
  -- IntVar = Fin 2: 0 = leOut, 1 = sw (= !leOut)
  -- Mod = Unit ⊕ Unit ⊕ Unit: inl () = N_le, inr (inl ()) = not-gate, inr (inr ()) = N_sw
  let Mod := Unit ⊕ Unit ⊕ Unit
  let arity : Mod → ℕ := Sum.elim (fun _ => 2 * B_k + 1) (Sum.elim (fun _ => 2) (fun _ => 1 + 4 * W))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => N_le
    | Sum.inr (Sum.inl ()) => singleVertNet 2 (fun y => if y 1 = !y 0 then 1 else 0)
    | Sum.inr (Sum.inr ()) => N_sw
  let wire : ∀ m : Mod, Fin (arity m) → Fin 2 ⊕ Fin (4 * W) := fun m =>
    match m with
    | Sum.inl () => fun p =>
        if h1 : p.1 < B_k then
          if asc then Sum.inr ⟨p.1, by omega⟩ else Sum.inr ⟨W + p.1, by omega⟩
        else if h2 : p.1 < 2 * B_k then
          if asc then Sum.inr ⟨W + (p.1 - B_k), by omega⟩ else Sum.inr ⟨p.1 - B_k, by omega⟩
        else Sum.inl ⟨0, by omega⟩
    | Sum.inr (Sum.inl ()) => fun p => if p.1 = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inl ⟨1, by omega⟩
    | Sum.inr (Sum.inr ()) => fun p =>
        if h0 : p.1 = 0 then Sum.inl ⟨1, by omega⟩ else Sum.inr ⟨p.1 - 1, by
          have hp : p.1 < 1 + 4 * W := p.2; omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩
    · exact hLeT
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
    · exact hSwT
  obtain ⟨N, hNT, hNE, hNSz⟩ := compileTrivModNet (Fin 2) Mod arity net hTriv wire
  refine ⟨N, hNT, ?_, ?_⟩
  · intro x
    rw [hNE x]
    let a (i : Fin W) : Bool := x ⟨i.1, by omega⟩
    let b (i : Fin W) : Bool := x ⟨W + i.1, by omega⟩
    let a' (i : Fin W) : Bool := x ⟨2 * W + i.1, by omega⟩
    let b' (i : Fin W) : Bool := x ⟨3 * W + i.1, by omega⟩
    let ka : ℕ := bitsToNat fun i : Fin B_k => a ⟨i.1, by omega⟩
    let kb : ℕ := bitsToNat fun i : Fin B_k => b ⟨i.1, by omega⟩
    let doSwap : Bool := if asc then decide (kb < ka) else decide (ka < kb)
    let leVal : Bool := if asc then decide (ka ≤ kb) else decide (kb ≤ ka)
    have hswEq : (!leVal) = doSwap := by
      dsimp only [leVal, doSwap]; cases asc <;> (rw [Bool.eq_iff_iff]; simp)
    let good : Fin 2 → Bool := fun j => if j.1 = 0 then leVal else doSwap
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : Fin 2 → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if a' = (if doSwap then b else a) ∧ b' = (if doSwap then a else b) then 1 else 0
        else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩
        · let f : Fin (2 * B_k + 1) → Bool := fun p => Sum.elim assign x (wire (Sum.inl ()) p)
          change N_le.eval f = 0 ∨ N_le.eval f = 1; rw [hLeE]; dsimp only [leF]; split_ifs <;> simp
        · dsimp only [net, arity, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
        · let f : Fin (1 + 4 * W) → Bool := fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr ())) p)
          change N_sw.eval f = 0 ∨ N_sw.eval f = 1; rw [hSwE f]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hm0 : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) = 1 ↔
          assign ⟨0, by omega⟩ = leVal := by
        let f : Fin (2 * B_k + 1) → Bool := fun p => Sum.elim assign x (wire (Sum.inl ()) p)
        change N_le.eval f = 1 ↔ _
        rw [hLeE]; dsimp only [leF]; rw [hite1]
        have hf0 : f ⟨2 * B_k, by omega⟩ = assign ⟨0, by omega⟩ := by
          dsimp only [f, wire]
          have h1 : ¬ (2 * B_k < B_k) := by omega
          have h2 : ¬ (2 * B_k < 2 * B_k) := by omega
          simp [h1, h2]
        have hfa : bitsToNat (fun i : Fin B_k => f ⟨i.1, by omega⟩) = if asc then ka else kb := by
          cases asc <;> (dsimp only [ka, kb, a, b]; congr 1; funext i; dsimp only [f, wire]; simp [i.2])
        have hfb : bitsToNat (fun i : Fin B_k => f ⟨B_k + i.1, by omega⟩) = if asc then kb else ka := by
          cases asc <;> (
            dsimp only [ka, kb, a, b]; congr 1; funext i; dsimp only [f, wire]
            have h1 : ¬ (B_k + i.1 < B_k) := by omega
            have h2 : B_k + i.1 < 2 * B_k := by omega
            simp [h1, h2, Nat.add_sub_cancel_left])
        rw [hf0, hfa, hfb]; cases asc <;> rfl
      have hm1 : (net (Sum.inr (Sum.inl ()))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ())) p)) = 1 ↔
          assign ⟨1, by omega⟩ = !assign ⟨0, by omega⟩ := by
        dsimp only [net, arity, wire, Sum.elim]; rw [singleVertNet_eval, hite1]
        simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Fin.val_zero]
      have hm2 : (net (Sum.inr (Sum.inr ()))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr ())) p)) = 1 ↔
          ((∀ i : Fin W, a' i = if assign ⟨1, by omega⟩ then b i else a i) ∧
           (∀ i : Fin W, b' i = if assign ⟨1, by omega⟩ then a i else b i)) := by
        let f : Fin (1 + 4 * W) → Bool := fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr ())) p)
        change N_sw.eval f = 1 ↔ _
        rw [hSwE f, hite1]
        have h0 : f ⟨0, by omega⟩ = assign ⟨1, by omega⟩ := by dsimp only [f, wire]; simp
        have h1 : ∀ i : Fin W, f ⟨1 + i.1, by omega⟩ = a i := fun i => by
          dsimp only [f, wire, a]; simp
        have h2 : ∀ i : Fin W, f ⟨1 + W + i.1, by omega⟩ = b i := fun i => by
          dsimp only [f, wire, b]
          have hne : 1 + W + i.1 ≠ 0 := by omega
          have hs : 1 + W + i.1 - 1 = W + i.1 := by omega
          simp [hne, hs]
        have h3 : ∀ i : Fin W, f ⟨1 + 2 * W + i.1, by omega⟩ = a' i := fun i => by
          dsimp only [f, wire, a']
          have hne : 1 + 2 * W + i.1 ≠ 0 := by omega
          have hs : 1 + 2 * W + i.1 - 1 = 2 * W + i.1 := by omega
          simp [hne, hs]
        have h4 : ∀ i : Fin W, f ⟨1 + 3 * W + i.1, by omega⟩ = b' i := fun i => by
          dsimp only [f, wire, b']
          have hne : 1 + 3 * W + i.1 ≠ 0 := by omega
          have hs : 1 + 3 * W + i.1 - 1 = 3 * W + i.1 := by omega
          simp [hne, hs]
        simp only [h0, h1, h2, h3, h4]
      have hiff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ a' = (if doSwap then b else a) ∧ b' = (if doSwap then a else b)) := by
        constructor
        · intro hall
          have ha0 := hm0.mp (hall (Sum.inl ()))
          have ha1 := hm1.mp (hall (Sum.inr (Sum.inl ())))
          rw [ha0, hswEq] at ha1
          have hsw := hm2.mp (hall (Sum.inr (Sum.inr ())))
          rw [ha1] at hsw
          refine ⟨funext fun j => ?_, funext fun i => ?_, funext fun i => ?_⟩
          · fin_cases j
            · exact ha0
            · exact ha1
          · rw [hsw.1 i]; cases doSwap <;> rfl
          · rw [hsw.2 i]; cases doSwap <;> rfl
        · rintro ⟨rfl, ha', hb'⟩ m
          rcases m with ⟨⟩ | ⟨⟩ | ⟨⟩
          · exact hm0.mpr rfl
          · exact hm1.mpr (by dsimp only [good]; exact hswEq.symm)
          · exact hm2.mpr ⟨fun i => by
                dsimp only [good]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
                rw [ha']; cases doSwap <;> rfl,
              fun i => by
                dsimp only [good]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
                rw [hb']; cases doSwap <;> rfl⟩
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : a' = (if doSwap then b else a) ∧ b' = (if doSwap then a else b)
        · rw [if_pos (hiff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hiff.mp h).1)]
    simp_rw [hprod]
    exact sum_ite_eq_val good _
  · refine le_trans hNSz ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Fintype.card_fin]
    change 3 * N_le.size + (9 + 3 * N_sw.size) + 2 + 4 * W ≤ _
    have h0 : 3 * N_le.size ≤ 3 * (C_arith * (B_k + 1)) := by
      rw [hLeSz]; exact Nat.mul_le_mul_left 3 (hLe B_k)
    have h0' : 3 * (C_arith * (B_k + 1)) ≤ 3 * C_arith * (W + 1) := by
      have := Nat.mul_le_mul_left (3 * C_arith) (by omega : B_k + 1 ≤ W + 1)
      linarith
    have hR : (3 * C_arith + 300) * (W + 1) = 3 * C_arith * (W + 1) + 300 * (W + 1) := by ring
    rw [hR]; omega

/-! ## Section 2: Pure Combinatorial Batcher Bitonic Sorting Network (0-1 Principle) -/

private structure Comp (N : ℕ) where
  i : Fin N
  j : Fin N
  hij : i.1 < j.1
  asc : Bool

private def applyComp {N : ℕ} {α : Type} (key : α → ℕ) (c : Comp N) (arr : Fin N → α) :
    Fin N → α :=
  let doSwap : Bool :=
    if c.asc then decide (key (arr c.j) < key (arr c.i))
    else decide (key (arr c.i) < key (arr c.j))
  if doSwap then fun p => arr (Equiv.swap c.i c.j p) else arr

private def applyNet {N : ℕ} {α : Type} (key : α → ℕ) (cs : List (Comp N)) (arr : Fin N → α) :
    Fin N → α :=
  cs.foldl (fun a c => applyComp key c a) arr

private lemma applyComp_perm {N : ℕ} {α : Type} (key : α → ℕ) (c : Comp N) (arr : Fin N → α) :
    ∃ σ : Fin N ≃ Fin N, applyComp key c arr = arr ∘ σ := by
  unfold applyComp
  by_cases hs : (if c.asc then decide (key (arr c.j) < key (arr c.i))
                 else decide (key (arr c.i) < key (arr c.j))) = true
  · exact ⟨Equiv.swap c.i c.j, if_pos hs⟩
  · exact ⟨Equiv.refl _, if_neg hs⟩

private lemma applyNet_perm {N : ℕ} {α : Type} (key : α → ℕ) (cs : List (Comp N)) (arr : Fin N → α) :
    ∃ π : Fin N ≃ Fin N, applyNet key cs arr = arr ∘ π := by
  induction cs generalizing arr with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons c cs ih =>
    obtain ⟨σ, hσ⟩ := applyComp_perm key c arr
    obtain ⟨π, hπ⟩ := ih (applyComp key c arr)
    refine ⟨π.trans σ, ?_⟩
    simp only [applyNet, List.foldl_cons] at hπ ⊢
    rw [hπ, hσ]; rfl

private lemma applyNet_append {N : ℕ} {α : Type} (key : α → ℕ) (l₁ l₂ : List (Comp N))
    (arr : Fin N → α) :
    applyNet key (l₁ ++ l₂) arr = applyNet key l₂ (applyNet key l₁ arr) :=
  List.foldl_append

private def boolKey (b : Bool) : ℕ := if b then 1 else 0

private lemma applyComp_map_bool {N : ℕ} {α : Type} (key : α → ℕ) (t : ℕ)
    (c : Comp N) (arr : Fin N → α) (p : Fin N) :
    decide (t ≤ key (applyComp key c arr p)) =
      applyComp boolKey c (fun q => decide (t ≤ key (arr q))) p := by
  have hne : c.i ≠ c.j := fun h => by have := c.hij; rw [h] at this; omega
  unfold applyComp boolKey
  by_cases hp1 : p = c.i
  · subst hp1
    cases hasc : c.asc <;> (
      simp only [↓reduceIte]
      by_cases h1 : t ≤ key (arr c.i) <;> by_cases h2 : t ≤ key (arr c.j) <;>
        simp [h1, h2, Equiv.swap_apply_left] <;> split_ifs <;> simp_all <;> omega)
  · by_cases hp2 : p = c.j
    · subst hp2
      cases hasc : c.asc <;> (
        simp only [↓reduceIte]
        by_cases h1 : t ≤ key (arr c.i) <;> by_cases h2 : t ≤ key (arr c.j) <;>
          simp [h1, h2, Equiv.swap_apply_right] <;> split_ifs <;> simp_all <;> omega)
    · split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hp1 hp2]

private lemma applyNet_map_bool {N : ℕ} {α : Type} (key : α → ℕ) (t : ℕ)
    (cs : List (Comp N)) (arr : Fin N → α) :
    (fun p => decide (t ≤ key (applyNet key cs arr p))) =
      applyNet boolKey cs (fun q => decide (t ≤ key (arr q))) := by
  induction cs generalizing arr with
  | nil => rfl
  | cons c cs ih =>
    have hstep : (fun q => decide (t ≤ key (applyComp key c arr q))) =
        applyComp boolKey c (fun q => decide (t ≤ key (arr q))) :=
      funext fun p => applyComp_map_bool key t c arr p
    change (fun p => decide (t ≤ key (applyNet key cs (applyComp key c arr) p))) =
        applyNet boolKey cs (applyComp boolKey c (fun q => decide (t ≤ key (arr q))))
    rw [← hstep]
    exact ih (applyComp key c arr)

private lemma applyComp_bool_vals {N : ℕ} (c : Comp N) (b : Fin N → Bool) :
    applyComp boolKey c b c.i = (if c.asc then (b c.i && b c.j) else (b c.i || b c.j)) ∧
    applyComp boolKey c b c.j = (if c.asc then (b c.i || b c.j) else (b c.i && b c.j)) ∧
    ∀ p : Fin N, p ≠ c.i → p ≠ c.j → applyComp boolKey c b p = b p := by
  unfold applyComp boolKey
  refine ⟨?_, ?_, ?_⟩
  · cases h1 : b c.i <;> cases h2 : b c.j <;> cases h3 : c.asc <;>
      simp [h1, h2, Equiv.swap_apply_left]
  · cases h1 : b c.i <;> cases h2 : b c.j <;> cases h3 : c.asc <;>
      simp [h1, h2, Equiv.swap_apply_right]
  · intro p hp1 hp2; split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hp1 hp2]

private def liftCompLeft {k : ℕ} (c : Comp (2 ^ k)) : Comp (2 ^ (k + 1)) where
  i := ⟨c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩
  j := ⟨c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩
  hij := c.hij
  asc := c.asc

private def liftCompRight {k : ℕ} (c : Comp (2 ^ k)) : Comp (2 ^ (k + 1)) where
  i := ⟨2 ^ k + c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩
  j := ⟨2 ^ k + c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩
  hij := by dsimp only; have := c.hij; omega
  asc := c.asc

private def liftNetLeft {k : ℕ} (cs : List (Comp (2 ^ k))) : List (Comp (2 ^ (k + 1))) :=
  cs.map liftCompLeft

private def liftNetRight {k : ℕ} (cs : List (Comp (2 ^ k))) : List (Comp (2 ^ (k + 1))) :=
  cs.map liftCompRight

private lemma applyNet_liftNetLeft {k : ℕ} {α : Type} (key : α → ℕ)
    (cs : List (Comp (2 ^ k))) (arr : Fin (2 ^ (k + 1)) → α) :
    (∀ p : Fin (2 ^ k),
      applyNet key (liftNetLeft cs) arr ⟨p.1, by rw [pow_succ]; omega⟩ =
        applyNet key cs (fun q : Fin (2 ^ k) => arr ⟨q.1, by rw [pow_succ]; omega⟩) p) ∧
    (∀ p : Fin (2 ^ k),
      applyNet key (liftNetLeft cs) arr ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        arr ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩) := by
  induction cs generalizing arr with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    simp only [liftNetLeft, List.map_cons, applyNet, List.foldl_cons] at ih ⊢
    have hL : (fun q : Fin (2 ^ k) =>
        applyComp key (liftCompLeft c) arr ⟨q.1, by rw [pow_succ]; omega⟩) =
        applyComp key c (fun q : Fin (2 ^ k) => arr ⟨q.1, by rw [pow_succ]; omega⟩) := by
      funext q; unfold applyComp liftCompLeft; dsimp only
      by_cases hs : (if c.asc = true then decide (key (arr ⟨c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩) < key (arr ⟨c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩))
                     else decide (key (arr ⟨c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩) < key (arr ⟨c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩))) = true
      · rw [if_pos hs, if_pos hs]
        by_cases h1 : q = c.i
        · subst h1; simp [Equiv.swap_apply_left]
        · by_cases h2 : q = c.j
          · subst h2; simp [Equiv.swap_apply_right]
          · have h1' : (⟨q.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩ :=
              fun h => h1 (Fin.ext (by have := congrArg Fin.val h; exact this))
            have h2' : (⟨q.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩ :=
              fun h => h2 (Fin.ext (by have := congrArg Fin.val h; exact this))
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [if_neg hs, if_neg hs]
    have hR : ∀ p : Fin (2 ^ k),
        applyComp key (liftCompLeft c) arr ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        arr ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ := by
      intro p; unfold applyComp liftCompLeft; dsimp only
      have h1 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; have := c.i.2; omega
      have h2 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; have := c.j.2; omega
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    obtain ⟨ih1, ih2⟩ := ih (applyComp key (liftCompLeft c) arr)
    refine ⟨fun p => ?_, fun p => ?_⟩
    · rw [ih1 p, hL]
    · rw [ih2 p, hR p]

private lemma applyNet_liftNetRight {k : ℕ} {α : Type} (key : α → ℕ)
    (cs : List (Comp (2 ^ k))) (arr : Fin (2 ^ (k + 1)) → α) :
    (∀ p : Fin (2 ^ k),
      applyNet key (liftNetRight cs) arr ⟨p.1, by rw [pow_succ]; omega⟩ =
        arr ⟨p.1, by rw [pow_succ]; omega⟩) ∧
    (∀ p : Fin (2 ^ k),
      applyNet key (liftNetRight cs) arr ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        applyNet key cs (fun q : Fin (2 ^ k) => arr ⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩) p) := by
  induction cs generalizing arr with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    simp only [liftNetRight, List.map_cons, applyNet, List.foldl_cons] at ih ⊢
    have hL : ∀ p : Fin (2 ^ k),
        applyComp key (liftCompRight c) arr ⟨p.1, by rw [pow_succ]; omega⟩ =
        arr ⟨p.1, by rw [pow_succ]; omega⟩ := by
      intro p; unfold applyComp liftCompRight; dsimp only
      have h1 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 ^ k + c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; have := p.2; omega
      have h2 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 ^ k + c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; have := p.2; omega
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hR : (fun q : Fin (2 ^ k) =>
        applyComp key (liftCompRight c) arr ⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩) =
        applyComp key c (fun q : Fin (2 ^ k) => arr ⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩) := by
      funext q; unfold applyComp liftCompRight; dsimp only
      by_cases hs : (if c.asc = true then decide (key (arr ⟨2 ^ k + c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩) < key (arr ⟨2 ^ k + c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩))
                     else decide (key (arr ⟨2 ^ k + c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩) < key (arr ⟨2 ^ k + c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩))) = true
      · rw [if_pos hs, if_pos hs]
        by_cases h1 : q = c.i
        · subst h1; simp [Equiv.swap_apply_left]
        · by_cases h2 : q = c.j
          · subst h2; simp [Equiv.swap_apply_right]
          · have h1' : (⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 ^ k + c.i.1, by rw [pow_succ]; have := c.i.2; omega⟩ :=
              fun h => h1 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            have h2' : (⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 ^ k + c.j.1, by rw [pow_succ]; have := c.j.2; omega⟩ :=
              fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [if_neg hs, if_neg hs]
    obtain ⟨ih1, ih2⟩ := ih (applyComp key (liftCompRight c) arr)
    refine ⟨fun p => ?_, fun p => ?_⟩
    · rw [ih1 p, hL p]
    · rw [ih2 p, hR]

private def halfCleaner (k : ℕ) (asc : Bool) : List (Comp (2 ^ (k + 1))) :=
  List.ofFn fun i : Fin (2 ^ k) =>
    { i := ⟨i.1, by rw [pow_succ]; omega⟩
      j := ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
      hij := by dsimp only; have := Nat.two_pow_pos k; omega
      asc := asc }

private lemma halfCleaner_bool_eval (k : ℕ) (asc : Bool) (b : Fin (2 ^ (k + 1)) → Bool) :
    ∀ p : Fin (2 ^ k),
      applyNet boolKey (halfCleaner k asc) b ⟨p.1, by rw [pow_succ]; omega⟩ =
        (if asc then (b ⟨p.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)
         else (b ⟨p.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)) ∧
      applyNet boolKey (halfCleaner k asc) b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        (if asc then (b ⟨p.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)
         else (b ⟨p.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ 2 ^ k),
      let cs : List (Comp (2 ^ (k + 1))) :=
        List.ofFn fun i : Fin m =>
          { i := ⟨i.1, by rw [pow_succ]; omega⟩
            j := ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
            hij := by dsimp only; have := Nat.two_pow_pos k; omega
            asc := asc }
      ∀ p : Fin (2 ^ k),
        if p.1 < m then
          applyNet boolKey cs b ⟨p.1, by rw [pow_succ]; omega⟩ =
            (if asc then (b ⟨p.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)
             else (b ⟨p.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)) ∧
          applyNet boolKey cs b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
            (if asc then (b ⟨p.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩)
             else (b ⟨p.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩))
        else
          applyNet boolKey cs b ⟨p.1, by rw [pow_succ]; omega⟩ = b ⟨p.1, by rw [pow_succ]; omega⟩ ∧
          applyNet boolKey cs b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ = b ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ := by
    intro m hm
    induction m with
    | zero =>
      intro cs p; simp [cs, applyNet]
    | succ m ih =>
      let cLast : Comp (2 ^ (k + 1)) :=
        { i := ⟨m, by rw [pow_succ]; omega⟩
          j := ⟨2 ^ k + m, by rw [pow_succ]; omega⟩
          hij := by dsimp only; have := Nat.two_pow_pos k; omega
          asc := asc }
      have hlist : (List.ofFn fun i : Fin (m + 1) =>
          ({ i := ⟨i.1, by rw [pow_succ]; omega⟩
             j := ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
             hij := by dsimp only; have := Nat.two_pow_pos k; omega
             asc := asc } : Comp (2 ^ (k + 1)))) =
          (List.ofFn fun i : Fin m =>
            ({ i := ⟨i.1, by rw [pow_succ]; omega⟩
               j := ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
               hij := by dsimp only; have := Nat.two_pow_pos k; omega
               asc := asc } : Comp (2 ^ (k + 1)))) ++ [cLast] := by
        rw [List.ofFn_succ']
        simp [cLast]
      intro cs p
      dsimp only [cs]
      rw [hlist, applyNet_append]
      have hsingle : ∀ a, applyNet boolKey [cLast] a = applyComp boolKey cLast a := fun _ => rfl
      rw [hsingle]
      have hih := ih (by omega)
      have hvals := applyComp_bool_vals cLast
        (applyNet boolKey (List.ofFn fun i : Fin m =>
          ({ i := ⟨i.1, by rw [pow_succ]; omega⟩
             j := ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
             hij := by dsimp only; have := Nat.two_pow_pos k; omega
             asc := asc } : Comp (2 ^ (k + 1)))) b)
      by_cases hpm : p.1 < m
      · rw [if_pos (by omega : p.1 < m + 1)]
        have hp_prev := hih p; rw [if_pos hpm] at hp_prev
        have h1 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.i := by
          intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
        have h2 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.j := by
          intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; have := p.2; omega
        have h3 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.i := by
          intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
        have h4 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.j := by
          intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
        rw [hvals.2.2 _ h1 h2, hvals.2.2 _ h3 h4]
        exact hp_prev
      · by_cases hpeq : p.1 = m
        · rw [if_pos (by omega : p.1 < m + 1)]
          have hp_prev := hih p; rw [if_neg hpm] at hp_prev
          have hi_eq : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) = cLast.i := Fin.ext hpeq
          have hj_eq : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) = cLast.j :=
            Fin.ext (by dsimp only [cLast]; omega)
          rw [hi_eq, hj_eq, hvals.1, hvals.2.1, ← hi_eq, ← hj_eq]
          change (if asc then _ else _) = _ ∧ (if asc then _ else _) = _
          rw [hp_prev.1, hp_prev.2]
          exact ⟨rfl, rfl⟩
        · rw [if_neg (by omega : ¬ (p.1 < m + 1))]
          have hp_prev := hih p; rw [if_neg hpm] at hp_prev
          have h1 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.i := by
            intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
          have h2 : (⟨p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.j := by
            intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; have := p.2; omega
          have h3 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.i := by
            intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
          have h4 : (⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) ≠ cLast.j := by
            intro h; have := congrArg Fin.val h; dsimp only [cLast] at this; omega
          rw [hvals.2.2 _ h1 h2, hvals.2.2 _ h3 h4]
          exact hp_prev
  intro p
  have hfull := hprefix (2 ^ k) le_rfl p
  rw [if_pos p.2] at hfull
  exact hfull

private def IsBoolBitonic {N : ℕ} (b : Fin N → Bool) : Prop :=
  (∃ l r : ℕ, l ≤ r ∧ r ≤ N ∧ ∀ i : Fin N, b i = true ↔ l ≤ i.1 ∧ i.1 < r) ∨
  (∃ l r : ℕ, l ≤ r ∧ r ≤ N ∧ ∀ i : Fin N, b i = false ↔ l ≤ i.1 ∧ i.1 < r)

private def IsBoolSorted {N : ℕ} (asc : Bool) (b : Fin N → Bool) : Prop :=
  ∀ i j : Fin N, i.1 ≤ j.1 →
    if asc then (b i = true → b j = true) else (b j = true → b i = true)

private lemma isBoolBitonic_const {N : ℕ} (v : Bool) : IsBoolBitonic (fun _ : Fin N => v) := by
  cases v
  · left; exact ⟨0, 0, le_rfl, Nat.zero_le _, fun _ => by simp⟩
  · right; exact ⟨0, 0, le_rfl, Nat.zero_le _, fun _ => by simp⟩

private lemma isBoolBitonic_not {N : ℕ} {b : Fin N → Bool} (hb : IsBoolBitonic b) :
    IsBoolBitonic (fun i => !b i) := by
  rcases hb with ⟨l, r, hlr, hrN, h⟩ | ⟨l, r, hlr, hrN, h⟩
  · right; exact ⟨l, r, hlr, hrN, fun i => by dsimp only; rw [← h i]; cases b i <;> simp⟩
  · left; exact ⟨l, r, hlr, hrN, fun i => by dsimp only; rw [← h i]; cases b i <;> simp⟩

private lemma halfCleaner_bool_bitonic_asc (k : ℕ) (b : Fin (2 ^ (k + 1)) → Bool)
    (hb : IsBoolBitonic b) :
    let lo : Fin (2 ^ k) → Bool := fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
    let hi : Fin (2 ^ k) → Bool := fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
    IsBoolBitonic lo ∧ IsBoolBitonic hi ∧ ((∀ i, lo i = false) ∨ (∀ i, hi i = true)) := by
  have h1case : ∀ (b : Fin (2 ^ (k + 1)) → Bool) (l r : ℕ), l ≤ r → r ≤ 2 ^ (k + 1) →
      (∀ i : Fin (2 ^ (k + 1)), b i = true ↔ l ≤ i.1 ∧ i.1 < r) →
      let lo : Fin (2 ^ k) → Bool := fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
      let hi : Fin (2 ^ k) → Bool := fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
      IsBoolBitonic lo ∧ IsBoolBitonic hi ∧ ((∀ i, lo i = false) ∨ (∀ i, hi i = true)) := by
    intro b l r hlr hrN hbT
    have hN : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hlen : r - l ≤ 2 ^ k
    · -- `lo` is all false!
      have hloF : ∀ i : Fin (2 ^ k), (b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) = false := by
        intro i; by_contra hne
        have hT := Bool.eq_true_of_not_eq_false hne
        rw [Bool.and_eq_true, hbT, hbT] at hT; dsimp only at hT; omega
      have hloBit : IsBoolBitonic (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) := by
        have : (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) = fun _ => false :=
          funext hloF
        rw [this]; exact isBoolBitonic_const false
      have hhiBit : IsBoolBitonic (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) := by
        by_cases h1 : r ≤ 2 ^ k
        · left; refine ⟨l, r, hlr, h1, fun i => ?_⟩
          rw [Bool.or_eq_true, hbT, hbT]; dsimp only; omega
        · by_cases h2 : 2 ^ k ≤ l
          · left; refine ⟨l - 2 ^ k, r - 2 ^ k, by omega, by omega, fun i => ?_⟩
            rw [Bool.or_eq_true, hbT, hbT]; dsimp only; have := i.2; omega
          · right; refine ⟨r - 2 ^ k, l, by omega, by omega, fun i => ?_⟩
            rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
            have hA := hbT ⟨i.1, by rw [pow_succ]; omega⟩
            have hB := hbT ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
            dsimp only at hA hB; simp only [ne_eq, hA, hB]; have := i.2; omega
      exact ⟨hloBit, hhiBit, Or.inl hloF⟩
    · -- `r - l > 2 ^ k`, so `hi` is all true!
      have hhiT : ∀ i : Fin (2 ^ k), (b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) = true := by
        intro i; rw [Bool.or_eq_true, hbT, hbT]; dsimp only; have := i.2; omega
      have hhiBit : IsBoolBitonic (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) := by
        have : (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) = fun _ => true :=
          funext hhiT
        rw [this]; exact isBoolBitonic_const true
      have hloBit : IsBoolBitonic (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) := by
        left; refine ⟨l, r - 2 ^ k, by omega, by omega, fun i => ?_⟩
        rw [Bool.and_eq_true, hbT, hbT]; dsimp only; have := i.2; omega
      exact ⟨hloBit, hhiBit, Or.inr hhiT⟩
  rcases hb with ⟨l, r, hlr, hrN, hbT⟩ | ⟨l, r, hlr, hrN, hbF⟩
  · exact h1case b l r hlr hrN hbT
  · -- Dual case via `b' = !b`: `lo(b) = !(hi(!b))`, `hi(b) = !(lo(!b))`!
    have hb'T : ∀ i : Fin (2 ^ (k + 1)), (!b i) = true ↔ l ≤ i.1 ∧ i.1 < r := fun i => by
      rw [← hbF i]; cases b i <;> simp
    obtain ⟨h1, h2, h3⟩ := h1case (fun i => !b i) l r hlr hrN hb'T
    have hloEq : (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) =
        fun i => !((!b ⟨i.1, by rw [pow_succ]; omega⟩) || (!b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩)) := by
      funext i; simp
    have hhiEq : (fun i : Fin (2 ^ k) => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩) =
        fun i => !((!b ⟨i.1, by rw [pow_succ]; omega⟩) && (!b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩)) := by
      funext i; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hloEq]; exact isBoolBitonic_not h2
    · rw [hhiEq]; exact isBoolBitonic_not h1
    · rcases h3 with hlo' | hhi'
      · right; intro i; dsimp only; rw [congrFun hhiEq i]; have h := hlo' i; dsimp only at h; rw [h]; rfl
      · left; intro i; dsimp only; rw [congrFun hloEq i]; have h := hhi' i; dsimp only at h; rw [h]; rfl

private def bitonicMerge : ∀ k : ℕ, Bool → List (Comp (2 ^ k))
  | 0, _ => []
  | k + 1, asc =>
      halfCleaner k asc ++ liftNetLeft (bitonicMerge k asc) ++ liftNetRight (bitonicMerge k asc)

private def bitonicSort : ∀ k : ℕ, Bool → List (Comp (2 ^ k))
  | 0, _ => []
  | k + 1, asc =>
      liftNetLeft (bitonicSort k true) ++ liftNetRight (bitonicSort k false) ++ bitonicMerge (k + 1) asc

private lemma bitonicMerge_length : ∀ (k : ℕ) (asc : Bool),
    2 * (bitonicMerge k asc).length = k * 2 ^ k
  | 0, _ => by simp [bitonicMerge]
  | k + 1, asc => by
    simp only [bitonicMerge, List.length_append, halfCleaner, List.length_ofFn,
      liftNetLeft, liftNetRight, List.length_map]
    have ih := bitonicMerge_length k asc
    rw [pow_succ]; linarith

private lemma bitonicSort_length : ∀ (k : ℕ) (asc : Bool),
    4 * (bitonicSort k asc).length = k * (k + 1) * 2 ^ k
  | 0, _ => by simp [bitonicSort]
  | k + 1, asc => by
    simp only [bitonicSort, List.length_append, liftNetLeft, liftNetRight, List.length_map]
    have ih1 := bitonicSort_length k true
    have ih2 := bitonicSort_length k false
    have hm : 2 * (bitonicMerge (k + 1) asc).length = (k + 1) * (2 ^ k * 2) := by
      rw [bitonicMerge_length (k + 1) asc, pow_succ]
    calc 4 * ((bitonicSort k true).length + (bitonicSort k false).length + (bitonicMerge (k + 1) asc).length)
        = 4 * (bitonicSort k true).length + 4 * (bitonicSort k false).length +
          2 * (2 * (bitonicMerge (k + 1) asc).length) := by ring
      _ = k * (k + 1) * 2 ^ k + k * (k + 1) * 2 ^ k + 2 * ((k + 1) * (2 ^ k * 2)) := by rw [ih1, ih2, hm]
      _ = (k + 1) * (k + 1 + 1) * (2 ^ k * 2) := by ring
      _ = (k + 1) * (k + 1 + 1) * 2 ^ (k + 1) := by rw [pow_succ]

private lemma bitonicMerge_bool_sorted : ∀ (k : ℕ) (asc : Bool) (b : Fin (2 ^ k) → Bool),
    IsBoolBitonic b → IsBoolSorted asc (applyNet boolKey (bitonicMerge k asc) b)
  | 0, asc, b, _ => fun i j _ => by
    have hi : i = j := Fin.ext (by have := i.2; have := j.2; norm_num at *)
    subst hi; cases asc <;> exact id
  | k + 1, asc, b, hb => by
    unfold bitonicMerge
    rw [applyNet_append, applyNet_append]
    set mid := applyNet boolKey (halfCleaner k asc) b
    have hmid := halfCleaner_bool_eval k asc b
    let lo0 : Fin (2 ^ k) → Bool := fun i => mid ⟨i.1, by rw [pow_succ]; omega⟩
    let hi0 : Fin (2 ^ k) → Bool := fun i => mid ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩
    have hL := applyNet_liftNetLeft boolKey (bitonicMerge k asc) mid
    have hR := applyNet_liftNetRight boolKey (bitonicMerge k asc) (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid)
    have houtL : ∀ p : Fin (2 ^ k),
        applyNet boolKey (liftNetRight (bitonicMerge k asc))
          (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) ⟨p.1, by rw [pow_succ]; omega⟩ =
        applyNet boolKey (bitonicMerge k asc) lo0 p := fun p => by
      rw [hR.1 p, hL.1 p]
    have houtR : ∀ p : Fin (2 ^ k),
        applyNet boolKey (liftNetRight (bitonicMerge k asc))
          (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        applyNet boolKey (bitonicMerge k asc) hi0 p := fun p => by
      rw [hR.2 p]; congr 1; funext q; exact hL.2 q
    obtain ⟨hbitA, hbitB, hconst⟩ := halfCleaner_bool_bitonic_asc k b hb
    have hloBit : IsBoolBitonic lo0 := by
      cases hasc : asc
      · have : lo0 = fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩ := by
          funext i; dsimp only [lo0, mid]; rw [(hmid i).1, hasc]; rfl
        rw [this]; exact hbitB
      · have : lo0 = fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩ := by
          funext i; dsimp only [lo0, mid]; rw [(hmid i).1, hasc]; rfl
        rw [this]; exact hbitA
    have hhiBit : IsBoolBitonic hi0 := by
      cases hasc : asc
      · have : hi0 = fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ && b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩ := by
          funext i; dsimp only [hi0, mid]; rw [(hmid i).2, hasc]; rfl
        rw [this]; exact hbitA
      · have : hi0 = fun i => b ⟨i.1, by rw [pow_succ]; omega⟩ || b ⟨2 ^ k + i.1, by rw [pow_succ]; omega⟩ := by
          funext i; dsimp only [hi0, mid]; rw [(hmid i).2, hasc]; rfl
        rw [this]; exact hbitB
    have hsL := bitonicMerge_bool_sorted k asc lo0 hloBit
    have hsR := bitonicMerge_bool_sorted k asc hi0 hhiBit
    obtain ⟨πL, hπL⟩ := applyNet_perm boolKey (bitonicMerge k asc) lo0
    obtain ⟨πR, hπR⟩ := applyNet_perm boolKey (bitonicMerge k asc) hi0
    intro i j hij
    have hN : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hi : i.1 < 2 ^ k
    · by_cases hj : j.1 < 2 ^ k
      · have h1 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
            (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) i =
            applyNet boolKey (bitonicMerge k asc) lo0 ⟨i.1, hi⟩ := by
          have := houtL ⟨i.1, hi⟩; exact this
        have h2 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
            (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) j =
            applyNet boolKey (bitonicMerge k asc) lo0 ⟨j.1, hj⟩ := by
          have := houtL ⟨j.1, hj⟩; exact this
        rw [h1, h2]; exact hsL ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
      · have hj' : j.1 - 2 ^ k < 2 ^ k := by have := j.2; omega
        have h1 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
            (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) i =
            applyNet boolKey (bitonicMerge k asc) lo0 ⟨i.1, hi⟩ := houtL ⟨i.1, hi⟩
        have h2 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
            (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) j =
            applyNet boolKey (bitonicMerge k asc) hi0 ⟨j.1 - 2 ^ k, hj'⟩ := by
          have hjeq : j = ⟨2 ^ k + (j.1 - 2 ^ k), by have := j.2; omega⟩ := Fin.ext (by dsimp only; omega)
          conv_lhs => rw [hjeq]
          exact houtR ⟨j.1 - 2 ^ k, hj'⟩
        rw [h1, h2, hπL, hπR]; dsimp only [Function.comp_apply]
        cases hasc : asc
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hRtrue
          rcases hconst with hF | hT
          · exfalso
            have hhi_eq := (hmid (πR ⟨j.1 - 2 ^ k, hj'⟩)).2
            dsimp only [hi0, mid] at hRtrue; rw [hhi_eq, hasc] at hRtrue
            simp only [Bool.false_eq_true, ↓reduceIte] at hRtrue
            have hF' := hF (πR ⟨j.1 - 2 ^ k, hj'⟩); dsimp only at hF'
            rw [hF'] at hRtrue; exact Bool.false_ne_true hRtrue
          · have hlo_eq := (hmid (πL ⟨i.1, hi⟩)).1
            dsimp only [lo0, mid]; rw [hlo_eq, hasc]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hT (πL ⟨i.1, hi⟩)
        · simp only [↓reduceIte]
          intro hLtrue
          rcases hconst with hF | hT
          · exfalso
            have hlo_eq := (hmid (πL ⟨i.1, hi⟩)).1
            dsimp only [lo0, mid] at hLtrue; rw [hlo_eq, hasc] at hLtrue
            simp only [↓reduceIte] at hLtrue
            have hF' := hF (πL ⟨i.1, hi⟩); dsimp only at hF'
            rw [hF'] at hLtrue; exact Bool.false_ne_true hLtrue
          · have hhi_eq := (hmid (πR ⟨j.1 - 2 ^ k, hj'⟩)).2
            dsimp only [hi0, mid]; rw [hhi_eq, hasc]; simp only [↓reduceIte]
            exact hT (πR ⟨j.1 - 2 ^ k, hj'⟩)
    · have hi' : i.1 - 2 ^ k < 2 ^ k := by have := i.2; omega
      have hj' : j.1 - 2 ^ k < 2 ^ k := by have := j.2; omega
      have h1 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
          (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) i =
          applyNet boolKey (bitonicMerge k asc) hi0 ⟨i.1 - 2 ^ k, hi'⟩ := by
        have hieq : i = ⟨2 ^ k + (i.1 - 2 ^ k), by have := i.2; omega⟩ := Fin.ext (by dsimp only; omega)
        conv_lhs => rw [hieq]
        exact houtR ⟨i.1 - 2 ^ k, hi'⟩
      have h2 : applyNet boolKey (liftNetRight (bitonicMerge k asc))
          (applyNet boolKey (liftNetLeft (bitonicMerge k asc)) mid) j =
          applyNet boolKey (bitonicMerge k asc) hi0 ⟨j.1 - 2 ^ k, hj'⟩ := by
        have hjeq : j = ⟨2 ^ k + (j.1 - 2 ^ k), by have := j.2; omega⟩ := Fin.ext (by dsimp only; omega)
        conv_lhs => rw [hjeq]
        exact houtR ⟨j.1 - 2 ^ k, hj'⟩
      rw [h1, h2]; exact hsR ⟨i.1 - 2 ^ k, hi'⟩ ⟨j.1 - 2 ^ k, hj'⟩ (by dsimp only; omega)

private lemma bitonicSort_bool_sorted : ∀ (k : ℕ) (asc : Bool) (b : Fin (2 ^ k) → Bool),
    IsBoolSorted asc (applyNet boolKey (bitonicSort k asc) b)
  | 0, asc, b => fun i j _ => by
    have hi : i = j := Fin.ext (by have := i.2; have := j.2; norm_num at *)
    subst hi; cases asc <;> exact id
  | k + 1, asc, b => by
    unfold bitonicSort
    rw [applyNet_append, applyNet_append]
    set mid := applyNet boolKey (liftNetRight (bitonicSort k false))
      (applyNet boolKey (liftNetLeft (bitonicSort k true)) b)
    have hL := applyNet_liftNetLeft boolKey (bitonicSort k true) b
    have hR := applyNet_liftNetRight boolKey (bitonicSort k false)
      (applyNet boolKey (liftNetLeft (bitonicSort k true)) b)
    have hmidL : ∀ p : Fin (2 ^ k), mid ⟨p.1, by rw [pow_succ]; omega⟩ =
        applyNet boolKey (bitonicSort k true) (fun q => b ⟨q.1, by rw [pow_succ]; omega⟩) p := fun p => by
      dsimp only [mid]; rw [hR.1 p, hL.1 p]
    have hmidR : ∀ p : Fin (2 ^ k), mid ⟨2 ^ k + p.1, by rw [pow_succ]; omega⟩ =
        applyNet boolKey (bitonicSort k false) (fun q => b ⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩) p := fun p => by
      dsimp only [mid]; rw [hR.2 p]; congr 1; funext q; exact hL.2 q
    have hsL := bitonicSort_bool_sorted k true (fun q => b ⟨q.1, by rw [pow_succ]; omega⟩)
    have hsR := bitonicSort_bool_sorted k false (fun q => b ⟨2 ^ k + q.1, by rw [pow_succ]; omega⟩)
    -- `mid` is ascending on `[0, 2^k)` and descending on `[2^k, 2^(k+1))`, so `true`s form one interval `[l, r)`!
    have hbit : IsBoolBitonic mid := by
      left
      let S := Finset.univ.filter fun i : Fin (2 ^ (k + 1)) => mid i = true
      by_cases hne : S.Nonempty
      · let l := (S.min' hne).1
        let r := (S.max' hne).1 + 1
        refine ⟨l, r, ?_, ?_, fun i => ?_⟩
        · have := Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)
          exact le_trans this (Nat.le_succ _)
        · exact (S.max' hne).2
        · constructor
          · intro hiT
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩
            exact ⟨Finset.min'_le S i hmem, Nat.lt_succ_of_le (Finset.le_max' S i hmem)⟩
          · rintro ⟨hli, hir⟩
            have hlMem := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
            have hrMem := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
            have hN : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
            by_cases hi1 : i.1 < 2 ^ k
            · have hl1 : l < 2 ^ k := by omega
              have h1 := hsL ⟨l, hl1⟩ ⟨i.1, hi1⟩ (by dsimp only; omega)
              simp only [↓reduceIte] at h1
              have hEqL : mid ⟨l, by have := (S.min' hne).2; omega⟩ = mid (S.min' hne) := congrArg mid (Fin.ext rfl)
              have hEqI : mid i = mid ⟨i.1, by have := i.2; omega⟩ := congrArg mid (Fin.ext rfl)
              rw [hEqI, hmidL ⟨i.1, hi1⟩]
              apply h1; rw [← hmidL ⟨l, hl1⟩, hEqL]; exact hlMem
            · have hr1 : 2 ^ k ≤ (S.max' hne).1 := by dsimp only [r] at hir; omega
              have hi' : i.1 - 2 ^ k < 2 ^ k := by have := i.2; omega
              have hr' : (S.max' hne).1 - 2 ^ k < 2 ^ k := by have := (S.max' hne).2; omega
              have h1 := hsR ⟨i.1 - 2 ^ k, hi'⟩ ⟨(S.max' hne).1 - 2 ^ k, hr'⟩ (by dsimp only; dsimp only [r] at hir; omega)
              simp only [Bool.false_eq_true, ↓reduceIte] at h1
              have hEqR : mid ⟨2 ^ k + ((S.max' hne).1 - 2 ^ k), by have := (S.max' hne).2; omega⟩ = mid (S.max' hne) :=
                congrArg mid (Fin.ext (by dsimp only; omega))
              have hEqI : mid i = mid ⟨2 ^ k + (i.1 - 2 ^ k), by have := i.2; omega⟩ :=
                congrArg mid (Fin.ext (by dsimp only; omega))
              rw [hEqI, hmidR ⟨i.1 - 2 ^ k, hi'⟩]
              apply h1; rw [← hmidR ⟨(S.max' hne).1 - 2 ^ k, hr'⟩, hEqR]; exact hrMem
      · refine ⟨0, 0, le_rfl, Nat.zero_le _, fun i => ?_⟩
        simp only [Nat.not_lt_zero, and_false, iff_false]
        intro hT; exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT⟩⟩
    exact bitonicMerge_bool_sorted (k + 1) asc mid hbit

private lemma bitonicSort_nat_sorted {k : ℕ} {α : Type} (key : α → ℕ) (arr : Fin (2 ^ k) → α) :
    ∃ π : Fin (2 ^ k) ≃ Fin (2 ^ k),
      applyNet key (bitonicSort k true) arr = arr ∘ π ∧
      ∀ i j : Fin (2 ^ k), i.1 ≤ j.1 → key (arr (π i)) ≤ key (arr (π j)) := by
  obtain ⟨π, hπ⟩ := applyNet_perm key (bitonicSort k true) arr
  refine ⟨π, hπ, fun i j hij => ?_⟩
  by_contra hlt
  have hgt : key (arr (π j)) < key (arr (π i)) := Nat.lt_of_not_le hlt
  let t := key (arr (π i))
  have hb := bitonicSort_bool_sorted k true (fun q => decide (t ≤ key (arr q))) i j hij
  simp only [↓reduceIte] at hb
  have hmap := applyNet_map_bool key t (bitonicSort k true) arr
  have hiT : applyNet boolKey (bitonicSort k true) (fun q => decide (t ≤ key (arr q))) i = true := by
    rw [← congrFun hmap i, hπ]; dsimp only [Function.comp_apply, t]; exact decide_eq_true le_rfl
  have hjT := hb hiT
  rw [← congrFun hmap j, hπ] at hjT; dsimp only [Function.comp_apply, t] at hjT
  have := of_decide_eq_true hjT; omega

/-! ## Section 3: Part 1 — Compiling `bitonicSort` into a Trivalent Network for `sortFun` -/

private lemma stable_sort_perm_unique {N : ℕ} (inKey : Fin N → ℕ)
    (π₁ π₂ : Fin N ≃ Fin N)
    (h1 : ∀ i j : Fin N, i < j → inKey (π₁ i) < inKey (π₁ j) ∨ (inKey (π₁ i) = inKey (π₁ j) ∧ π₁ i < π₁ j))
    (h2 : ∀ i j : Fin N, i < j → inKey (π₂ i) < inKey (π₂ j) ∨ (inKey (π₂ i) = inKey (π₂ j) ∧ π₂ i < π₂ j)) :
    π₁ = π₂ := by
  let score (a : Fin N) : ℕ := inKey a * N + a.1
  have hsc : ∀ a b : Fin N, score a < score b ↔ inKey a < inKey b ∨ (inKey a = inKey b ∧ a < b) := by
    intro a b; dsimp only [score, Fin.lt_def]; have := a.2; have := b.2
    constructor
    · intro h
      by_cases hk : inKey a < inKey b
      · exact Or.inl hk
      · by_cases heq : inKey a = inKey b
        · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
        · exfalso
          have hgt : inKey b + 1 ≤ inKey a := by omega
          have hmul := Nat.mul_le_mul_right N hgt
          rw [Nat.add_mul, one_mul] at hmul; omega
    · rintro (hk | ⟨heq, hab⟩)
      · have hmul := Nat.mul_le_mul_right N (by omega : inKey a + 1 ≤ inKey b)
        rw [Nat.add_mul, one_mul] at hmul; omega
      · rw [heq]; omega
  have hm1 : StrictMono (score ∘ π₁) := fun i j hij => (hsc _ _).mpr (h1 i j hij)
  have hm2 : StrictMono (score ∘ π₂) := fun i j hij => (hsc _ _).mpr (h2 i j hij)
  have hbij : ∀ i : Fin N, π₁ i = π₂ i := by
    intro i
    by_contra hne
    have hsc_ne : score (π₁ i) ≠ score (π₂ i) := by
      intro h; apply hne
      rcases lt_trichotomy (π₁ i) (π₂ i) with hlt | heq | hgt
      · exfalso
        have hlt' : score (π₁ i) < score (π₂ i) := by
          rcases lt_trichotomy (inKey (π₁ i)) (inKey (π₂ i)) with ha | hb | hc
          · exact (hsc _ _).mpr (Or.inl ha)
          · exact (hsc _ _).mpr (Or.inr ⟨hb, hlt⟩)
          · exfalso; have := (hsc _ _).mpr (Or.inl hc); omega
        omega
      · exact heq
      · exfalso
        have hlt' : score (π₂ i) < score (π₁ i) := by
          rcases lt_trichotomy (inKey (π₂ i)) (inKey (π₁ i)) with ha | hb | hc
          · exact (hsc _ _).mpr (Or.inl ha)
          · exact (hsc _ _).mpr (Or.inr ⟨hb, hgt⟩)
          · exfalso; have := (hsc _ _).mpr (Or.inl hc); omega
        omega
    let S (a : Fin N) := Finset.univ.filter fun b : Fin N => score b < score a
    have hcard : ∀ π : Fin N ≃ Fin N, StrictMono (score ∘ π) → ∀ idx : Fin N,
        (S (π idx)).card = idx.1 := by
      intro π hm idx
      have heq : S (π idx) = (Finset.univ.filter fun j : Fin N => j.1 < idx.1).map π.toEmbedding := by
        ext b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply]
        constructor
        · intro hlt
          refine ⟨π.symm b, ?_, π.apply_symm_apply b⟩
          by_contra hge
          have hle : idx ≤ π.symm b := Nat.le_of_not_lt hge
          have : score (π idx) ≤ score (π (π.symm b)) := hm.monotone hle
          rw [π.apply_symm_apply] at this; omega
        · rintro ⟨j, hj, rfl⟩; exact hm hj
      rw [heq, Finset.card_map]
      have hcard_lt : (Finset.univ.filter fun j : Fin N => j.1 < idx.1).card = idx.1 := by
        have hbi : Finset.univ.filter (fun j : Fin N => j.1 < idx.1) =
            Finset.univ.map ⟨fun j : Fin idx.1 => ⟨j.1, lt_trans j.2 idx.2⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun h => ⟨⟨j.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
        rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcard_lt
    have hc1 := hcard π₁ hm1 i
    have hc2 := hcard π₂ hm2 i
    rcases lt_or_gt_of_ne hsc_ne with hlt | hgt
    · have hsub : S (π₁ i) ⊂ S (π₂ i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans (Finset.mem_filter.mp hb).2 hlt⟩, fun heq => ?_⟩
        have hmem : π₁ i ∈ S (π₂ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← heq] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
    · have hsub : S (π₂ i) ⊂ S (π₁ i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans (Finset.mem_filter.mp hb).2 hgt⟩, fun heq => ?_⟩
        have hmem : π₂ i ∈ S (π₁ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [← heq] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
  exact Equiv.ext hbij

/-- Wire tracker across `t ≤ cs.length` comparator steps. -/
private def compTrackWire {k W nExt : ℕ} (cs : List (Comp (2 ^ k)))
    (initW : Fin (2 ^ k) → Fin W → (Unit ⊕ Unit ⊕ (Fin cs.length × Fin 2 × Fin W)) ⊕ Fin nExt) :
    (t : ℕ) → t ≤ cs.length → Fin (2 ^ k) → Fin W →
      (Unit ⊕ Unit ⊕ (Fin cs.length × Fin 2 × Fin W)) ⊕ Fin nExt
  | 0, _, p, b => initW p b
  | t + 1, ht, p, b =>
      let c := cs[t]'(by omega)
      if p = c.i then Sum.inl (Sum.inr (Sum.inr (⟨t, by omega⟩, ⟨0, by omega⟩, b)))
      else if p = c.j then Sum.inl (Sum.inr (Sum.inr (⟨t, by omega⟩, ⟨1, by omega⟩, b)))
      else compTrackWire cs initW t (by omega) p b

/-- Part 1: Deterministic Batcher bitonic sorting bound on `sortFun K k lkey v`. -/
private lemma batcher_sortFun_bound {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (k lkey v : ℕ) :
    netVol K (sortFun K k lkey v) ≤
      (9 * C_arith + 1000) * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 1) := by
  let cs := bitonicSort k true
  let M := cs.length
  let B_k := k + lkey
  let W := k + lkey + v
  let nExt := 2 ^ k * (2 * (lkey + v))
  let IntVar := Unit ⊕ Unit ⊕ (Fin M × Fin 2 × Fin W)
  let Mod := Unit ⊕ Unit ⊕ Fin M ⊕ (Fin (2 ^ k) × Fin (lkey + v))
  let vF : IntVar := Sum.inl ()
  let vT : IntVar := Sum.inr (Sum.inl ())
  let vOut (t : Fin M) (s : Fin 2) (b : Fin W) : IntVar := Sum.inr (Sum.inr (t, s, b))
  let initW (p : Fin (2 ^ k)) (b : Fin W) : IntVar ⊕ Fin nExt :=
    if hb : b.1 < k then
      if Nat.testBit p.1 b.1 then Sum.inl vT else Sum.inl vF
    else
      Sum.inr (finProdFinEquiv (p, ⟨b.1 - k, by dsimp only [W] at b; omega⟩))
  let curW (t : ℕ) (ht : t ≤ M) (p : Fin (2 ^ k)) (b : Fin W) : IntVar ⊕ Fin nExt :=
    compTrackWire cs initW t ht p b
  obtain ⟨N_asc, hAscT, hAscE, hAscSz⟩ := compSwapNet_exists (K := K) C_arith hCa hLe B_k W (by omega) true
  obtain ⟨N_desc, hDescT, hDescE, hDescSz⟩ := compSwapNet_exists (K := K) C_arith hCa hLe B_k W (by omega) false
  let arity : Mod → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 4 * W) (fun _ => 2)))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl ()) => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl t)) => if (cs[t.1]'t.2).asc then N_asc else N_desc
    | Sum.inr (Sum.inr (Sum.inr _)) => singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl vF
    | Sum.inr (Sum.inl ()) => fun _ => Sum.inl vT
    | Sum.inr (Sum.inr (Sum.inl t)) => fun q =>
        let c := cs[t.1]'t.2
        if h1 : q.1 < W then curW t.1 (le_of_lt t.2) c.i ⟨q.1, h1⟩
        else if h2 : q.1 < 2 * W then curW t.1 (le_of_lt t.2) c.j ⟨q.1 - W, by omega⟩
        else if h3 : q.1 < 3 * W then Sum.inl (vOut t ⟨0, by omega⟩ ⟨q.1 - 2 * W, by omega⟩)
        else Sum.inl (vOut t ⟨1, by omega⟩ ⟨q.1 - 3 * W, by have hq : q.1 < 4 * W := q.2; omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (p, b))) => fun q =>
        if q.1 = 0 then curW M le_rfl p ⟨k + b.1, by dsimp only [W]; omega⟩
        else Sum.inr (finProdFinEquiv (p, ⟨lkey + v + b.1, by omega⟩))
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨⟩ | t | ⟨p, b⟩
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity, Sum.elim]; split_ifs <;> assumption
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
  obtain ⟨N, hNT, hNE, hNSz⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  have hEq : N.eval = sortFun K k lkey v := by
    funext x
    rw [hNE x]
    let inRec (p : Fin (2 ^ k)) (b : Fin (lkey + v)) : Bool :=
      x (finProdFinEquiv (p, ⟨b.1, by omega⟩))
    let outRec (p : Fin (2 ^ k)) (b : Fin (lkey + v)) : Bool :=
      x (finProdFinEquiv (p, ⟨lkey + v + b.1, by omega⟩))
    let inKey (p : Fin (2 ^ k)) : ℕ := bitsToNat fun b : Fin lkey => inRec p ⟨b.1, by omega⟩
    let initArr (p : Fin (2 ^ k)) (b : Fin W) : Bool :=
      if hb : b.1 < k then Nat.testBit p.1 b.1
      else inRec p ⟨b.1 - k, by dsimp only [W] at b; omega⟩
    let recKey (r : Fin W → Bool) : ℕ := bitsToNat fun b : Fin B_k => r ⟨b.1, by omega⟩
    let stateAt (t : ℕ) : Fin (2 ^ k) → (Fin W → Bool) :=
      applyNet recKey (cs.take t) initArr
    let good : IntVar → Bool := fun u =>
      match u with
      | Sum.inl () => false
      | Sum.inr (Sum.inl ()) => true
      | Sum.inr (Sum.inr (t, s, b)) =>
          let c := cs[t.1]'t.2
          if s.1 = 0 then stateAt (t.1 + 1) c.i b else stateAt (t.1 + 1) c.j b
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hStepEq : ∀ (t : Fin M),
        stateAt (t.1 + 1) = applyComp recKey (cs[t.1]'t.2) (stateAt t.1) := fun t => by
      dsimp only [stateAt]
      rw [List.take_succ_eq_append_getElem t.2, applyNet_append]
      simp [applyNet]
    have hGoodTrack : ∀ (t : ℕ) (ht : t ≤ M) (p : Fin (2 ^ k)) (b : Fin W),
        Sum.elim good x (curW t ht p b) = stateAt t p b := by
      intro t
      induction t with
      | zero =>
        intro _ p b
        dsimp only [curW, compTrackWire, initW, stateAt, initArr, applyNet, List.take_zero]
        rw [List.foldl_nil]
        by_cases hb : b.1 < k
        · simp only [hb, ↓reduceDIte]; split_ifs with htb <;> simp [good, vT, vF, htb]
        · simp only [hb, ↓reduceDIte, Sum.elim_inr]; rfl
      | succ t ih =>
        intro ht p b
        dsimp only [curW, compTrackWire]
        have hstep := hStepEq ⟨t, by omega⟩
        by_cases h1 : p = (cs[t]'(by omega)).i
        · rw [if_pos h1, h1]; rfl
        · by_cases h2 : p = (cs[t]'(by omega)).j
          · rw [if_neg h1, if_pos h2, h2]; rfl
          · rw [if_neg h1, if_neg h2, ih (by omega) p b, hstep]
            unfold applyComp; dsimp only
            split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hInitKey : ∀ p : Fin (2 ^ k), recKey (initArr p) = p.1 + 2 ^ k * inKey p := fun p => by
      dsimp only [recKey]
      have hcat := bitsToNat_concat (B1 := k) (B2 := lkey) (fun b : Fin B_k => initArr p ⟨b.1, by omega⟩)
      rw [hcat]
      congr 1
      · have hfun : (fun i : Fin k => initArr p ⟨i.1, by omega⟩) = fun i => Nat.testBit p.1 i.1 := by
          funext i; dsimp only [initArr]; simp [i.2]
        rw [hfun, bitsToNat_natToBits p.2]
      · congr 1; unfold inKey; congr 1; funext j; dsimp only [initArr]
        have hnk : ¬ (k + j.1 < k) := by omega
        simp [hnk]
    have hFinalSpec : (∀ p : Fin (2 ^ k), ∀ b : Fin (lkey + v),
        stateAt M p ⟨k + b.1, by dsimp only [W]; omega⟩ = outRec p b) ↔
        sortFun K k lkey v x = 1 := by
      have htakeM : cs.take M = cs := List.take_length
      obtain ⟨π₀, hπ₀, hmono₀⟩ := bitonicSort_nat_sorted recKey initArr
      have hstM : stateAt M = initArr ∘ π₀ := by dsimp only [stateAt]; rw [htakeM]; exact hπ₀
      have hπ₀_strict : ∀ i j : Fin (2 ^ k), i < j →
          inKey (π₀ i) < inKey (π₀ j) ∨ (inKey (π₀ i) = inKey (π₀ j) ∧ π₀ i < π₀ j) := by
        intro i j hij
        have hle := hmono₀ i j (le_of_lt hij)
        rw [hInitKey, hInitKey] at hle
        have hne : π₀ i ≠ π₀ j := fun h => ne_of_lt hij (π₀.injective h)
        have h1 : (π₀ i).1 < 2 ^ k := (π₀ i).2
        have h2 : (π₀ j).1 < 2 ^ k := (π₀ j).2
        by_cases hk : inKey (π₀ i) < inKey (π₀ j)
        · exact Or.inl hk
        · by_cases heq : inKey (π₀ i) = inKey (π₀ j)
          · rw [heq] at hle
            have hlt : (π₀ i).1 < (π₀ j).1 := by
              have : (π₀ i).1 ≠ (π₀ j).1 := fun h => hne (Fin.ext h)
              omega
            exact Or.inr ⟨heq, hlt⟩
          · exfalso
            have hmul := Nat.mul_le_mul_left (2 ^ k) (by omega : inKey (π₀ j) + 1 ≤ inKey (π₀ i))
            rw [Nat.mul_add, mul_one] at hmul; omega
      have hstRec : ∀ p : Fin (2 ^ k), ∀ b : Fin (lkey + v),
          stateAt M p ⟨k + b.1, by dsimp only [W]; omega⟩ = inRec (π₀ p) b := fun p b => by
        rw [hstM]; dsimp only [Function.comp_apply, initArr]
        have hnk : ¬ (k + b.1 < k) := by omega
        simp [hnk]
      simp_rw [hstRec]
      unfold sortFun
      rw [hite1]
      constructor
      · intro heq
        refine ⟨π₀, fun i => funext fun b => (heq i b).symm, fun i j hij => ?_⟩
        have hok : ∀ q, bitsToNat (fun b : Fin lkey => x (finProdFinEquiv (q, ⟨lkey + v + b.1, by omega⟩))) =
            inKey (π₀ q) := fun q => by
          unfold inKey; congr 1; funext b; exact (heq q ⟨b.1, by omega⟩).symm
        simpa only [hok] using hπ₀_strict i j hij
      · rintro ⟨π, hrec, hord⟩
        have hok : ∀ q, bitsToNat (fun b : Fin lkey => x (finProdFinEquiv (q, ⟨lkey + v + b.1, by omega⟩))) =
            inKey (π q) := fun q => by
          unfold inKey; congr 1; funext b; exact congrFun (hrec q) ⟨b.1, by omega⟩
        have hord' : ∀ i j : Fin (2 ^ k), i < j →
            inKey (π i) < inKey (π j) ∨ (inKey (π i) = inKey (π j) ∧ π i < π j) := by
          intro i j hij; simpa only [hok] using hord i j hij
        have hπeq : π = π₀ := stable_sort_perm_unique inKey π π₀ hord' hπ₀_strict
        subst hπeq
        intro p b; exact (congrFun (hrec p) b).symm
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then sortFun K k lkey v x else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | ⟨⟩ | t | ⟨p, b⟩
        · dsimp only [net, arity, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net, arity, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
        · let f : Fin (4 * W) → Bool := fun q => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl t))) q)
          change (if (cs[t.1]'t.2).asc then N_asc else N_desc).eval f = 0 ∨
                 (if (cs[t.1]'t.2).asc then N_asc else N_desc).eval f = 1
          split_ifs with ha
          · rw [hAscE f]; split_ifs <;> simp
          · rw [hDescE f]; split_ifs <;> simp
        · dsimp only [net, arity, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ sortFun K k lkey v x = 1) := by
        constructor
        · intro hall
          have hF : assign vF = false := by
            have := hall (Sum.inl ()); dsimp only [net, arity, wire, Sum.elim] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have hT : assign vT = true := by
            have := hall (Sum.inr (Sum.inl ())); dsimp only [net, arity, wire, Sum.elim] at this
            rw [singleVertNet_eval, hite1] at this; exact this
          have hTrack : ∀ (t : ℕ) (ht : t ≤ M),
              (∀ p : Fin (2 ^ k), (fun b : Fin W => Sum.elim assign x (curW t ht p b)) = stateAt t p) ∧
              (∀ t' : Fin M, t'.1 < t → ∀ (s : Fin 2) (b : Fin W),
                assign (vOut t' s b) = good (vOut t' s b)) := by
            intro t
            induction t with
            | zero =>
              intro _
              refine ⟨fun p => funext fun b => ?_, fun t' ht' => by omega⟩
              dsimp only [curW, compTrackWire, initW, stateAt, initArr, applyNet, List.take_zero]
              rw [List.foldl_nil]
              by_cases hb : b.1 < k
              · simp only [hb, ↓reduceDIte]; split_ifs with htb <;> simp [hT, hF, htb]
              · simp only [hb, ↓reduceDIte, Sum.elim_inr]; rfl
            | succ t ih =>
              intro ht
              obtain ⟨ihTrack, ihOut⟩ := ih (by omega)
              let tf : Fin M := ⟨t, by omega⟩
              let c := cs[t]'(by omega)
              let f : Fin (4 * W) → Bool := fun q => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl tf))) q)
              have hmt := hall (Sum.inr (Sum.inr (Sum.inl tf)))
              change (if c.asc then N_asc else N_desc).eval f = 1 at hmt
              have hfa : (fun b : Fin W => f ⟨b.1, by omega⟩) = stateAt t c.i := by
                rw [← ihTrack c.i]; funext b; dsimp only [f, wire]; simp only [b.2, ↓reduceDIte]; rfl
              have hfb : (fun b : Fin W => f ⟨W + b.1, by omega⟩) = stateAt t c.j := by
                rw [← ihTrack c.j]; funext b; dsimp only [f, wire]
                have h1 : ¬ (W + b.1 < W) := by omega
                have h2 : W + b.1 < 2 * W := by omega
                simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
              have hfa' : (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) =
                  fun b => assign (vOut tf ⟨0, by omega⟩ b) := by
                funext b; dsimp only [f, wire]
                have h1 : ¬ (2 * W + b.1 < W) := by omega
                have h2 : ¬ (2 * W + b.1 < 2 * W) := by omega
                have h3 : 2 * W + b.1 < 3 * W := by omega
                have hs : 2 * W + b.1 - 2 * W = b.1 := by omega
                simp [h1, h2, h3, hs]
              have hfb' : (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) =
                  fun b => assign (vOut tf ⟨1, by omega⟩ b) := by
                funext b; dsimp only [f, wire]
                have h1 : ¬ (3 * W + b.1 < W) := by omega
                have h2 : ¬ (3 * W + b.1 < 2 * W) := by omega
                have h3 : ¬ (3 * W + b.1 < 3 * W) := by omega
                have hs : 3 * W + b.1 - 3 * W = b.1 := by omega
                simp [h1, h2, h3, hs]
              have hOutStep : (fun b : Fin W => assign (vOut tf ⟨0, by omega⟩ b)) = stateAt (t + 1) c.i ∧
                  (fun b : Fin W => assign (vOut tf ⟨1, by omega⟩ b)) = stateAt (t + 1) c.j := by
                have hstep := hStepEq tf
                cases hasc : c.asc
                · simp only [hasc, Bool.false_eq_true, ↓reduceIte] at hmt
                  rw [hDescE f, hite1] at hmt
                  have h1 := hmt.1; have h2 := hmt.2
                  change (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) = _ at h1
                  change (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) = _ at h2
                  rw [hfa', hfa, hfb] at h1; rw [hfb', hfa, hfb] at h2
                  rw [hstep]; unfold applyComp; dsimp only [tf, c] at hasc ⊢
                  simp only [hasc, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨?_, ?_⟩
                  · rw [h1]; dsimp only [recKey, c]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                    split_ifs
                    · simp [Equiv.swap_apply_left]
                    · rfl
                  · rw [h2]; dsimp only [recKey, c]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                    split_ifs
                    · simp [Equiv.swap_apply_right]
                    · rfl
                · simp only [hasc, ↓reduceIte] at hmt
                  rw [hAscE f, hite1] at hmt
                  have h1 := hmt.1; have h2 := hmt.2
                  change (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) = _ at h1
                  change (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) = _ at h2
                  rw [hfa', hfa, hfb] at h1; rw [hfb', hfa, hfb] at h2
                  rw [hstep]; unfold applyComp; dsimp only [tf, c] at hasc ⊢
                  simp only [hasc, ↓reduceIte]
                  refine ⟨?_, ?_⟩
                  · rw [h1]; dsimp only [recKey, c]; simp only [↓reduceIte, decide_eq_true_eq]
                    split_ifs
                    · simp [Equiv.swap_apply_left]
                    · rfl
                  · rw [h2]; dsimp only [recKey, c]; simp only [↓reduceIte, decide_eq_true_eq]
                    split_ifs
                    · simp [Equiv.swap_apply_right]
                    · rfl
              refine ⟨fun p => funext fun b => ?_, fun t' ht' s b => ?_⟩
              · dsimp only [curW, compTrackWire]
                by_cases hp1 : p = c.i
                · rw [if_pos hp1, hp1]; exact congrFun hOutStep.1 b
                · by_cases hp2 : p = c.j
                  · rw [if_neg hp1, if_pos hp2, hp2]; exact congrFun hOutStep.2 b
                  · rw [if_neg hp1, if_neg hp2, congrFun (ihTrack p) b, hStepEq tf]
                    unfold applyComp; dsimp only [tf, c] at hp1 hp2 ⊢
                    split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hp1 hp2]
              · by_cases hlt : t'.1 < t
                · exact ihOut t' hlt s b
                · have hteq : t' = tf := Fin.ext (by dsimp only [tf]; omega)
                  subst hteq
                  fin_cases s
                  · exact congrFun hOutStep.1 b
                  · exact congrFun hOutStep.2 b
          obtain ⟨hTrackM, hOutM⟩ := hTrack M le_rfl
          have hAss : assign = good := by
            funext u; rcases u with ⟨⟩ | ⟨⟩ | ⟨t, s, b⟩
            · exact hF
            · exact hT
            · exact hOutM t t.2 s b
          refine ⟨hAss, hFinalSpec.mp fun p b => ?_⟩
          have hm := hall (Sum.inr (Sum.inr (Sum.inr (p, b))))
          dsimp only [net, arity, wire, Sum.elim] at hm
          rw [singleVertNet_eval, hite1] at hm
          simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Sum.elim_inr] at hm
          rw [← congrFun (hTrackM p) ⟨k + b.1, by dsimp only [W]; omega⟩]; exact hm
        · rintro ⟨rfl, hSort1⟩ m
          rcases m with ⟨⟩ | ⟨⟩ | t | ⟨p, b⟩
          · dsimp only [net, arity, wire, Sum.elim]; rw [singleVertNet_eval, hite1]
          · dsimp only [net, arity, wire, Sum.elim]; rw [singleVertNet_eval, hite1]
          · let c := cs[t.1]'t.2
            let f : Fin (4 * W) → Bool := fun q => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inl t))) q)
            change (if c.asc then N_asc else N_desc).eval f = 1
            have hfa : (fun b : Fin W => f ⟨b.1, by omega⟩) = stateAt t.1 c.i := funext fun b => by
              dsimp only [f, wire]; simp only [b.2, ↓reduceDIte]; exact hGoodTrack t.1 (le_of_lt t.2) c.i b
            have hfb : (fun b : Fin W => f ⟨W + b.1, by omega⟩) = stateAt t.1 c.j := funext fun b => by
              dsimp only [f, wire]
              have h1 : ¬ (W + b.1 < W) := by omega
              have h2 : W + b.1 < 2 * W := by omega
              simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
              exact hGoodTrack t.1 (le_of_lt t.2) c.j b
            have hfa' : (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) = stateAt (t.1 + 1) c.i := funext fun b => by
              dsimp only [f, wire]
              have h1 : ¬ (2 * W + b.1 < W) := by omega
              have h2 : ¬ (2 * W + b.1 < 2 * W) := by omega
              have h3 : 2 * W + b.1 < 3 * W := by omega
              have hs : 2 * W + b.1 - 2 * W = b.1 := by omega
              simp only [h1, h2, h3, hs, ↓reduceDIte, Sum.elim_inl, good, vOut, Fin.val_zero, ↓reduceIte]; rfl
            have hfb' : (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) = stateAt (t.1 + 1) c.j := funext fun b => by
              dsimp only [f, wire]
              have h1 : ¬ (3 * W + b.1 < W) := by omega
              have h2 : ¬ (3 * W + b.1 < 2 * W) := by omega
              have h3 : ¬ (3 * W + b.1 < 3 * W) := by omega
              have hs : 3 * W + b.1 - 3 * W = b.1 := by omega
              simp only [h1, h2, h3, hs, ↓reduceDIte, Sum.elim_inl, good, vOut, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; rfl
            have hstep := hStepEq t
            cases hasc : c.asc
            · simp only [hasc, Bool.false_eq_true, ↓reduceIte]
              rw [hDescE f, hite1]
              change (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) = _ ∧
                     (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) = _
              rw [hfa', hfb', hfa, hfb, hstep]
              unfold applyComp; dsimp only [c] at hasc ⊢
              simp only [hasc, Bool.false_eq_true, ↓reduceIte]
              dsimp only [recKey]
              constructor <;> (split_ifs <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
            · simp only [hasc, ↓reduceIte]
              rw [hAscE f, hite1]
              change (fun b : Fin W => f ⟨2 * W + b.1, by omega⟩) = _ ∧
                     (fun b : Fin W => f ⟨3 * W + b.1, by omega⟩) = _
              rw [hfa', hfb', hfa, hfb, hstep]
              unfold applyComp; dsimp only [c] at hasc ⊢
              simp only [hasc, ↓reduceIte]
              dsimp only [recKey]
              constructor <;> (split_ifs <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
          · dsimp only [net, arity, wire]
            simp only [Sum.elim_inr]
            rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Sum.elim_inr]
            rw [hGoodTrack M le_rfl p ⟨k + b.1, by dsimp only [W]; omega⟩]
            exact hFinalSpec.mpr hSort1 p b
      have h01S : sortFun K k lkey v x = 0 ∨ sortFun K k lkey v x = 1 := by
        unfold sortFun; dsimp only; split_ifs <;> simp
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases h1 : sortFun K k lkey v x = 1
        · rw [if_pos (hAllIff.mpr ⟨hg, h1⟩), h1]
        · rw [if_neg (fun h => h1 (hAllIff.mp h).2), h01S.resolve_right h1]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    simp_rw [hprod]
    exact sum_ite_eq_val good (sortFun K k lkey v x)
  -- Size bound
  have hM_le : M ≤ 2 ^ k * (k + 1) ^ 2 := by
    have h4 := bitonicSort_length k true
    have h1 : k * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
    have h2 : 4 * M ≤ (k + 1) ^ 2 * 2 ^ k := by
      calc 4 * M = k * (k + 1) * 2 ^ k := h4
        _ ≤ (k + 1) ^ 2 * 2 ^ k := Nat.mul_le_mul_right _ h1
    have h3 : (k + 1) ^ 2 * 2 ^ k = 2 ^ k * (k + 1) ^ 2 := mul_comm _ _
    omega
  have hModSum : (∑ m : Mod, 3 * (net m).size) ≤
      12 + M * (3 * ((3 * C_arith + 300) * (W + 1))) + 9 * (2 ^ k * (lkey + v)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have h0 : 3 * (net (Sum.inl ())).size = 6 := rfl
    have h1 : 3 * (net (Sum.inr (Sum.inl ()))).size = 6 := rfl
    have h2 : (∑ t : Fin M, 3 * (net (Sum.inr (Sum.inr (Sum.inl t)))).size) ≤
        M * (3 * ((3 * C_arith + 300) * (W + 1))) := by
      calc _ ≤ ∑ _t : Fin M, (3 * ((3 * C_arith + 300) * (W + 1))) :=
            Finset.sum_le_sum fun t _ => by
              dsimp only [net, arity, Sum.elim]
              split_ifs <;> omega
        _ = _ := by simp
    have h3 : (∑ p : Fin (2 ^ k) × Fin (lkey + v), 3 * (net (Sum.inr (Sum.inr (Sum.inr p)))).size) =
        9 * (2 ^ k * (lkey + v)) := by
      have : ∀ p : Fin (2 ^ k) × Fin (lkey + v), 3 * (net (Sum.inr (Sum.inr (Sum.inr p)))).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Fintype.card_prod]; ring
    rw [h0, h1, h3]; omega
  have hCardInt : Fintype.card IntVar = 2 + M * (2 * W) := by
    dsimp only [IntVar]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    ring
  have h1_le_2k : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have h1_le_k1 : 1 ≤ (k + 1) ^ 2 := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (k + 1) ^ 2 := by ring
  have h2k_le : 2 ^ k ≤ 2 ^ k * (k + 1) ^ 2 := by
    calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ k * (k + 1) ^ 2 := Nat.mul_le_mul_left _ h1_le_k1
  have h1_le_tot : 1 ≤ 2 ^ k * (k + 1) ^ 2 * (W + 1) := by
    have : 1 ≤ W + 1 := by omega
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ k * (k + 1) ^ 2 * (W + 1) := Nat.mul_le_mul (Nat.mul_le_mul h1_le_2k h1_le_k1) this
  have hW_eq : W + 1 = lkey + v + k + 1 := by dsimp only [W]; omega
  have hTot : netVol K (sortFun K k lkey v) ≤
      (9 * C_arith + 1000) * 2 ^ k * (k + 1) ^ 2 * (W + 1) := by
    have hA : M * (3 * ((3 * C_arith + 300) * (W + 1))) + M * (2 * W) ≤
        (9 * C_arith + 902) * (2 ^ k * (k + 1) ^ 2 * (W + 1)) := by
      calc M * (3 * ((3 * C_arith + 300) * (W + 1))) + M * (2 * W)
          ≤ M * (3 * ((3 * C_arith + 300) * (W + 1))) + M * (2 * (W + 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega)) _
        _ = M * ((9 * C_arith + 902) * (W + 1)) := by ring
        _ ≤ (2 ^ k * (k + 1) ^ 2) * ((9 * C_arith + 902) * (W + 1)) :=
            Nat.mul_le_mul_right _ hM_le
        _ = (9 * C_arith + 902) * (2 ^ k * (k + 1) ^ 2 * (W + 1)) := by ring
    have hB : 9 * (2 ^ k * (lkey + v)) + nExt ≤ 11 * (2 ^ k * (k + 1) ^ 2 * (W + 1)) := by
      have h1 : 9 * (2 ^ k * (lkey + v)) + nExt = 11 * (2 ^ k * (lkey + v)) := by dsimp only [nExt]; ring
      rw [h1]
      have h2 : 2 ^ k * (lkey + v) ≤ 2 ^ k * (k + 1) ^ 2 * (W + 1) :=
        Nat.mul_le_mul h2k_le (by dsimp only [W]; omega)
      exact Nat.mul_le_mul_left 11 h2
    have hS1 := le_trans (netVol_le_of_exists N hNT hEq) hNSz
    rw [hCardInt] at hS1
    have hR : (9 * C_arith + 1000) * 2 ^ k * (k + 1) ^ 2 * (W + 1) =
        (9 * C_arith + 902) * (2 ^ k * (k + 1) ^ 2 * (W + 1)) +
        11 * (2 ^ k * (k + 1) ^ 2 * (W + 1)) +
        87 * (2 ^ k * (k + 1) ^ 2 * (W + 1)) := by ring
    rw [hR]; omega
  rw [hW_eq] at hTot
  exact hTot

/-! ## Section 4: Part 2 — Arbitrary-Width Local 1-to-1 Keyed Active-Record Matching -/

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U :=
  exists_trivalent_netVol U (exists_trivalent_any n U)

private lemma bitsToNat_zero {m : ℕ} : bitsToNat (fun _ : Fin m => false) = 0 :=
  (bitsToNat_eq_zero_iff _).mpr fun _ => rfl

private lemma stable_sort_perm_exists {n : ℕ} (key : Fin n → ℕ) :
    ∃ π : Fin n ≃ Fin n,
      ∀ i j : Fin n, i < j →
        key (π i) < key (π j) ∨ (key (π i) = key (π j) ∧ π i < π j) := by
  let code (a : Fin n) : ℕ := key a * n + a.1
  have hcode_inj : Function.Injective code := by
    intro a b hab
    have hmod := congrArg (· % n) hab
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 a
    · have ha : code a % n = a.1 := by
        dsimp only [code]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
      have hb : code b % n = b.1 := by
        dsimp only [code]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      rw [ha, hb] at hmod; exact Fin.ext hmod
  let S : Finset ℕ := Finset.univ.image code
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hcode_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ := S.orderEmbOfFin hScard
  have hmem : ∀ i : Fin n, ∃ a : Fin n, code a = emb i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard i) |> fun ⟨a, _, ha⟩ => ⟨a, ha⟩
  let f : Fin n → Fin n := fun i => (hmem i).choose
  have hf_code : ∀ i : Fin n, code (f i) = emb i := fun i => (hmem i).choose_spec
  have hf_inj : Function.Injective f := fun i j hij =>
    emb.injective (by rw [← hf_code i, ← hf_code j, hij])
  let π : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨π, fun i j hij => ?_⟩
  have hlt : code (π i) < code (π j) := by
    change code (f i) < code (f j)
    rw [hf_code i, hf_code j]
    exact emb.strictMono hij
  dsimp only [code] at hlt
  rcases lt_trichotomy (key (π i)) (key (π j)) with h | he | hgt
  · exact Or.inl h
  · rw [he] at hlt; exact Or.inr ⟨he, by simp only [Fin.lt_def]; omega⟩
  · have h1 : key (π j) * n + n ≤ key (π i) * n := by
      have : (key (π j) + 1) * n ≤ key (π i) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hjlt := (π j).2
    omega

private lemma bitsToNat_sortKey {lkey : ℕ} (inact side : Bool) (key : Fin lkey → Bool) :
    bitsToNat (fun b : Fin (lkey + 2) =>
      if hb0 : b.1 = 0 then side
      else if hb : b.1 ≤ lkey then key ⟨b.1 - 1, by omega⟩
      else inact) =
    (if inact then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat key + (if side then 1 else 0) := by
  let vec : Fin (lkey + 2) → Bool := fun b =>
    if hb0 : b.1 = 0 then side
    else if hb : b.1 ≤ lkey then key ⟨b.1 - 1, by omega⟩
    else inact
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  have hlast : (if vec (Fin.last (lkey + 1)) then 2 ^ (Fin.last (lkey + 1) : Fin (lkey + 2)).1 else 0) =
      if inact then 2 ^ (lkey + 1) else 0 := by
    dsimp only [vec]; simp [Fin.val_last]
  rw [hlast]
  rw [Fin.sum_univ_succ]
  have h0 : (if vec (Fin.castSucc (0 : Fin (lkey + 1))) then
      2 ^ ((Fin.castSucc (0 : Fin (lkey + 1))) : Fin (lkey + 2)).1 else 0) =
      if side then 1 else 0 := by
    dsimp only [vec]; simp
  rw [h0]
  have hmid : (∑ i : Fin lkey,
      if vec (Fin.castSucc i.succ) then 2 ^ ((Fin.castSucc i.succ : Fin (lkey + 2)).1) else 0) =
      2 * ∑ i : Fin lkey, if key i then 2 ^ i.1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vec]
    have h1 : (Fin.castSucc i.succ : Fin (lkey + 2)).1 = i.1 + 1 := rfl
    have hne0 : ¬ (i.1 + 1 = 0) := by omega
    have hle : i.1 + 1 ≤ lkey := by omega
    simp only [h1, hne0, ↓reduceDIte, hle, Nat.add_sub_cancel]
    split_ifs <;> simp [pow_succ, Nat.mul_comm]
  rw [hmid]; omega

private inductive MatchVar (N_A N_B h totW half : ℕ) : Type
  | vFalse
  | vTrue
  | vInA (i : Fin N_A)
  | vInB (j : Fin N_B)
  | vOut (r : Fin (2 ^ h)) (b : Fin totW)
  | vActE (k : Fin half)
  | vLeN (k : Fin half)
  deriving DecidableEq

private def matchVarEquiv (N_A N_B h totW half : ℕ) :
    MatchVar N_A N_B h totW half ≃
      Unit ⊕ Unit ⊕ Fin N_A ⊕ Fin N_B ⊕ (Fin (2 ^ h) × Fin totW) ⊕ Fin half ⊕ Fin half where
  toFun
    | .vFalse => Sum.inl ()
    | .vTrue => Sum.inr (Sum.inl ())
    | .vInA i => Sum.inr (Sum.inr (Sum.inl i))
    | .vInB j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .vOut r b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))))
    | .vActE k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .vLeN k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
  invFun
    | Sum.inl () => .vFalse
    | Sum.inr (Sum.inl ()) => .vTrue
    | Sum.inr (Sum.inr (Sum.inl i)) => .vInA i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .vInB j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))) => .vOut r b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .vActE k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))) => .vLeN k
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | i | j | ⟨r, b⟩ | k | k <;> rfl

private instance instFintypeMatchVar (N_A N_B h totW half : ℕ) :
    Fintype (MatchVar N_A N_B h totW half) :=
  Fintype.ofEquiv _ (matchVarEquiv N_A N_B h totW half).symm

private inductive MatchMod (N_A N_B half : ℕ) : Type
  | mFalse
  | mTrue
  | mNotA (i : Fin N_A)
  | mNotB (j : Fin N_B)
  | mSort
  | mPairFlags (k : Fin half)
  | mPairSides (k : Fin half)
  | mPairEqK (k : Fin half)
  | mPairEqV (k : Fin half)
  | mLeNext (k : Fin half)
  | mNextChk (k : Fin half)
  deriving DecidableEq

private def matchModEquiv (N_A N_B half : ℕ) :
    MatchMod N_A N_B half ≃
      (Unit ⊕ Unit ⊕ Fin N_A ⊕ Fin N_B ⊕ Unit) ⊕
      (Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mNotA i => Sum.inl (Sum.inr (Sum.inr (Sum.inl i)))
    | .mNotB j => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    | .mSort => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    | .mPairFlags k => Sum.inr (Sum.inl k)
    | .mPairSides k => Sum.inr (Sum.inr (Sum.inl k))
    | .mPairEqK k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .mPairEqV k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | .mLeNext k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .mNextChk k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl i))) => .mNotA i
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .mNotB j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .mSort
    | Sum.inr (Sum.inl k) => .mPairFlags k
    | Sum.inr (Sum.inr (Sum.inl k)) => .mPairSides k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .mPairEqK k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => .mPairEqV k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .mLeNext k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))) => .mNextChk k
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | i | j | ⟨⟩) | (k | k | k | k | k | k) <;> rfl

private instance instFintypeMatchMod (N_A N_B half : ℕ) :
    Fintype (MatchMod N_A N_B half) :=
  Fintype.ofEquiv _ (matchModEquiv N_A N_B half).symm

private def matchInRec {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (b : Fin (lkey + 2 + v)) : Bool :=
  if hA : i.1 < N_A then
    if hb0 : b.1 = 0 then false
    else if hb : b.1 ≤ lkey then keyAbits ⟨i.1, hA⟩ ⟨b.1 - 1, by omega⟩
    else if hbl : b.1 = lkey + 1 then !actA ⟨i.1, hA⟩
    else valA ⟨i.1, hA⟩ ⟨b.1 - (lkey + 2), by omega⟩
  else if hB : i.1 < N_A + N_B then
    let j : Fin N_B := ⟨i.1 - N_A, by omega⟩
    if hb0 : b.1 = 0 then true
    else if hb : b.1 ≤ lkey then keyBbits j ⟨b.1 - 1, by omega⟩
    else if hbl : b.1 = lkey + 1 then !actB j
    else valB j ⟨b.1 - (lkey + 2), by omega⟩
  else
    decide (b.1 = lkey + 1)

private def matchInSortKey {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) : ℕ :=
  bitsToNat fun b : Fin (lkey + 2) =>
    matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩

private lemma matchInSortKey_A {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (a : Fin N_A) (ha : i.1 = a.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i =
      (if !actA a then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat (keyAbits a) := by
  have hA : i.1 < N_A := ha ▸ a.2
  have hvec := bitsToNat_sortKey (!actA a) false (keyAbits a)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then false
        else if hb : b.1 ≤ lkey then keyAbits a ⟨b.1 - 1, by omega⟩
        else !actA a) := by
    funext b; unfold matchInRec; rw [dif_pos hA]
    have hbl : b.1 < lkey + 2 := b.2
    have hia : (⟨i.1, hA⟩ : Fin N_A) = a := Fin.ext ha
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · simp [h0, h1, hia]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2, hia]
  rw [heq, hvec]; simp

private lemma matchInSortKey_B {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (j : Fin N_B) (hj : i.1 = N_A + j.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i =
      (if !actB j then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat (keyBbits j) + 1 := by
  have hA : ¬ (i.1 < N_A) := by omega
  have hB : i.1 < N_A + N_B := by omega
  have hvec := bitsToNat_sortKey (!actB j) true (keyBbits j)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then true
        else if hb : b.1 ≤ lkey then keyBbits j ⟨b.1 - 1, by omega⟩
        else !actB j) := by
    funext b; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
    have hbl : b.1 < lkey + 2 := b.2
    have hij : (⟨i.1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · simp [h0, h1, hij]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2, hij]
  rw [heq, hvec]; simp

private lemma matchInSortKey_pad {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (hpad : N_A + N_B ≤ i.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i = 2 ^ (lkey + 1) := by
  have hA : ¬ (i.1 < N_A) := by omega
  have hB : ¬ (i.1 < N_A + N_B) := by omega
  have hvec := bitsToNat_sortKey true false (fun _ : Fin lkey => false)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then false
        else if hb : b.1 ≤ lkey then false
        else true) := by
    funext b; unfold matchInRec; rw [dif_neg hA, dif_neg hB]
    have hbl : b.1 < lkey + 2 := b.2
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · have hne : b.1 ≠ lkey + 1 := by omega
        simp [h0, h1, hne]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2]
  rw [heq, hvec, bitsToNat_zero]; simp

private lemma matchPairs_spec_iff {N_A N_B lkey v h : ℕ}
    (hh : 1 ≤ h) (hNAB_le : N_A + N_B ≤ 2 ^ h)
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (π0 : Fin (2 ^ h) ≃ Fin (2 ^ h))
    (hπ0 : ∀ i j : Fin (2 ^ h), i < j →
      matchInSortKey actA keyAbits valA actB keyBbits valB (π0 i) <
        matchInSortKey actA keyAbits valA actB keyBbits valB (π0 j) ∨
      (matchInSortKey actA keyAbits valA actB keyBbits valB (π0 i) =
        matchInSortKey actA keyAbits valA actB keyBbits valB (π0 j) ∧ π0 i < π0 j)) :
    let half : ℕ := 2 ^ (h - 1)
    let htwo : 2 * half = 2 ^ h := by
      have : 2 ^ h = 2 ^ (h - 1 + 1) := by congr 1; omega
      rw [this, pow_succ, Nat.mul_comm]
    let idxE (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1, by omega⟩
    let idxO (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1 + 1, by omega⟩
    let outRec0 (r : Fin (2 ^ h)) (b : Fin (lkey + 2 + v)) : Bool :=
      matchInRec actA keyAbits valA actB keyBbits valB (π0 r) b
    ((∀ k : Fin half,
        outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = outRec0 (idxE k) ⟨lkey + 1, by omega⟩) ∧
      (∀ k : Fin half, outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false →
        outRec0 (idxE k) ⟨0, by omega⟩ = false ∧
        outRec0 (idxO k) ⟨0, by omega⟩ = true ∧
        (∀ b : Fin lkey,
          outRec0 (idxE k) ⟨b.1 + 1, by omega⟩ = outRec0 (idxO k) ⟨b.1 + 1, by omega⟩) ∧
        (∀ b : Fin v,
          outRec0 (idxE k) ⟨lkey + 2 + b.1, by omega⟩ = outRec0 (idxO k) ⟨lkey + 2 + b.1, by omega⟩)) ∧
      (∀ (k : Fin half) (hk : k.1 + 1 < half),
        outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by omega⟩ = false →
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false ∧
          bitsToNat (fun b : Fin lkey => outRec0 (idxE k) ⟨b.1 + 1, by omega⟩) <
          bitsToNat (fun b : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by omega⟩))) ↔
    ((∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true →
        bitsToNat (keyAbits i₁) = bitsToNat (keyAbits i₂) → i₁ = i₂) ∧
      (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true →
        bitsToNat (keyBbits j₁) = bitsToNat (keyBbits j₂) → j₁ = j₂) ∧
      (∀ i : Fin N_A, actA i = true →
        ∃ j : Fin N_B, actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i) ∧
      (∀ j : Fin N_B, actB j = true →
        ∃ i : Fin N_A, actA i = true ∧
          bitsToNat (keyAbits i) = bitsToNat (keyBbits j) ∧ valA i = valB j)) := by
  intro half htwo idxE idxO outRec0
  let inSortKey := @matchInSortKey N_A N_B lkey v h actA keyAbits valA actB keyBbits valB
  have hInAct : ∀ r : Fin (2 ^ h),
      outRec0 r ⟨lkey + 1, by omega⟩ = false ↔
      (∃ (i : Fin N_A), (π0 r).1 = i.1 ∧ actA i = true) ∨
      (∃ (j : Fin N_B), (π0 r).1 = N_A + j.1 ∧ actB j = true) := by
    intro r; dsimp only [outRec0]; unfold matchInRec
    by_cases hA : (π0 r).1 < N_A
    · rw [dif_pos hA]
      have h1 : lkey + 1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 1 ≤ lkey) := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.not_eq_false']
      constructor
      · intro ha; exact Or.inl ⟨⟨(π0 r).1, hA⟩, rfl, ha⟩
      · rintro (⟨i, hi, ha⟩ | ⟨j, hj, _⟩)
        · have : (⟨(π0 r).1, hA⟩ : Fin N_A) = i := Fin.ext hi
          rw [this]; exact ha
        · omega
    · rw [dif_neg hA]
      by_cases hB : (π0 r).1 < N_A + N_B
      · rw [dif_pos hB]
        have h1 : lkey + 1 ≠ 0 := by omega
        have h2 : ¬ (lkey + 1 ≤ lkey) := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.not_eq_false']
        constructor
        · intro hb; exact Or.inr ⟨⟨(π0 r).1 - N_A, by omega⟩, by dsimp only; omega, hb⟩
        · rintro (⟨i, hi, _⟩ | ⟨j, hj, hb⟩)
          · omega
          · have : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
            rw [this]; exact hb
      · rw [dif_neg hB]
        simp only [decide_true, Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
        exact ⟨fun i hi _ => hA (hi ▸ i.2), fun j hj _ => hB (by omega)⟩
  have hOutSideA : ∀ (r : Fin (2 ^ h)) (i : Fin N_A), (π0 r).1 = i.1 →
      outRec0 r ⟨0, by omega⟩ = false ∧
      (∀ b : Fin lkey, outRec0 r ⟨b.1 + 1, by omega⟩ = keyAbits i b) ∧
      (∀ b : Fin v, outRec0 r ⟨lkey + 2 + b.1, by omega⟩ = valA i b) := by
    intro r i hi
    have hA : (π0 r).1 < N_A := hi ▸ i.2
    have hia : (⟨(π0 r).1, hA⟩ : Fin N_A) = i := Fin.ext hi
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]; simp
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]
      have h1 : b.1 + 1 ≠ 0 := by omega
      have h2 : b.1 + 1 ≤ lkey := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hia]
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]
      have h1 : lkey + 2 + b.1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 2 + b.1 ≤ lkey) := by omega
      have h3 : lkey + 2 + b.1 ≠ lkey + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hia]
  have hOutSideB : ∀ (r : Fin (2 ^ h)) (j : Fin N_B), (π0 r).1 = N_A + j.1 →
      outRec0 r ⟨0, by omega⟩ = true ∧
      (∀ b : Fin lkey, outRec0 r ⟨b.1 + 1, by omega⟩ = keyBbits j b) ∧
      (∀ b : Fin v, outRec0 r ⟨lkey + 2 + b.1, by omega⟩ = valB j b) := by
    intro r j hj
    have hA : ¬ ((π0 r).1 < N_A) := by omega
    have hB : (π0 r).1 < N_A + N_B := by omega
    have hjb : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]; simp
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
      have h1 : b.1 + 1 ≠ 0 := by omega
      have h2 : b.1 + 1 ≤ lkey := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hjb]
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
      have h1 : lkey + 2 + b.1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 2 + b.1 ≤ lkey) := by omega
      have h3 : lkey + 2 + b.1 ≠ lkey + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hjb]
  constructor
  · rintro ⟨hOeq, hPair, hNext⟩
    have hStrictEven : ∀ k₁ k₂ : Fin half, k₁ < k₂ →
        outRec0 (idxE k₂) ⟨lkey + 1, by omega⟩ = false →
        outRec0 (idxE k₁) ⟨lkey + 1, by omega⟩ = false ∧
        bitsToNat (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) <
        bitsToNat (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) := by
      intro k₁ k₂ hlt hact₂
      cases k₂ with | mk n₂ hn₂ =>
      induction n₂ with
      | zero => exact absurd hlt (by simp [Fin.lt_def])
      | succ m ih =>
        obtain ⟨hmAct, hmLt⟩ := hNext ⟨m, by omega⟩ hn₂ hact₂
        by_cases heq : k₁.1 = m
        · have hk1 : k₁ = ⟨m, by omega⟩ := Fin.ext heq
          rw [hk1]; exact ⟨hmAct, hmLt⟩
        · have hlt' : k₁ < ⟨m, by omega⟩ := by simp only [Fin.lt_def] at hlt ⊢; omega
          obtain ⟨h1Act, h1Lt⟩ := ih (by omega) hlt' hmAct
          exact ⟨h1Act, lt_trans h1Lt hmLt⟩
    have hA_even : ∀ i : Fin N_A, actA i = true →
        ∃ k : Fin half, π0 (idxE k) = ⟨i.1, by omega⟩ ∧
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
      intro i ha
      let r := π0.symm ⟨i.1, by omega⟩
      have hπr : π0 r = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
      have hact : outRec0 r ⟨lkey + 1, by omega⟩ = false :=
        (hInAct r).mpr (Or.inl ⟨i, by simp [hπr], ha⟩)
      have hside : outRec0 r ⟨0, by omega⟩ = false :=
        (hOutSideA r i (by simp [hπr])).1
      let k : Fin half := ⟨r.1 / 2, by omega⟩
      by_cases hev : r.1 % 2 = 0
      · have hr : r = idxE k := Fin.ext (by dsimp only [idxE, k]; omega)
        rw [hr] at hπr hact; exact ⟨k, hπr, hact⟩
      · have hr : r = idxO k := Fin.ext (by dsimp only [idxO, k]; omega)
        rw [hr] at hact hside
        have hactE : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
          rw [← hOeq k]; exact hact
        have hOtrue := (hPair k hactE).2.1
        rw [hside] at hOtrue; exact absurd hOtrue (by decide)
    have hB_odd : ∀ j : Fin N_B, actB j = true →
        ∃ k : Fin half, π0 (idxO k) = ⟨N_A + j.1, by omega⟩ ∧
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
      intro j hb
      let r := π0.symm ⟨N_A + j.1, by omega⟩
      have hπr : π0 r = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
      have hact : outRec0 r ⟨lkey + 1, by omega⟩ = false :=
        (hInAct r).mpr (Or.inr ⟨j, by simp [hπr], hb⟩)
      have hside : outRec0 r ⟨0, by omega⟩ = true :=
        (hOutSideB r j (by simp [hπr])).1
      let k : Fin half := ⟨r.1 / 2, by omega⟩
      by_cases hev : r.1 % 2 = 0
      · have hr : r = idxE k := Fin.ext (by dsimp only [idxE, k]; omega)
        rw [hr] at hact hside
        have hEfalse := (hPair k hact).1
        rw [hside] at hEfalse; exact absurd hEfalse (by decide)
      · have hr : r = idxO k := Fin.ext (by dsimp only [idxO, k]; omega)
        rw [hr] at hπr hact
        have hactE : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
          rw [← hOeq k]; exact hact
        exact ⟨k, hπr, hactE⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ ha₁ ha₂ hkeq
      obtain ⟨k₁, hπ₁, hact₁⟩ := hA_even i₁ ha₁
      obtain ⟨k₂, hπ₂, hact₂⟩ := hA_even i₂ ha₂
      have hkb₁ : (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₁ := funext (hOutSideA (idxE k₁) i₁ (by simp [hπ₁])).2.1
      have hkb₂ : (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₂ := funext (hOutSideA (idxE k₂) i₂ (by simp [hπ₂])).2.1
      have hk12 : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · have := (hStrictEven k₁ k₂ hlt hact₂).2; rw [hkb₁, hkb₂] at this; omega
        · exact heq
        · have := (hStrictEven k₂ k₁ hgt hact₁).2; rw [hkb₁, hkb₂] at this; omega
      subst hk12
      exact Fin.ext (by have := hπ₁.symm.trans hπ₂; simpa using congrArg Fin.val this)
    · intro j₁ j₂ hb₁ hb₂ hkeq
      obtain ⟨k₁, hπ₁, hact₁⟩ := hB_odd j₁ hb₁
      obtain ⟨k₂, hπ₂, hact₂⟩ := hB_odd j₂ hb₂
      have hkb₁ : (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) =
          keyBbits j₁ := funext fun b =>
        ((hPair k₁ hact₁).2.2.1 b).trans ((hOutSideB (idxO k₁) j₁ (by simp [hπ₁])).2.1 b)
      have hkb₂ : (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) =
          keyBbits j₂ := funext fun b =>
        ((hPair k₂ hact₂).2.2.1 b).trans ((hOutSideB (idxO k₂) j₂ (by simp [hπ₂])).2.1 b)
      have hk12 : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · have := (hStrictEven k₁ k₂ hlt hact₂).2; rw [hkb₁, hkb₂] at this; omega
        · exact heq
        · have := (hStrictEven k₂ k₁ hgt hact₁).2; rw [hkb₁, hkb₂] at this; omega
      subst hk12
      exact Fin.ext (by have := hπ₁.symm.trans hπ₂; have hval := congrArg Fin.val this; simp at hval; omega)
    · intro i ha
      obtain ⟨k, hπE, hactE⟩ := hA_even i ha
      have hactO : outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = false := by
        rw [hOeq k]; exact hactE
      have hsideO := (hPair k hactE).2.1
      rcases (hInAct (idxO k)).mp hactO with ⟨i', hi', _⟩ | ⟨j, hj, hbj⟩
      · have := (hOutSideA (idxO k) i' hi').1; rw [hsideO] at this; exact absurd this (by decide)
      · refine ⟨j, hbj, ?_, ?_⟩
        · congr 1; funext b
          rw [← (hOutSideB (idxO k) j hj).2.1 b, ← (hPair k hactE).2.2.1 b,
              (hOutSideA (idxE k) i (by simp [hπE])).2.1 b]
        · funext b
          rw [← (hOutSideB (idxO k) j hj).2.2 b, ← (hPair k hactE).2.2.2 b,
              (hOutSideA (idxE k) i (by simp [hπE])).2.2 b]
    · intro j hb
      obtain ⟨k, hπO, hactE⟩ := hB_odd j hb
      have hsideE := (hPair k hactE).1
      rcases (hInAct (idxE k)).mp hactE with ⟨i, hi, hai⟩ | ⟨j', hj', _⟩
      · refine ⟨i, hai, ?_, ?_⟩
        · congr 1; funext b
          rw [← (hOutSideA (idxE k) i hi).2.1 b, (hPair k hactE).2.2.1 b,
              (hOutSideB (idxO k) j (by simp [hπO])).2.1 b]
        · funext b
          rw [← (hOutSideA (idxE k) i hi).2.2 b, (hPair k hactE).2.2.2 b,
              (hOutSideB (idxO k) j (by simp [hπO])).2.2 b]
      · have := (hOutSideB (idxE k) j' hj').1; rw [hsideE] at this; exact absurd this (by decide)
  · rintro ⟨hInjA, hInjB, hAB, hBA⟩
    let actASet : Finset (Fin N_A) := Finset.univ.filter fun i => actA i = true
    let actBSet : Finset (Fin N_B) := Finset.univ.filter fun j => actB j = true
    have hKey_lt_iff : ∀ r : Fin (2 ^ h),
        inSortKey (π0 r) < 2 ^ (lkey + 1) ↔ outRec0 r ⟨lkey + 1, by omega⟩ = false := by
      intro r
      rw [hInAct r]
      by_cases hA : (π0 r).1 < N_A
      · let a : Fin N_A := ⟨(π0 r).1, hA⟩
        have hk := matchInSortKey_A actA keyAbits valA actB keyBbits valB (π0 r) a rfl
        have hlt : 2 * bitsToNat (keyAbits a) < 2 ^ (lkey + 1) := by
          have := bitsToNat_lt (keyAbits a); rw [pow_succ]; omega
        change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
        rw [hk]
        by_cases ha : actA a = true
        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact ⟨fun _ => Or.inl ⟨a, rfl, ha⟩, fun _ => hlt⟩
        · have haf : actA a = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.not_false, ↓reduceIte]
          constructor
          · intro h; omega
          · rintro (⟨i, hi, hai⟩ | ⟨j, hj, _⟩)
            · have : i = a := Fin.ext hi.symm
              subst this; exact absurd hai ha
            · omega
      · by_cases hB : (π0 r).1 < N_A + N_B
        · let j0 : Fin N_B := ⟨(π0 r).1 - N_A, by omega⟩
          have hj0 : (π0 r).1 = N_A + j0.1 := by dsimp only [j0]; omega
          have hk := matchInSortKey_B actA keyAbits valA actB keyBbits valB (π0 r) j0 hj0
          have hlt : 2 * bitsToNat (keyBbits j0) + 1 < 2 ^ (lkey + 1) := by
            have := bitsToNat_lt (keyBbits j0); rw [pow_succ]; omega
          change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
          rw [hk]
          by_cases hb : actB j0 = true
          · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ⟨fun _ => Or.inr ⟨j0, hj0, hb⟩, fun _ => hlt⟩
          · have hbf : actB j0 = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.not_false, ↓reduceIte]
            constructor
            · intro h; omega
            · rintro (⟨i, hi, _⟩ | ⟨j, hj, hbj⟩)
              · omega
              · have : j = j0 := Fin.ext (by dsimp only [j0]; omega)
                subst this; exact absurd hbj hb
        · have hk := matchInSortKey_pad actA keyAbits valA actB keyBbits valB (π0 r) (by omega)
          change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
          rw [hk]
          constructor
          · intro h; omega
          · rintro (⟨i, hi, _⟩ | ⟨j, hj, _⟩)
            · exact absurd (hi ▸ i.2) hA
            · exact absurd (by omega) hB
    have hBcard : actBSet.card = actASet.card := by
      refine Finset.card_bij (fun j hj => (hBA j (Finset.mem_filter.mp hj).2).choose) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBA j (Finset.mem_filter.mp hj).2).choose_spec.1⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (hBA j₁ (Finset.mem_filter.mp hj₁).2).choose_spec
        have h2 := (hBA j₂ (Finset.mem_filter.mp hj₂).2).choose_spec
        rw [heq] at h1
        exact hInjB j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 (h1.2.1.symm.trans h2.2.1)
      · intro i hi
        obtain ⟨j, hbj, hkj, _⟩ := hAB i (Finset.mem_filter.mp hi).2
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩, ?_⟩
        have hspec := (hBA j hbj).choose_spec
        exact hInjA _ i hspec.1 (Finset.mem_filter.mp hi).2 (hspec.2.1.trans hkj)
    let m : ℕ := actASet.card
    have htotAct : (Finset.univ.filter fun r : Fin (2 ^ h) =>
        outRec0 r ⟨lkey + 1, by omega⟩ = false).card = 2 * m := by
      let sA := Finset.univ.filter fun r : Fin (2 ^ h) =>
        ∃ i : Fin N_A, (π0 r).1 = i.1 ∧ actA i = true
      let sB := Finset.univ.filter fun r : Fin (2 ^ h) =>
        ∃ j : Fin N_B, (π0 r).1 = N_A + j.1 ∧ actB j = true
      have hunion : (Finset.univ.filter fun r : Fin (2 ^ h) =>
          outRec0 r ⟨lkey + 1, by omega⟩ = false) = sA ∪ sB := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sA, sB]
        exact hInAct r
      have hdisj : Disjoint sA sB := by
        rw [Finset.disjoint_left]
        intro r hrA hrB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sA, sB] at hrA hrB
        obtain ⟨i, hi, _⟩ := hrA; obtain ⟨j, hj, _⟩ := hrB; omega
      have hcA : sA.card = m := by
        refine Finset.card_bij (fun r hr => ⟨(π0 r).1, by
            obtain ⟨i, hi, _⟩ := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨i, hi, hai⟩ := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : (⟨(π0 r).1, by omega⟩ : Fin N_A) = i := Fin.ext hi
          rw [this]; exact hai
        · intro r₁ _ r₂ _ heq
          exact π0.injective (Fin.ext (by have := congrArg Fin.val heq; exact this))
        · intro i hi
          refine ⟨π0.symm ⟨i.1, by omega⟩, ?_, Fin.ext (by simp)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by simp, (Finset.mem_filter.mp hi).2⟩
      have hcB : sB.card = actBSet.card := by
        refine Finset.card_bij (fun r hr => ⟨(π0 r).1 - N_A, by
            obtain ⟨j, hj, _⟩ := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨j, hj, hbj⟩ := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
          rw [this]; exact hbj
        · intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨j₁, hj₁, _⟩ := (Finset.mem_filter.mp hr₁).2
          obtain ⟨j₂, hj₂, _⟩ := (Finset.mem_filter.mp hr₂).2
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact π0.injective (Fin.ext (by omega))
        · intro j hj
          refine ⟨π0.symm ⟨N_A + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, by simp, (Finset.mem_filter.mp hj).2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcA, hcB, hBcard]; omega
    have hActPrefix : ∀ r : Fin (2 ^ h),
        outRec0 r ⟨lkey + 1, by omega⟩ = false ↔ r.1 < 2 * m := by
      have hmono : ∀ r₁ r₂ : Fin (2 ^ h), r₁ < r₂ →
          outRec0 r₂ ⟨lkey + 1, by omega⟩ = false →
          outRec0 r₁ ⟨lkey + 1, by omega⟩ = false := by
        intro r₁ r₂ hlt hr2
        rw [← hKey_lt_iff] at hr2 ⊢
        rcases hπ0 r₁ r₂ hlt with h | ⟨he, _⟩ <;> dsimp only [inSortKey] at * <;> omega
      intro r
      constructor
      · intro hr
        by_contra hge
        have hge' : 2 * m ≤ r.1 := Nat.le_of_not_lt hge
        have hsub : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1) ⊆
            Finset.univ.filter (fun r' : Fin (2 ^ h) => outRec0 r' ⟨lkey + 1, by omega⟩ = false) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          by_cases he : r' = r
          · exact he ▸ hr
          · exact hmono r' r (lt_of_le_of_ne hr' he) hr
        have hc := Finset.card_le_card hsub
        have hcL : (Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1)).card = r.1 + 1 := by
          have hfs : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1) =
              Finset.attachFin (Finset.range (r.1 + 1)) (fun a ha => by
                have := Finset.mem_range.mp ha; omega) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]; exact Nat.lt_succ_iff.symm
          rw [hfs, Finset.card_attachFin, Finset.card_range]
        rw [hcL, htotAct] at hc; omega
      · intro hlt
        by_contra hnot
        have hsub : Finset.univ.filter (fun r' : Fin (2 ^ h) => outRec0 r' ⟨lkey + 1, by omega⟩ = false) ⊆
            Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          by_contra hge
          have hge' : r.1 ≤ r'.1 := Nat.le_of_not_lt hge
          by_cases he : r = r'
          · exact hnot (he ▸ hr')
          · exact hnot (hmono r r' (lt_of_le_of_ne hge' he) hr')
        have hc := Finset.card_le_card hsub
        have hcR : (Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1)).card = r.1 := by
          have hfs : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1) =
              Finset.attachFin (Finset.range r.1) (fun a ha => lt_trans (Finset.mem_range.mp ha) r.2) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
          rw [hfs, Finset.card_attachFin, Finset.card_range]
        rw [htotAct, hcR] at hc; omega
    have hKeyA : ∀ (r : Fin (2 ^ h)) (i : Fin N_A), (π0 r).1 = i.1 → actA i = true →
        inSortKey (π0 r) = 2 * bitsToNat (keyAbits i) := by
      intro r i hi ha
      change matchInSortKey _ _ _ _ _ _ (π0 r) = _
      rw [matchInSortKey_A actA keyAbits valA actB keyBbits valB (π0 r) i hi, ha]; simp
    have hKeyB : ∀ (r : Fin (2 ^ h)) (j : Fin N_B), (π0 r).1 = N_A + j.1 → actB j = true →
        inSortKey (π0 r) = 2 * bitsToNat (keyBbits j) + 1 := by
      intro r j hj hb
      change matchInSortKey _ _ _ _ _ _ (π0 r) = _
      rw [matchInSortKey_B actA keyAbits valA actB keyBbits valB (π0 r) j hj, hb]; simp
    have hActStrict : ∀ r₁ r₂ : Fin (2 ^ h), r₁ < r₂ → r₂.1 < 2 * m →
        inSortKey (π0 r₁) < inSortKey (π0 r₂) := by
      intro r₁ r₂ hlt hr₂
      have h1 := (hActPrefix r₁).mpr (by have : r₁.1 < r₂.1 := hlt; omega)
      have h2 := (hActPrefix r₂).mpr hr₂
      rcases hπ0 r₁ r₂ hlt with h | ⟨he, hltπ⟩
      · exact h
      · exfalso
        have hne : π0 r₁ ≠ π0 r₂ := ne_of_lt hltπ
        rcases (hInAct r₁).mp h1 with ⟨i₁, hi₁, ha₁⟩ | ⟨j₁, hj₁, hb₁⟩ <;>
        rcases (hInAct r₂).mp h2 with ⟨i₂, hi₂, ha₂⟩ | ⟨j₂, hj₂, hb₂⟩
        · have hk1 := hKeyA r₁ i₁ hi₁ ha₁
          have hk2 := hKeyA r₂ i₂ hi₂ ha₂
          have hiEq := hInjA i₁ i₂ ha₁ ha₂ (by dsimp only [inSortKey] at hk1 hk2; omega)
          exact hne (Fin.ext (by omega))
        · have hk1 := hKeyA r₁ i₁ hi₁ ha₁
          have hk2 := hKeyB r₂ j₂ hj₂ hb₂
          dsimp only [inSortKey] at hk1 hk2; omega
        · have hk1 := hKeyB r₁ j₁ hj₁ hb₁
          have hk2 := hKeyA r₂ i₂ hi₂ ha₂
          dsimp only [inSortKey] at hk1 hk2; omega
        · have hk1 := hKeyB r₁ j₁ hj₁ hb₁
          have hk2 := hKeyB r₂ j₂ hj₂ hb₂
          have hjEq := hInjB j₁ j₂ hb₁ hb₂ (by dsimp only [inSortKey] at hk1 hk2; omega)
          exact hne (Fin.ext (by omega))
    have hPairAt : ∀ k : Fin half, k.1 < m →
        ∃ (i : Fin N_A) (j : Fin N_B),
          (π0 (idxE k)).1 = i.1 ∧ actA i = true ∧
          (π0 (idxO k)).1 = N_A + j.1 ∧ actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i := by
      intro k hk
      cases k with | mk kv hkv =>
      induction kv with
      | zero =>
        dsimp only at hk
        have h0act := (hActPrefix (idxE ⟨0, hkv⟩)).mpr (by dsimp only [idxE]; omega)
        rcases (hInAct (idxE ⟨0, hkv⟩)).mp h0act with ⟨i, hi, hai⟩ | ⟨j, hj, hbj⟩
        · obtain ⟨j, hbj, hkj, hvj⟩ := hAB i hai
          let rB := π0.symm ⟨N_A + j.1, by omega⟩
          have hπrB : π0 rB = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
          have hrB_act : rB.1 < 2 * m :=
            (hActPrefix rB).mp ((hInAct rB).mpr (Or.inr ⟨j, by simp [hπrB], hbj⟩))
          have hk0 := hKeyA (idxE ⟨0, hkv⟩) i hi hai
          have hkB : inSortKey (π0 rB) = 2 * bitsToNat (keyAbits i) + 1 := by
            rw [hKeyB rB j (by simp [hπrB]) hbj, hkj]
          have hrB_eq : rB = idxO ⟨0, hkv⟩ := by
            have hrB_pos : 0 < rB.1 := by
              by_contra hc; have h0 : rB = idxE ⟨0, hkv⟩ := Fin.ext (by dsimp only [idxE]; omega)
              rw [h0, hk0] at hkB; omega
            by_contra hne
            have hgt : idxO ⟨0, hkv⟩ < rB := by
              have hne1 : (idxO ⟨0, hkv⟩).1 ≠ rB.1 := fun h => hne (Fin.ext h.symm)
              show (idxO ⟨0, hkv⟩).1 < rB.1; dsimp only [idxO] at hne1 ⊢; omega
            have h1 := hActStrict (idxE ⟨0, hkv⟩) (idxO ⟨0, hkv⟩)
              (by show (idxE ⟨0, hkv⟩).1 < (idxO ⟨0, hkv⟩).1; dsimp only [idxE, idxO]; omega)
              (by dsimp only [idxO]; omega)
            have h2 := hActStrict (idxO ⟨0, hkv⟩) rB hgt hrB_act
            omega
          rw [hrB_eq] at hπrB
          exact ⟨i, j, hi, hai, by rw [hπrB], hbj, hkj, hvj⟩
        · exfalso
          obtain ⟨i, hai, hki, _⟩ := hBA j hbj
          let rA := π0.symm ⟨i.1, by omega⟩
          have hπrA : π0 rA = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
          have hk0 := hKeyB (idxE ⟨0, hkv⟩) j hj hbj
          have hkA : inSortKey (π0 rA) = 2 * bitsToNat (keyBbits j) := by
            rw [hKeyA rA i (by simp [hπrA]) hai, hki]
          have hrA_pos : idxE ⟨0, hkv⟩ < rA := by
            show (idxE ⟨0, hkv⟩).1 < rA.1; dsimp only [idxE]
            by_contra hc; have h0 : rA = idxE ⟨0, hkv⟩ := Fin.ext (by dsimp only [idxE]; omega)
            rw [h0, hk0] at hkA; omega
          have hrA_act : rA.1 < 2 * m :=
            (hActPrefix rA).mp ((hInAct rA).mpr (Or.inl ⟨i, by simp [hπrA], hai⟩))
          have := hActStrict (idxE ⟨0, hkv⟩) rA hrA_pos hrA_act
          omega
      | succ t ih =>
        dsimp only at hk
        obtain ⟨_, jPrev, _, _, hjPrev, hbjPrev, _, _⟩ := ih (by omega) (by dsimp only; omega)
        have hkPrevO := hKeyB (idxO ⟨t, by omega⟩) jPrev hjPrev hbjPrev
        have hEact := (hActPrefix (idxE ⟨t + 1, hkv⟩)).mpr (by dsimp only [idxE]; omega)
        rcases (hInAct (idxE ⟨t + 1, hkv⟩)).mp hEact with ⟨i, hi, hai⟩ | ⟨j, hj, hbj⟩
        · obtain ⟨j, hbj, hkj, hvj⟩ := hAB i hai
          let rB := π0.symm ⟨N_A + j.1, by omega⟩
          have hπrB : π0 rB = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
          have hrB_act : rB.1 < 2 * m :=
            (hActPrefix rB).mp ((hInAct rB).mpr (Or.inr ⟨j, by simp [hπrB], hbj⟩))
          have hkE := hKeyA (idxE ⟨t + 1, hkv⟩) i hi hai
          have hkB : inSortKey (π0 rB) = 2 * bitsToNat (keyAbits i) + 1 := by
            rw [hKeyB rB j (by simp [hπrB]) hbj, hkj]
          have hrB_gt : idxE ⟨t + 1, hkv⟩ < rB := by
            by_contra hle
            have hle' : rB ≤ idxE ⟨t + 1, hkv⟩ := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict rB (idxE ⟨t + 1, hkv⟩) hlt (by dsimp only [idxE]; omega); omega
            · rw [heq, hkE] at hkB; omega
          have hrB_eq : rB = idxO ⟨t + 1, hkv⟩ := by
            by_contra hne
            have hgt : idxO ⟨t + 1, hkv⟩ < rB := by
              have hne' : (idxO ⟨t + 1, hkv⟩).1 ≠ rB.1 := fun h => hne (Fin.ext h.symm)
              have hlt' : (idxE ⟨t + 1, hkv⟩).1 < rB.1 := hrB_gt
              show (idxO ⟨t + 1, hkv⟩).1 < rB.1; dsimp only [idxE, idxO] at hne' hlt' ⊢; omega
            have h1 := hActStrict (idxE ⟨t + 1, hkv⟩) (idxO ⟨t + 1, hkv⟩)
              (by show (idxE ⟨t + 1, hkv⟩).1 < (idxO ⟨t + 1, hkv⟩).1; dsimp only [idxE, idxO]; omega)
              (by dsimp only [idxO]; omega)
            have h2 := hActStrict (idxO ⟨t + 1, hkv⟩) rB hgt hrB_act
            omega
          rw [hrB_eq] at hπrB
          exact ⟨i, j, hi, hai, by rw [hπrB], hbj, hkj, hvj⟩
        · exfalso
          obtain ⟨i, hai, hki, _⟩ := hBA j hbj
          let rA := π0.symm ⟨i.1, by omega⟩
          have hπrA : π0 rA = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
          have hrA_act : rA.1 < 2 * m :=
            (hActPrefix rA).mp ((hInAct rA).mpr (Or.inl ⟨i, by simp [hπrA], hai⟩))
          have hkE := hKeyB (idxE ⟨t + 1, hkv⟩) j hj hbj
          have hkA : inSortKey (π0 rA) = 2 * bitsToNat (keyBbits j) := by
            rw [hKeyA rA i (by simp [hπrA]) hai, hki]
          have hPrevLt : inSortKey (π0 (idxO ⟨t, by omega⟩)) < inSortKey (π0 (idxE ⟨t + 1, hkv⟩)) :=
            hActStrict (idxO ⟨t, by omega⟩) (idxE ⟨t + 1, hkv⟩)
              (by show (idxO ⟨t, by omega⟩).1 < (idxE ⟨t + 1, hkv⟩).1; dsimp only [idxO, idxE]; omega)
              (by dsimp only [idxE]; omega)
          have hgtPrev : inSortKey (π0 (idxO ⟨t, by omega⟩)) < inSortKey (π0 rA) := by omega
          have hrA_gt : idxO ⟨t, by omega⟩ < rA := by
            by_contra hle
            have hle' : rA ≤ idxO ⟨t, by omega⟩ := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict rA (idxO ⟨t, by omega⟩) hlt (by dsimp only [idxO]; omega); omega
            · rw [heq] at hgtPrev; exact lt_irrefl _ hgtPrev
          have hrA_lt : rA < idxE ⟨t + 1, hkv⟩ := by
            by_contra hle
            have hle' : idxE ⟨t + 1, hkv⟩ ≤ rA := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict (idxE ⟨t + 1, hkv⟩) rA hlt hrA_act; omega
            · rw [← heq, hkE] at hkA; omega
          have h1 : (idxO ⟨t, by omega⟩).1 < rA.1 := hrA_gt
          have h2 : rA.1 < (idxE ⟨t + 1, hkv⟩).1 := hrA_lt
          dsimp only [idxO, idxE] at h1 h2; omega
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hkm : k.1 < m
      · rw [(hActPrefix (idxE k)).mpr (by dsimp only [idxE]; omega),
            (hActPrefix (idxO k)).mpr (by dsimp only [idxO]; omega)]
      · have h1 : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = true := by
          cases hc : outRec0 (idxE k) ⟨lkey + 1, by omega⟩
          · have := (hActPrefix (idxE k)).mp hc; dsimp only [idxE] at this; omega
          · rfl
        have h2 : outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = true := by
          cases hc : outRec0 (idxO k) ⟨lkey + 1, by omega⟩
          · have := (hActPrefix (idxO k)).mp hc; dsimp only [idxO] at this; omega
          · rfl
        rw [h1, h2]
    · intro k hactE
      have hkm : k.1 < m := by
        have := (hActPrefix (idxE k)).mp hactE; dsimp only [idxE] at this; omega
      obtain ⟨i, j, hi, _, hj, _, hkj, hvj⟩ := hPairAt k hkm
      have hA := hOutSideA (idxE k) i hi
      have hB := hOutSideB (idxO k) j hj
      have hkbEq : keyBbits j = keyAbits i := bitsToNat_injective hkj
      refine ⟨hA.1, hB.1, fun b => ?_, fun b => ?_⟩
      · rw [hA.2.1 b, hB.2.1 b, hkbEq]
      · rw [hA.2.2 b, hB.2.2 b, hvj]
    · intro k hk hact'
      have hkm' : k.1 + 1 < m := by
        have := (hActPrefix (idxE ⟨k.1 + 1, hk⟩)).mp hact'; dsimp only [idxE] at this; omega
      have hactE := (hActPrefix (idxE k)).mpr (by dsimp only [idxE]; omega)
      obtain ⟨i₁, _, hi₁, ha₁, _, _, _, _⟩ := hPairAt k (by omega)
      obtain ⟨i₂, _, hi₂, ha₂, _, _, _, _⟩ := hPairAt ⟨k.1 + 1, hk⟩ hkm'
      have hlt := hActStrict (idxE k) (idxE ⟨k.1 + 1, hk⟩)
        (by show (idxE k).1 < (idxE ⟨k.1 + 1, hk⟩).1; dsimp only [idxE]; omega)
        (by dsimp only [idxE]; omega)
      have hk1 := hKeyA (idxE k) i₁ hi₁ ha₁
      have hk2 := hKeyA (idxE ⟨k.1 + 1, hk⟩) i₂ hi₂ ha₂
      have hkb1 : (fun b : Fin lkey => outRec0 (idxE k) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₁ := funext (hOutSideA (idxE k) i₁ hi₁).2.1
      have hkb2 : (fun b : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₂ := funext (hOutSideA (idxE ⟨k.1 + 1, hk⟩) i₂ hi₂).2.1
      rw [hkb1, hkb2]; exact ⟨hactE, by omega⟩

/-- Part 2: Arbitrary-width local 1-to-1 keyed active-record matching via Batcher bitonic sort. -/
private lemma batcher_matchPairsFun_bound {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (N_A N_B lkey v : ℕ) :
    let h : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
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
    netVol K matchPairsFun ≤
      (57 * C_arith + 6200) * 2 ^ h * (h + 1) ^ 2 * (lkey + v + h + 2) := by
  intro h recW matchPairsFun
  have hh : 1 ≤ h := le_max_left 1 _
  have hNAB_le : N_A + N_B ≤ 2 ^ h := by
    calc N_A + N_B ≤ 2 ^ Nat.clog 2 (N_A + N_B) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  let half : ℕ := 2 ^ (h - 1)
  have htwo_half : 2 * half = 2 ^ h := by
    dsimp only [half]
    have : 2 ^ h = 2 ^ (h - 1 + 1) := by congr 1; omega
    rw [this, pow_succ, Nat.mul_comm]
  let Kw : ℕ := lkey + 2
  let totW : ℕ := Kw + v
  obtain ⟨N_sort, hNsT, hNsE, hNsSz⟩ := netVol_exists_optimal (sortFun K h Kw v)
  obtain ⟨N_eqK, hEqKT, hEqKE, hEqKSz⟩ := condEqVecNet_exists (K := K) lkey
  obtain ⟨N_eqV, hEqVT, hEqVE, hEqVSz⟩ := condEqVecNet_exists (K := K) v
  let leFunK : (Fin (2 * lkey + 1) → Bool) → K := fun x =>
    if x ⟨2 * lkey, by omega⟩ =
        decide (bitsToNat (fun i : Fin lkey => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin lkey => x ⟨lkey + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunK
  let idxE (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1, by omega⟩
  let idxO (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1 + 1, by omega⟩
  let inWire (i : Fin (2 ^ h)) (b : Fin totW) :
      MatchVar N_A N_B h totW half ⊕ Fin ((N_A + N_B) * recW) :=
    if hA : i.1 < N_A then
      if hb0 : b.1 = 0 then Sum.inl .vFalse
      else if hb : b.1 ≤ lkey then
        Sum.inr ⟨i.1 * recW + 1 + (b.1 - 1), by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      else if hbl : b.1 = lkey + 1 then Sum.inl (.vInA ⟨i.1, hA⟩)
      else
        Sum.inr ⟨i.1 * recW + 1 + lkey + (b.1 - Kw), by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, Kw, totW] at h1 ⊢; omega⟩
    else if hB : i.1 < N_A + N_B then
      let j : Fin N_B := ⟨i.1 - N_A, by omega⟩
      if hb0 : b.1 = 0 then Sum.inl .vTrue
      else if hb : b.1 ≤ lkey then
        Sum.inr ⟨(N_A + j.1) * recW + 1 + (b.1 - 1), by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      else if hbl : b.1 = lkey + 1 then Sum.inl (.vInB j)
      else
        Sum.inr ⟨(N_A + j.1) * recW + 1 + lkey + (b.1 - Kw), by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, Kw, totW] at h1 ⊢; omega⟩
    else
      if b.1 = lkey + 1 then Sum.inl .vTrue else Sum.inl .vFalse
  let arity : MatchMod N_A N_B half → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mNotA _ => 2
    | .mNotB _ => 2
    | .mSort => 2 ^ h * (2 * totW)
    | .mPairFlags _ => 3
    | .mPairSides _ => 3
    | .mPairEqK _ => 1 + 2 * lkey
    | .mPairEqV _ => 1 + 2 * v
    | .mLeNext _ => 2 * lkey + 1
    | .mNextChk _ => 3
  let net : ∀ m : MatchMod N_A N_B half, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mNotA _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mNotB _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mSort => N_sort
    | .mPairFlags _ => singleVertNet 3 (fun a => if a 1 = !a 0 ∧ a 2 = a 0 then 1 else 0)
    | .mPairSides _ => singleVertNet 3 (fun a => if a 0 = true → a 1 = false ∧ a 2 = true then 1 else 0)
    | .mPairEqK _ => N_eqK
    | .mPairEqV _ => N_eqV
    | .mLeNext _ => N_le
    | .mNextChk _ => singleVertNet 3 (fun a => if a 0 = true → a 1 = true ∧ a 2 = false then 1 else 0)
  let wire : ∀ m : MatchMod N_A N_B half,
      Fin (arity m) → MatchVar N_A N_B h totW half ⊕ Fin ((N_A + N_B) * recW)
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mNotA i => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        else Sum.inl (.vInA i)
    | .mNotB j => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        else Sum.inl (.vInB j)
    | .mSort => fun p =>
        let pr := finProdFinEquiv.symm p
        if hlt : pr.2.1 < totW then inWire pr.1 ⟨pr.2.1, hlt⟩
        else Sum.inl (.vOut pr.1 ⟨pr.2.1 - totW, by dsimp only [totW, Kw] at *; omega⟩)
    | .mPairFlags k => fun q =>
        if q.1 = 0 then Sum.inl (.vOut (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩)
        else if q.1 = 1 then Sum.inl (.vActE k)
        else Sum.inl (.vOut (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩)
    | .mPairSides k => fun q =>
        if q.1 = 0 then Sum.inl (.vActE k)
        else if q.1 = 1 then Sum.inl (.vOut (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩)
        else Sum.inl (.vOut (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩)
    | .mPairEqK k => fun q =>
        if hq0 : q.1 = 0 then Sum.inl (.vActE k)
        else if hq : q.1 < 1 + lkey then
          Sum.inl (.vOut (idxE k) ⟨q.1, by dsimp only [totW, Kw]; omega⟩)
        else
          Sum.inl (.vOut (idxO k) ⟨q.1 - lkey, by
            have hq_lt : q.1 < 1 + 2 * lkey := q.2; dsimp only [totW, Kw]; omega⟩)
    | .mPairEqV k => fun q =>
        if hq0 : q.1 = 0 then Sum.inl (.vActE k)
        else if hq : q.1 < 1 + v then
          Sum.inl (.vOut (idxE k) ⟨Kw + (q.1 - 1), by dsimp only [totW, Kw]; omega⟩)
        else
          Sum.inl (.vOut (idxO k) ⟨Kw + (q.1 - 1 - v), by
            have hq_lt : q.1 < 1 + 2 * v := q.2; dsimp only [totW, Kw]; omega⟩)
    | .mLeNext k => fun q =>
        if hk : k.1 + 1 < half then
          let k' : Fin half := ⟨k.1 + 1, hk⟩
          if hq1 : q.1 < lkey then
            Sum.inl (.vOut (idxE k') ⟨q.1 + 1, by dsimp only [totW, Kw]; omega⟩)
          else if hq2 : q.1 < 2 * lkey then
            Sum.inl (.vOut (idxE k) ⟨q.1 - lkey + 1, by dsimp only [totW, Kw]; omega⟩)
          else Sum.inl (.vLeN k)
        else
          if q.1 < 2 * lkey then Sum.inl .vFalse else Sum.inl (.vLeN k)
    | .mNextChk k => fun q =>
        if hk : k.1 + 1 < half then
          let k' : Fin half := ⟨k.1 + 1, hk⟩
          if q.1 = 0 then Sum.inl (.vActE k')
          else if q.1 = 1 then Sum.inl (.vActE k)
          else Sum.inl (.vLeN k)
        else Sum.inl .vFalse
  have hTriv : ∀ m : MatchMod N_A N_B half, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [arity, net] <;>
      first | exact singleVertNet_triv (by omega) _ | exact hNsT | exact hEqKT | exact hEqVT | exact hLeT
  obtain ⟨N, hNt, hNe, hNsz⟩ :=
    compileTrivModNet (MatchVar N_A N_B h totW half) (MatchMod N_A N_B half) arity net hTriv wire
  have hEq : N.eval = matchPairsFun := by
    funext x
    rw [hNe x]
    let actA (i : Fin N_A) : Bool :=
      x ⟨i.1 * recW, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyAbits (i : Fin N_A) (b : Fin lkey) : Bool :=
      x ⟨i.1 * recW + 1 + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valA (i : Fin N_A) (b : Fin v) : Bool :=
      x ⟨i.1 * recW + 1 + lkey + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let actB (j : Fin N_B) : Bool :=
      x ⟨(N_A + j.1) * recW, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyBbits (j : Fin N_B) (b : Fin lkey) : Bool :=
      x ⟨(N_A + j.1) * recW + 1 + b.1, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valB (j : Fin N_B) (b : Fin v) : Bool :=
      x ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let inRec0 (i : Fin (2 ^ h)) (b : Fin totW) : Bool :=
      matchInRec actA keyAbits valA actB keyBbits valB i b
    let inSortKey (i : Fin (2 ^ h)) : ℕ :=
      matchInSortKey actA keyAbits valA actB keyBbits valB i
    obtain ⟨π0, hπ0⟩ := stable_sort_perm_exists inSortKey
    let outRec0 (r : Fin (2 ^ h)) (b : Fin totW) : Bool := inRec0 (π0 r) b
    let good : MatchVar N_A N_B h totW half → Bool
      | .vFalse => false
      | .vTrue => true
      | .vInA i => !actA i
      | .vInB j => !actB j
      | .vOut r b => outRec0 r b
      | .vActE k => !outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩
      | .vLeN k =>
          if hk : k.1 + 1 < half then
            decide (bitsToNat (fun b : Fin lkey =>
                outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
              bitsToNat (fun b : Fin lkey =>
                outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩))
          else true
    let okPairs : Prop :=
      (∀ k : Fin half,
        outRec0 (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩) ∧
      (∀ k : Fin half, outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false →
        outRec0 (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = false ∧
        outRec0 (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = true ∧
        (∀ b : Fin lkey,
          outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxO k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ∧
        (∀ b : Fin v,
          outRec0 (idxE k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxO k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩)) ∧
      (∀ (k : Fin half) (hk : k.1 + 1 < half),
        outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false →
          outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false ∧
          bitsToNat (fun b : Fin lkey =>
            outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) <
          bitsToNat (fun b : Fin lkey =>
            outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩))
    let matchCond : Prop :=
      (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true →
        bitsToNat (keyAbits i₁) = bitsToNat (keyAbits i₂) → i₁ = i₂) ∧
      (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true →
        bitsToNat (keyBbits j₁) = bitsToNat (keyBbits j₂) → j₁ = j₂) ∧
      (∀ i : Fin N_A, actA i = true →
        ∃ j : Fin N_B, actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i) ∧
      (∀ j : Fin N_B, actB j = true →
        ∃ i : Fin N_A, actA i = true ∧
          bitsToNat (keyAbits i) = bitsToNat (keyBbits j) ∧ valA i = valB j)
    have hOkIff : okPairs ↔ matchCond :=
      matchPairs_spec_iff hh hNAB_le actA keyAbits valA actB keyBbits valB π0 hπ0
    have hprod_eval : ∀ assign : MatchVar N_A N_B h totW half → Bool,
        (∏ m : MatchMod N_A N_B half, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then matchPairsFun x else 0 := by
      intro assign
      have h01 : ∀ m : MatchMod N_A N_B half,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_sort.eval _ = 0 ∨ _; rw [hNsE]; unfold sortFun; dsimp only; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_eqK.eval _ = 0 ∨ _; rw [hEqKE]; split_ifs <;> simp
        · change N_eqV.eval _ = 0 ∨ _; rw [hEqVE]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunK]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : MatchMod N_A N_B half,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ okPairs) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1; simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1; simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hA : ∀ i : Fin N_A, assign (.vInA i) = !actA i := by
            intro i; have h1 := hall (.mNotA i); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at h1
            dsimp only [actA]
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hB : ∀ j : Fin N_B, assign (.vInB j) = !actB j := by
            intro j; have h1 := hall (.mNotB j); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at h1
            dsimp only [actB]
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hInEq : ∀ (i : Fin (2 ^ h)) (b : Fin totW),
              Sum.elim assign x (inWire i b) = inRec0 i b := by
            intro i b; dsimp only [inWire, inRec0]; unfold matchInRec
            by_cases hiA : i.1 < N_A
            · rw [dif_pos hiA, dif_pos hiA]
              by_cases hb0 : b.1 = 0
              · simp [hb0, hF]
              · rw [dif_neg hb0, dif_neg hb0]
                by_cases hb1 : b.1 ≤ lkey
                · simp [hb1, keyAbits]
                · rw [dif_neg hb1, dif_neg hb1]
                  by_cases hb2 : b.1 = lkey + 1
                  · simp [hb2, hA]
                  · simp [hb2, valA, Kw]
            · rw [dif_neg hiA, dif_neg hiA]
              by_cases hiB : i.1 < N_A + N_B
              · rw [dif_pos hiB, dif_pos hiB]
                by_cases hb0 : b.1 = 0
                · simp [hb0, hT]
                · rw [dif_neg hb0, dif_neg hb0]
                  by_cases hb1 : b.1 ≤ lkey
                  · simp [hb1, keyBbits]
                  · rw [dif_neg hb1, dif_neg hb1]
                    by_cases hb2 : b.1 = lkey + 1
                    · simp [hb2, hB]
                    · simp [hb2, valB, Kw]
              · rw [dif_neg hiB, dif_neg hiB]
                by_cases hb2 : b.1 = lkey + 1
                · simp [hb2, hT]
                · simp [hb2, hF]
          have hOutEq : ∀ r b, assign (.vOut r b) = outRec0 r b := by
            have hS := hall .mSort; change N_sort.eval _ = 1 at hS
            rw [hNsE] at hS; unfold sortFun at hS; dsimp only at hS
            have hex : ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
                (∀ r, (fun b : Fin totW => assign (.vOut r b)) = inRec0 (π r)) ∧
                (∀ i j : Fin (2 ^ h), i < j →
                  inSortKey (π i) < inSortKey (π j) ∨ (inSortKey (π i) = inSortKey (π j) ∧ π i < π j)) := by
              by_contra hno
              have hPneg : ¬ ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
                  (∀ r, (fun b : Fin (Kw + v) => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) =
                    (fun b : Fin (Kw + v) => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (π r, ⟨b.1, by omega⟩))))) ∧
                  (∀ i j : Fin (2 ^ h), i < j →
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (i, ⟨Kw + v + b.1, by omega⟩)))) <
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (j, ⟨Kw + v + b.1, by omega⟩)))) ∨
                    (bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (i, ⟨Kw + v + b.1, by omega⟩)))) =
                     bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (j, ⟨Kw + v + b.1, by omega⟩)))) ∧ π i < π j)) := by
                rintro ⟨π, hπr, hπk⟩
                have hrow : ∀ r, (fun b : Fin totW => assign (.vOut r b)) = inRec0 (π r) := by
                  intro r; funext b; have hb := congrFun (hπr r) b
                  dsimp only [wire] at hb
                  simp only [Equiv.symm_apply_apply] at hb
                  have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                  have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                  simp only [hnot, ↓reduceDIte, b.2, hsub, Sum.elim_inl] at hb
                  rw [hInEq] at hb; exact hb
                apply hno; refine ⟨π, hrow, fun i j hij => ?_⟩
                have hk_eq : ∀ r : Fin (2 ^ h),
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) =
                    inSortKey (π r) := by
                  intro r; dsimp only [inSortKey]; unfold matchInSortKey; congr 1; funext b
                  dsimp only [wire]; simp only [Equiv.symm_apply_apply]
                  have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                  have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                  simp only [hnot, ↓reduceDIte, hsub, Sum.elim_inl]
                  exact congrFun (hrow r) ⟨b.1, by dsimp only [totW, Kw]; omega⟩
                have hkij := hπk i j hij
                rwa [hk_eq i, hk_eq j] at hkij
              rw [if_neg hPneg] at hS; exact zero_ne_one hS
            obtain ⟨π, hπr, hπk⟩ := hex
            have hπeq : π = π0 := stable_sort_perm_unique inSortKey π π0 hπk hπ0
            subst hπeq
            intro r b; exact congrFun (hπr r) b
          have hActE : ∀ k : Fin half,
              assign (.vActE k) = !outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ ∧
              outRec0 (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ := by
            intro k; have h1 := hall (.mPairFlags k); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hOutEq] at h1
            by_contra hc; rw [if_neg hc] at h1; exact zero_ne_one h1
          have hLeN : ∀ k : Fin half, assign (.vLeN k) = good (.vLeN k) := by
            intro k; have h1 := hall (.mLeNext k); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunK] at h1
            by_cases hk : k.1 + 1 < half
            · have ha : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]; simp [hk, i.2, hOutEq]
              have hb : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]
                have hlt1 : ¬ (lkey + i.1 < lkey) := by omega
                have hlt2 : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt1, hlt2, hOutEq]
              have hc : Sum.elim assign x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = assign (.vLeN k) := by
                dsimp only [wire]
                have h1 : ¬ (2 * lkey < lkey) := by omega
                have h2 : ¬ (2 * lkey < 2 * lkey) := by omega
                simp [hk, h1, h2]
              simp only [ha, hb, hc] at h1
              have hres : assign (.vLeN k) = decide (bitsToNat (fun i : Fin lkey =>
                  outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
                bitsToNat (fun i : Fin lkey =>
                  outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩)) := by
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hk] using hres
            · have ha : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : i.1 < 2 * lkey := by omega
                simp [hk, hlt, hF]
              have hb : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt, hF]
              have hc : Sum.elim assign x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = assign (.vLeN k) := by
                dsimp only [wire]; simp [hk]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true] at h1
              have hres : assign (.vLeN k) = true := by
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hk] using hres
          have hAssEq : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vInA i => exact hA i
            | vInB j => exact hB j
            | vOut r b => exact hOutEq r b
            | vActE k => exact (hActE k).1
            | vLeN k => exact hLeN k
          refine ⟨hAssEq, fun k => (hActE k).2, ?_, ?_⟩
          · intro k hact0
            have hactE : assign (.vActE k) = true := by rw [(hActE k).1, hact0]; rfl
            have hS := hall (.mPairSides k); dsimp only [net, wire] at hS
            rw [singleVertNet_eval] at hS
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hactE, hOutEq] at hS
            have hSide : outRec0 (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = false ∧
                outRec0 (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = true := by
              by_contra hc; rw [if_neg (fun h => hc (h trivial))] at hS; exact zero_ne_one hS
            have hK := hall (.mPairEqK k); change N_eqK.eval _ = 1 at hK; rw [hEqKE] at hK
            have hKeq : ∀ b : Fin lkey,
                outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxO k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := by
              have h0w : Sum.elim assign x (wire (.mPairEqK k) ⟨0, by dsimp only [arity]; omega⟩) = true := by
                simpa [wire] using hactE
              simp only [h0w] at hK
              by_contra hno; obtain ⟨b, hb⟩ := not_forall.mp hno
              have hneg : ¬ (∀ b : Fin lkey,
                  Sum.elim assign x (wire (.mPairEqK k) ⟨1 + b.1, by dsimp only [arity]; omega⟩) =
                  Sum.elim assign x (wire (.mPairEqK k) ⟨1 + lkey + b.1, by dsimp only [arity]; omega⟩)) := by
                intro hf; have hfb := hf b; dsimp only [wire] at hfb
                have h1 : 1 + b.1 ≠ 0 := by omega
                have h2 : 1 + b.1 < 1 + lkey := by omega
                have h3 : 1 + lkey + b.1 ≠ 0 := by omega
                have h4 : ¬ (1 + lkey + b.1 < 1 + lkey) := by omega
                simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, hOutEq] at hfb
                have h1' : (⟨1 + b.1, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                have h2' : (⟨1 + lkey + b.1 - lkey, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                rw [h1', h2'] at hfb; exact hb hfb
              simp only [hneg, true_imp_iff, ↓reduceIte] at hK; exact zero_ne_one hK
            have hV := hall (.mPairEqV k); change N_eqV.eval _ = 1 at hV; rw [hEqVE] at hV
            have hVeq : ∀ b : Fin v,
                outRec0 (idxE k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxO k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := by
              have h0w : Sum.elim assign x (wire (.mPairEqV k) ⟨0, by dsimp only [arity]; omega⟩) = true := by
                simpa [wire] using hactE
              simp only [h0w] at hV
              by_contra hno; obtain ⟨b, hb⟩ := not_forall.mp hno
              have hneg : ¬ (∀ b : Fin v,
                  Sum.elim assign x (wire (.mPairEqV k) ⟨1 + b.1, by dsimp only [arity]; omega⟩) =
                  Sum.elim assign x (wire (.mPairEqV k) ⟨1 + v + b.1, by dsimp only [arity]; omega⟩)) := by
                intro hf; have hfb := hf b; dsimp only [wire] at hfb
                have h1 : 1 + b.1 ≠ 0 := by omega
                have h2 : 1 + b.1 < 1 + v := by omega
                have h3 : 1 + v + b.1 ≠ 0 := by omega
                have h4 : ¬ (1 + v + b.1 < 1 + v) := by omega
                simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, hOutEq] at hfb
                have h1' : (⟨Kw + (1 + b.1 - 1), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                have h2' : (⟨Kw + (1 + v + b.1 - 1 - v), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                rw [h1', h2'] at hfb; exact hb hfb
              simp only [hneg, true_imp_iff, ↓reduceIte] at hV; exact zero_ne_one hV
            exact ⟨hSide.1, hSide.2, hKeq, hVeq⟩
          · intro k hk hact'
            have hN := hall (.mNextChk k); dsimp only [net, wire] at hN
            rw [singleVertNet_eval] at hN
            simp only [hk, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one,
              Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              (hActE ⟨k.1 + 1, hk⟩).1, hact', Bool.not_false, (hActE k).1, hLeN k, good] at hN
            have hboth : (!outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩) = true ∧
                decide (bitsToNat (fun b : Fin lkey =>
                    outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
                  bitsToNat (fun b : Fin lkey =>
                    outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩)) = false := by
              by_contra hc; rw [if_neg (fun h => hc (h trivial))] at hN; exact zero_ne_one hN
            refine ⟨by simpa using hboth.1, ?_⟩
            have hnotle := of_decide_eq_false hboth.2; omega
        · rintro ⟨rfl, hOeq, hPair, hNext⟩ m
          have hInGood : ∀ (i : Fin (2 ^ h)) (b : Fin totW),
              Sum.elim good x (inWire i b) = inRec0 i b := by
            intro i b; dsimp only [inWire, inRec0]; unfold matchInRec
            by_cases hiA : i.1 < N_A
            · rw [dif_pos hiA, dif_pos hiA]
              by_cases hb0 : b.1 = 0
              · simp [hb0, good]
              · rw [dif_neg hb0, dif_neg hb0]
                by_cases hb1 : b.1 ≤ lkey
                · simp [hb1, keyAbits]
                · rw [dif_neg hb1, dif_neg hb1]
                  by_cases hb2 : b.1 = lkey + 1
                  · simp [hb2, good]
                  · simp [hb2, valA, Kw]
            · rw [dif_neg hiA, dif_neg hiA]
              by_cases hiB : i.1 < N_A + N_B
              · rw [dif_pos hiB, dif_pos hiB]
                by_cases hb0 : b.1 = 0
                · simp [hb0, good]
                · rw [dif_neg hb0, dif_neg hb0]
                  by_cases hb1 : b.1 ≤ lkey
                  · simp [hb1, keyBbits]
                  · rw [dif_neg hb1, dif_neg hb1]
                    by_cases hb2 : b.1 = lkey + 1
                    · simp [hb2, good]
                    · simp [hb2, valB, Kw]
              · rw [dif_neg hiB, dif_neg hiB]
                by_cases hb2 : b.1 = lkey + 1
                · simp [hb2, good]
                · simp [hb2, good]
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mNotA i => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mNotB j => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mSort =>
            change N_sort.eval _ = 1; rw [hNsE]; unfold sortFun; dsimp only
            refine if_pos ⟨π0, ?_, ?_⟩
            · intro r; funext b; dsimp only [wire]
              simp only [Equiv.symm_apply_apply]
              have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
              have hb : b.1 < totW := b.2
              have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
              simp only [hnot, ↓reduceDIte, hb, hsub, Sum.elim_inl, good]
              exact (hInGood (π0 r) ⟨b.1, hb⟩).symm
            · intro i j hij
              have hk_eq : ∀ r : Fin (2 ^ h),
                  bitsToNat (fun b : Fin Kw => Sum.elim good x
                    (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) = inSortKey (π0 r) := by
                intro r; dsimp only [inSortKey]; unfold matchInSortKey; congr 1; funext b; dsimp only [wire]
                simp only [Equiv.symm_apply_apply]
                have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                simp [hnot, hsub, good, outRec0, inRec0]
              simp only [hk_eq i, hk_eq j]; exact hπ0 i j hij
          | mPairFlags k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            exact if_pos ⟨rfl, hOeq k⟩
          | mPairSides k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            refine if_pos fun hact => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [good] at hact; simpa using hact
            exact ⟨(hPair k hact0).1, (hPair k hact0).2.1⟩
          | mPairEqK k =>
            change N_eqK.eval _ = 1; rw [hEqKE]
            refine if_pos fun hact b => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [wire, good] at hact; simpa using hact
            dsimp only [wire]
            have h1 : 1 + b.1 ≠ 0 := by omega
            have h2 : 1 + b.1 < 1 + lkey := by omega
            have h3 : 1 + lkey + b.1 ≠ 0 := by omega
            have h4 : ¬ (1 + lkey + b.1 < 1 + lkey) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, good]
            have h1' : (⟨1 + b.1, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            have h2' : (⟨1 + lkey + b.1 - lkey, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1', h2']; exact (hPair k hact0).2.2.1 b
          | mPairEqV k =>
            change N_eqV.eval _ = 1; rw [hEqVE]
            refine if_pos fun hact b => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [wire, good] at hact; simpa using hact
            dsimp only [wire]
            have h1 : 1 + b.1 ≠ 0 := by omega
            have h2 : 1 + b.1 < 1 + v := by omega
            have h3 : 1 + v + b.1 ≠ 0 := by omega
            have h4 : ¬ (1 + v + b.1 < 1 + v) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, good]
            have h1' : (⟨Kw + (1 + b.1 - 1), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            have h2' : (⟨Kw + (1 + v + b.1 - 1 - v), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1', h2']; exact (hPair k hact0).2.2.2 b
          | mLeNext k =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunK]
            by_cases hk : k.1 + 1 < half
            · refine if_pos ?_
              have ha : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]; simp [hk, i.2, good]
              have hb : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]
                have hlt1 : ¬ (lkey + i.1 < lkey) := by omega
                have hlt2 : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt1, hlt2, good]
              have hc : Sum.elim good x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = good (.vLeN k) := by
                dsimp only [wire]
                have h1 : ¬ (2 * lkey < lkey) := by omega
                have h2 : ¬ (2 * lkey < 2 * lkey) := by omega
                simp [hk, h1, h2]
              simp only [ha, hb, hc, good, hk, ↓reduceDIte]
            · refine if_pos ?_
              have ha : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : i.1 < 2 * lkey := by omega
                simp [hk, hlt, good]
              have hb : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt, good]
              have hc : Sum.elim good x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = good (.vLeN k) := by
                dsimp only [wire]; simp [hk]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true, good, hk, ↓reduceDIte]
          | mNextChk k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            by_cases hk : k.1 + 1 < half
            · refine if_pos fun hact' => ?_
              have hact0 : outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
                simp only [hk, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inl, good] at hact'
                simpa using hact'
              obtain ⟨hprev, hlt⟩ := hNext k hk hact0
              simp only [hk, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
                Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, good, hprev, Bool.not_false,
                true_and]
              exact decide_eq_false (by omega)
            · refine if_pos fun hc => ?_
              simp [hk, good] at hc
      by_cases hg : assign = good
      · rw [if_pos hg]
        dsimp only [matchPairsFun]
        by_cases hmc : matchCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hOkIff.mpr hmc⟩), if_pos hmc]
        · rw [if_neg (fun h => hmc (hOkIff.mp (hAllIff.mp h).2)), if_neg hmc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    simp_rw [hprod_eval]
    exact sum_ite_eq_val good (matchPairsFun x)
  -- Volume bound (pure ℕ arithmetic via Batcher sort bound)
  have hS_nat : netVol K matchPairsFun ≤
      (∑ m : MatchMod N_A N_B half, 3 * (net m).size) +
      Fintype.card (MatchVar N_A N_B h totW half) + (N_A + N_B) * recW :=
    le_trans (netVol_le_of_exists N hNt hEq) hNsz
  have hModSum : (∑ m : MatchMod N_A N_B half, 3 * (net m).size) ≤
      3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK +
      9 * (N_A + N_B) + half * (45 * (lkey + 1) + 45 * (v + 1) + 36) + 12 := by
    rw [Fintype.sum_equiv (matchModEquiv N_A N_B half)
      (fun m => 3 * (net m).size)
      (fun y => 3 * (net ((matchModEquiv N_A N_B half).symm y)).size)
      (fun m => by cases m <;> rfl)]
    rw [Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
    have sF : (∑ _u : Unit, 3 * (net .mFalse).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have sT : (∑ _u : Unit, 3 * (net .mTrue).size) = 6 := by rw [Fintype.sum_unique]; rfl
    have sA : (∑ i : Fin N_A, 3 * (net (.mNotA i)).size) = 9 * N_A := by
      have : ∀ i : Fin N_A, 3 * (net (.mNotA i)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sB : (∑ j : Fin N_B, 3 * (net (.mNotB j)).size) = 9 * N_B := by
      have : ∀ j : Fin N_B, 3 * (net (.mNotB j)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sS : (∑ _u : Unit, 3 * (net .mSort).size) = 3 * netVol K (sortFun K h Kw v) := by
      rw [Fintype.sum_unique]; exact congrArg (3 * ·) hNsSz
    have sPF : (∑ k : Fin half, 3 * (net (.mPairFlags k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mPairFlags k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sPS : (∑ k : Fin half, 3 * (net (.mPairSides k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mPairSides k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sPK : (∑ k : Fin half, 3 * (net (.mPairEqK k)).size) ≤ half * (45 * (lkey + 1)) := by
      calc (∑ _k : Fin half, 3 * N_eqK.size) = half * (3 * N_eqK.size) := by simp
        _ ≤ half * (45 * (lkey + 1)) := Nat.mul_le_mul_left half (by omega)
    have sPV : (∑ k : Fin half, 3 * (net (.mPairEqV k)).size) ≤ half * (45 * (v + 1)) := by
      calc (∑ _k : Fin half, 3 * N_eqV.size) = half * (3 * N_eqV.size) := by simp
        _ ≤ half * (45 * (v + 1)) := Nat.mul_le_mul_left half (by omega)
    have sLN : (∑ k : Fin half, 3 * (net (.mLeNext k)).size) = 3 * half * netVol K leFunK := by
      change (∑ _k : Fin half, 3 * N_le.size) = _; rw [hLeSz]; simp; ring
    have sNC : (∑ k : Fin half, 3 * (net (.mNextChk k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mNextChk k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    dsimp only [matchModEquiv, Equiv.symm_apply_apply]
    change ((∑ _u : Unit, 3 * (net .mFalse).size) +
      ((∑ _u : Unit, 3 * (net .mTrue).size) +
      ((∑ i : Fin N_A, 3 * (net (.mNotA i)).size) +
      ((∑ j : Fin N_B, 3 * (net (.mNotB j)).size) +
       (∑ _u : Unit, 3 * (net .mSort).size))))) +
      ((∑ k : Fin half, 3 * (net (.mPairFlags k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairSides k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairEqK k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairEqV k)).size) +
      ((∑ k : Fin half, 3 * (net (.mLeNext k)).size) +
       (∑ k : Fin half, 3 * (net (.mNextChk k)).size)))))) ≤ _
    rw [sF, sT, sA, sB, sS, sPF, sPS, sLN, sNC]
    have hadd : 12 * half + 12 * half + 12 * half = half * 36 := by ring
    linarith
  have hCardInt : Fintype.card (MatchVar N_A N_B h totW half) =
      2 + N_A + N_B + 2 ^ h * totW + 2 * half := by
    rw [Fintype.card_congr (matchVarEquiv N_A N_B h totW half)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
    omega
  let Btot : ℕ := lkey + v + h + 2
  have hBtot_ge : 3 ≤ Btot := by dsimp only [Btot]; omega
  have h1_le_h1 : 1 ≤ (h + 1) ^ 2 := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (h + 1) * (h + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (h + 1) ^ 2 := by ring
  have h2h_ge : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
  have hSortB : 3 * netVol K (sortFun K h Kw v) ≤
      6 * (9 * C_arith + 1000) * 2 ^ h * (h + 1) ^ 2 * Btot := by
    have h1 := batcher_sortFun_bound (K := K) C_arith hCa hLe h Kw v
    have hKwB : Kw + v + h + 1 ≤ 2 * Btot := by dsimp only [Kw, Btot]; omega
    calc 3 * netVol K (sortFun K h Kw v)
        ≤ 3 * ((9 * C_arith + 1000) * 2 ^ h * (h + 1) ^ 2 * (Kw + v + h + 1)) :=
          Nat.mul_le_mul_left 3 h1
      _ ≤ 3 * ((9 * C_arith + 1000) * 2 ^ h * (h + 1) ^ 2 * (2 * Btot)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hKwB)
      _ = 6 * (9 * C_arith + 1000) * 2 ^ h * (h + 1) ^ 2 * Btot := by ring
  have hLeB : 3 * half * netVol K leFunK ≤ 3 * C_arith * 2 ^ h * (h + 1) ^ 2 * Btot := by
    have h1 := hLe lkey
    have h2 : 3 * half * netVol K leFunK ≤ 3 * C_arith * (2 ^ h * Btot) := by
      calc 3 * half * netVol K leFunK
          ≤ 3 * half * (C_arith * (lkey + 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ 3 * (2 ^ h) * (C_arith * Btot) := by
            have hhf : half ≤ 2 ^ h := by omega
            have hlk : lkey + 1 ≤ Btot := by dsimp only [Btot]; omega
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hhf) (Nat.mul_le_mul_left C_arith hlk)
        _ = 3 * C_arith * (2 ^ h * Btot) := by ring
    calc 3 * half * netVol K leFunK
        ≤ 3 * C_arith * (2 ^ h * Btot) := h2
      _ = 3 * C_arith * 2 ^ h * 1 * Btot := by ring
      _ ≤ 3 * C_arith * 2 ^ h * (h + 1) ^ 2 * Btot :=
          Nat.mul_le_mul_right Btot (Nat.mul_le_mul_left _ h1_le_h1)
  have hRemB : half * (45 * (lkey + 1) + 45 * (v + 1) + 36) +
      2 ^ h * totW + (N_A + N_B) * recW + (10 * (N_A + N_B) + 2 * half + 14) ≤
      200 * 2 ^ h * (h + 1) ^ 2 * Btot := by
    have hlv1 : 45 * (lkey + 1) + 45 * (v + 1) + 36 ≤ 126 * Btot := by dsimp only [Btot]; omega
    have hhalf_le : half * (45 * (lkey + 1) + 45 * (v + 1) + 36) ≤ 63 * (2 ^ h * Btot) := by
      calc half * (45 * (lkey + 1) + 45 * (v + 1) + 36) ≤ half * (126 * Btot) :=
            Nat.mul_le_mul_left half hlv1
        _ = 63 * (2 * half * Btot) := by ring
        _ = 63 * (2 ^ h * Btot) := by rw [htwo_half]
    have hNAB_rec : (N_A + N_B) * recW ≤ 2 ^ h * Btot :=
      Nat.mul_le_mul hNAB_le (by dsimp only [recW, Btot]; omega)
    have h2h_tot : 2 ^ h * totW ≤ 2 ^ h * Btot :=
      Nat.mul_le_mul_left _ (by dsimp only [totW, Kw, Btot]; omega)
    have hsmall : 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * (2 ^ h * Btot) := by
      have h1 : 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * 2 ^ h := by omega
      calc 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * 2 ^ h := h1
        _ = 30 * (2 ^ h * 1) := by ring
        _ ≤ 30 * (2 ^ h * Btot) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left _ (by omega))
    have hsum200 : half * (45 * (lkey + 1) + 45 * (v + 1) + 36) +
        2 ^ h * totW + (N_A + N_B) * recW + (10 * (N_A + N_B) + 2 * half + 14) ≤
        200 * (2 ^ h * Btot) := by omega
    calc _ ≤ 200 * (2 ^ h * Btot) := hsum200
      _ = 200 * 2 ^ h * 1 * Btot := by ring
      _ ≤ 200 * 2 ^ h * (h + 1) ^ 2 * Btot :=
          Nat.mul_le_mul_right Btot (Nat.mul_le_mul_left _ h1_le_h1)
  have hRHS : (57 * C_arith + 6200) * 2 ^ h * (h + 1) ^ 2 * Btot =
      6 * (9 * C_arith + 1000) * 2 ^ h * (h + 1) ^ 2 * Btot +
      3 * C_arith * 2 ^ h * (h + 1) ^ 2 * Btot +
      200 * 2 ^ h * (h + 1) ^ 2 * Btot := by ring
  rw [hCardInt] at hS_nat
  have hComb : netVol K matchPairsFun ≤
      3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK +
      (half * (45 * (lkey + 1) + 45 * (v + 1) + 36) +
       2 ^ h * totW + (N_A + N_B) * recW + (10 * (N_A + N_B) + 2 * half + 14)) := by omega
  change netVol K matchPairsFun ≤ (57 * C_arith + 6200) * 2 ^ h * (h + 1) ^ 2 * Btot
  rw [hRHS]
  exact le_trans hComb (Nat.add_le_add (Nat.add_le_add hSortB hLeB) hRemB)

/-! ## Section 5: Part 3 — Single-Slot Universal Seat-Pool Compiler -/

private inductive SeatVar (S : ℕ) (PortIdx : Type) : Type
  | vFalse
  | vTrue
  | vDegOk (s : Fin S)
  | vPortLe (q : PortIdx)
  | vPortAct (q : PortIdx)
  | vPortVal (q : PortIdx)
  deriving DecidableEq

private def seatVarEquiv (S : ℕ) (PortIdx : Type) :
    SeatVar S PortIdx ≃ Unit ⊕ Unit ⊕ Fin S ⊕ PortIdx ⊕ PortIdx ⊕ PortIdx where
  toFun
    | .vFalse => Sum.inl ()
    | .vTrue => Sum.inr (Sum.inl ())
    | .vDegOk s => Sum.inr (Sum.inr (Sum.inl s))
    | .vPortLe q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .vPortAct q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | .vPortVal q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))
  invFun
    | Sum.inl () => .vFalse
    | Sum.inr (Sum.inl ()) => .vTrue
    | Sum.inr (Sum.inr (Sum.inl s)) => .vDegOk s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .vPortLe q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .vPortAct q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))) => .vPortVal q
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | s | q | q | q <;> rfl

private instance instFintypeSeatVar (S : ℕ) (PortIdx : Type) [Fintype PortIdx] :
    Fintype (SeatVar S PortIdx) :=
  Fintype.ofEquiv _ (seatVarEquiv S PortIdx).symm

private inductive SeatTrivMod (S : ℕ) (PortIdx : Type) : Type
  | mFalse
  | mTrue
  | mDegLe (s : Fin S)
  | mDegChk (s : Fin S)
  | mPortLe (q : PortIdx)
  | mPortAct (q : PortIdx)
  | mPortZero (q : PortIdx)
  | mMatch
  deriving DecidableEq

private def seatTrivModEquiv (S : ℕ) (PortIdx : Type) :
    SeatTrivMod S PortIdx ≃
      (Unit ⊕ Unit ⊕ Unit) ⊕ (Fin S ⊕ Fin S) ⊕ (PortIdx ⊕ PortIdx ⊕ PortIdx) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr ()))
    | .mDegLe s => Sum.inr (Sum.inl (Sum.inl s))
    | .mDegChk s => Sum.inr (Sum.inl (Sum.inr s))
    | .mPortLe q => Sum.inr (Sum.inr (Sum.inl q))
    | .mPortAct q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .mPortZero q => Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr ())) => .mMatch
    | Sum.inr (Sum.inl (Sum.inl s)) => .mDegLe s
    | Sum.inr (Sum.inl (Sum.inr s)) => .mDegChk s
    | Sum.inr (Sum.inr (Sum.inl q)) => .mPortLe q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .mPortAct q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => .mPortZero q
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩) | (s | s) | (q | q | q) <;> rfl

private instance instFintypeSeatTrivMod (S : ℕ) (PortIdx : Type) [Fintype PortIdx] :
    Fintype (SeatTrivMod S PortIdx) :=
  Fintype.ofEquiv _ (seatTrivModEquiv S PortIdx).symm

private lemma sum_seatTrivMod {S : ℕ} {PortIdx : Type} [Fintype PortIdx]
    (f : SeatTrivMod S PortIdx → ℕ) :
    (∑ tm : SeatTrivMod S PortIdx, f tm) =
      f .mFalse + f .mTrue + f .mMatch +
      (∑ s : Fin S, f (.mDegLe s)) + (∑ s : Fin S, f (.mDegChk s)) +
      (∑ q : PortIdx, f (.mPortLe q)) + (∑ q : PortIdx, f (.mPortAct q)) +
      (∑ q : PortIdx, f (.mPortZero q)) := by
  rw [Fintype.sum_equiv (seatTrivModEquiv S PortIdx) f
    (fun y => f ((seatTrivModEquiv S PortIdx).symm y)) (fun tm => by cases tm <;> rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, seatTrivModEquiv, Equiv.symm_apply_apply]
  change (f .mFalse + (f .mTrue + f .mMatch)) +
    (((∑ s : Fin S, f (.mDegLe s)) + (∑ s : Fin S, f (.mDegChk s))) +
     ((∑ q : PortIdx, f (.mPortLe q)) + ((∑ q : PortIdx, f (.mPortAct q)) +
      (∑ q : PortIdx, f (.mPortZero q))))) = _
  omega

private lemma seatPool_size_arith (C_arith S totPorts T_in B_v B_p N_match_sz N_le_sz N_sz : ℕ)
    (hS_le_tot : S ≤ totPorts)
    (hLeB : N_le_sz ≤ C_arith * (B_p + 1))
    (hMtB : N_match_sz ≤ (57 * C_arith + 6200) * 2 ^ (max 1 (Nat.clog 2 (T_in + totPorts))) *
      (max 1 (Nat.clog 2 (T_in + totPorts)) + 1) ^ 2 *
      ((B_v + B_p) + 1 + max 1 (Nat.clog 2 (T_in + totPorts)) + 2))
    (hN : N_sz ≤
      N_match_sz + 3 * ((T_in + totPorts) * (1 + (B_v + B_p) + 1)) +
      (S + totPorts) * (N_le_sz + 6 * B_p + 3) + 7 * S + 17 * totPorts + 8 +
      (S + 3 * totPorts) + (2 + S + 3 * totPorts) +
      (T_in * (1 + (B_v + B_p) + 1) + S * (1 + B_v + B_p))) :
    let k : ℕ := max 1 (Nat.clog 2 (T_in + totPorts))
    N_sz ≤ (116 * C_arith + 12600) * 2 ^ k * (k + 1) ^ 2 * (B_v + B_p + k + 2) := by
  intro k
  let inRecW : ℕ := 1 + (B_v + B_p) + 1
  let seatMetaW : ℕ := 1 + B_v + B_p
  let Btot : ℕ := B_v + B_p + k + 2
  have hTtot_le : T_in + totPorts ≤ 2 ^ k := by
    calc T_in + totPorts ≤ 2 ^ Nat.clog 2 (T_in + totPorts) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hk1 : 1 ≤ k := le_max_left 1 _
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
  have h1_le_k1 : 1 ≤ (k + 1) ^ 2 := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (k + 1) ^ 2 := by ring
  have hBtot_ge : 3 ≤ Btot := by dsimp only [Btot]; omega
  have hMtB2 : N_match_sz ≤ (114 * C_arith + 12400) * 2 ^ k * (k + 1) ^ 2 * Btot := by
    have hB2 : (B_v + B_p) + 1 + k + 2 ≤ 2 * Btot := by dsimp only [Btot]; omega
    calc N_match_sz
        ≤ (57 * C_arith + 6200) * 2 ^ k * (k + 1) ^ 2 * ((B_v + B_p) + 1 + k + 2) := hMtB
      _ ≤ (57 * C_arith + 6200) * 2 ^ k * (k + 1) ^ 2 * (2 * Btot) :=
          Nat.mul_le_mul_left _ hB2
      _ = (114 * C_arith + 12400) * 2 ^ k * (k + 1) ^ 2 * Btot := by ring
  have hLeB2 : (S + totPorts) * (N_le_sz + 6 * B_p + 3) ≤ (2 * C_arith + 12) * 2 ^ k * Btot := by
    have h2 : N_le_sz + 6 * B_p + 3 ≤ (C_arith + 6) * Btot := by
      have : B_p + 1 ≤ Btot := by dsimp only [Btot]; omega
      have hCaB := Nat.mul_le_mul_left C_arith this
      calc N_le_sz + 6 * B_p + 3 ≤ C_arith * (B_p + 1) + 6 * (B_p + 1) := by omega
        _ ≤ C_arith * Btot + 6 * Btot := by omega
        _ = (C_arith + 6) * Btot := by ring
    calc (S + totPorts) * (N_le_sz + 6 * B_p + 3)
        ≤ (2 * 2 ^ k) * ((C_arith + 6) * Btot) := Nat.mul_le_mul (by omega) h2
      _ = (2 * C_arith + 12) * 2 ^ k * Btot := by ring
  have hWireB : 3 * ((T_in + totPorts) * inRecW) ≤ 3 * 2 ^ k * Btot := by
    calc 3 * ((T_in + totPorts) * inRecW) ≤ 3 * (2 ^ k * Btot) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul hTtot_le (by dsimp only [inRecW, Btot]; omega))
      _ = 3 * 2 ^ k * Btot := by ring
  have hTotInB : T_in * inRecW + S * seatMetaW ≤ 2 ^ k * Btot := by
    have h1 : S * seatMetaW ≤ totPorts * inRecW :=
      Nat.mul_le_mul hS_le_tot (by dsimp only [seatMetaW, inRecW]; omega)
    calc T_in * inRecW + S * seatMetaW
        ≤ T_in * inRecW + totPorts * inRecW := Nat.add_le_add_left h1 _
      _ = (T_in + totPorts) * inRecW := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ k * Btot := Nat.mul_le_mul hTtot_le (by dsimp only [inRecW, Btot]; omega)
  have hSmallB : 7 * S + 17 * totPorts + 8 + (S + 3 * totPorts) + (2 + S + 3 * totPorts) ≤
      55 * 2 ^ k * Btot := by
    have h1 : 7 * S + 17 * totPorts + 8 + (S + 3 * totPorts) + (2 + S + 3 * totPorts) ≤
        55 * 2 ^ k := by omega
    calc _ ≤ 55 * 2 ^ k := h1
      _ = 55 * 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 55 * 2 ^ k * Btot := Nat.mul_le_mul_left _ (by omega)
  have hExtra : (2 * C_arith + 12) * 2 ^ k * Btot + 3 * 2 ^ k * Btot + 55 * 2 ^ k * Btot + 2 ^ k * Btot ≤
      (2 * C_arith + 200) * 2 ^ k * (k + 1) ^ 2 * Btot := by
    have h1 : (2 * C_arith + 12) * 2 ^ k * Btot + 3 * 2 ^ k * Btot + 55 * 2 ^ k * Btot + 2 ^ k * Btot ≤
        (2 * C_arith + 200) * 2 ^ k * Btot := by
      have : (2 * C_arith + 200) * 2 ^ k * Btot =
          (2 * C_arith + 12) * 2 ^ k * Btot + 3 * 2 ^ k * Btot + 55 * 2 ^ k * Btot +
          2 ^ k * Btot + 129 * 2 ^ k * Btot := by ring
      omega
    calc _ ≤ (2 * C_arith + 200) * 2 ^ k * Btot := h1
      _ = (2 * C_arith + 200) * 2 ^ k * 1 * Btot := by ring
      _ ≤ (2 * C_arith + 200) * 2 ^ k * (k + 1) ^ 2 * Btot :=
          Nat.mul_le_mul_right Btot (Nat.mul_le_mul_left _ h1_le_k1)
  have hSplit : (116 * C_arith + 12600) * 2 ^ k * (k + 1) ^ 2 * Btot =
      (114 * C_arith + 12400) * 2 ^ k * (k + 1) ^ 2 * Btot +
      (2 * C_arith + 200) * 2 ^ k * (k + 1) ^ 2 * Btot := by ring
  change N_sz ≤ (116 * C_arith + 12600) * 2 ^ k * (k + 1) ^ 2 * Btot
  rw [hSplit]
  dsimp only [inRecW, seatMetaW] at hWireB hTotInB
  omega

private def seatMatchWire {K_seat S T_in B_v B_p totPorts : ℕ}
    (u_seat : Fin K_seat → ℕ) (seatKind : Fin S → Fin K_seat)
    (ePort : (Σ s : Fin S, Fin (u_seat (seatKind s))) ≃ Fin totPorts)
    (p : Fin ((T_in + totPorts) * (1 + (B_v + B_p) + 1))) :
    SeatVar S (Σ s : Fin S, Fin (u_seat (seatKind s))) ⊕
      Fin (T_in * (1 + (B_v + B_p) + 1) + S * (1 + B_v + B_p)) :=
  let inRecW : ℕ := 1 + (B_v + B_p) + 1
  let seatMetaW : ℕ := 1 + B_v + B_p
  let totIn : ℕ := T_in * inRecW + S * seatMetaW
  if hA : p.1 < T_in * inRecW then
    Sum.inr ⟨p.1, by dsimp only [inRecW] at hA; omega⟩
  else
    let off : ℕ := p.1 - T_in * inRecW
    have hoff_lt : off < totPorts * inRecW := by
      have hp : p.1 < T_in * inRecW + totPorts * inRecW :=
        lt_of_lt_of_eq p.2 (Nat.add_mul T_in totPorts inRecW)
      dsimp only [off]; omega
    let jIdx : Fin totPorts := ⟨off / inRecW, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)⟩
    let rIdx : ℕ := off % inRecW
    let qp := ePort.symm jIdx
    if hr0 : rIdx = 0 then Sum.inl (.vPortAct qp)
    else if hr1 : rIdx < 1 + B_v then
      Sum.inr ⟨T_in * inRecW + qp.1.1 * seatMetaW + 1 + (rIdx - 1), by
        have h1 : (qp.1.1 + 1) * seatMetaW ≤ S * seatMetaW :=
          Nat.mul_le_mul_right seatMetaW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW, seatMetaW] at h1 ⊢; omega⟩
    else if hr2 : rIdx < 1 + B_v + B_p then
      if Nat.testBit qp.2.1 (rIdx - (1 + B_v)) then Sum.inl .vTrue else Sum.inl .vFalse
    else Sum.inl (.vPortVal qp)

private lemma seatMatchWire_eval {K_seat S T_in B_v B_p totPorts : ℕ}
    (u_seat : Fin K_seat → ℕ) (seatKind : Fin S → Fin K_seat)
    (hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p)
    (ePort : (Σ s : Fin S, Fin (u_seat (seatKind s))) ≃ Fin totPorts)
    (x : Fin (T_in * (1 + (B_v + B_p) + 1) + S * (1 + B_v + B_p)) → Bool)
    (assign : SeatVar S (Σ s : Fin S, Fin (u_seat (seatKind s))) → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true)
    (hPA : ∀ qp : Σ s : Fin S, Fin (u_seat (seatKind s)),
      assign (.vPortAct qp) =
        (x ⟨T_in * (1 + (B_v + B_p) + 1) + qp.1.1 * (1 + B_v + B_p), by
          have h1 : (qp.1.1 + 1) * (1 + B_v + B_p) ≤ S * (1 + B_v + B_p) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩ &&
        decide (qp.2.1 < bitsToNat fun b : Fin B_p =>
          x ⟨T_in * (1 + (B_v + B_p) + 1) + qp.1.1 * (1 + B_v + B_p) + 1 + B_v + b.1, by
            have h1 : (qp.1.1 + 1) * (1 + B_v + B_p) ≤ S * (1 + B_v + B_p) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega⟩))) :
    let inRecW : ℕ := 1 + (B_v + B_p) + 1
    let seatMetaW : ℕ := 1 + B_v + B_p
    let totIn : ℕ := T_in * inRecW + S * seatMetaW
    (∀ i : Fin T_in, Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨i.1 * inRecW, by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩) =
      x ⟨i.1 * inRecW, by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩) ∧
    (∀ i : Fin T_in, bitsToNat (fun b : Fin (B_v + B_p) =>
        Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨i.1 * inRecW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩)) =
      bitsToNat fun b : Fin (B_v + B_p) => x ⟨i.1 * inRecW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩) ∧
    (∀ (i : Fin T_in) (b : Fin 1),
        Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨i.1 * inRecW + 1 + (B_v + B_p) + b.1, by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩) =
      x ⟨i.1 * inRecW + 1 + (B_v + B_p), by
        have h1 := Nat.mul_le_mul_right inRecW (show i.1 + 1 ≤ T_in by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩) ∧
    (∀ j : Fin totPorts, Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨(T_in + j.1) * inRecW, by
        have h1 := Nat.mul_le_mul_right inRecW (show T_in + j.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩) =
      (x ⟨T_in * inRecW + (ePort.symm j).1.1 * seatMetaW, by
        have h1 := Nat.mul_le_mul_right seatMetaW (show (ePort.symm j).1.1 + 1 ≤ S by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW, seatMetaW] at h1 ⊢; omega⟩ &&
      decide ((ePort.symm j).2.1 < bitsToNat fun b : Fin B_p =>
        x ⟨T_in * inRecW + (ePort.symm j).1.1 * seatMetaW + 1 + B_v + b.1, by
          have h1 := Nat.mul_le_mul_right seatMetaW (show (ePort.symm j).1.1 + 1 ≤ S by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW, seatMetaW] at h1 ⊢; omega⟩))) ∧
    (∀ j : Fin totPorts, bitsToNat (fun b : Fin (B_v + B_p) =>
        Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨(T_in + j.1) * inRecW + 1 + b.1, by
        have h1 := Nat.mul_le_mul_right inRecW (show T_in + j.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩)) =
      (bitsToNat fun b : Fin B_v =>
        x ⟨T_in * inRecW + (ePort.symm j).1.1 * seatMetaW + 1 + b.1, by
          have h1 := Nat.mul_le_mul_right seatMetaW (show (ePort.symm j).1.1 + 1 ≤ S by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW, seatMetaW] at h1 ⊢; omega⟩) +
      2 ^ B_v * (ePort.symm j).2.1) ∧
    (∀ (j : Fin totPorts) (b : Fin 1),
        Sum.elim assign x (seatMatchWire u_seat seatKind ePort ⟨(T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1, by
        have h1 := Nat.mul_le_mul_right inRecW (show T_in + j.1 + 1 ≤ T_in + totPorts by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩) =
      assign (.vPortVal (ePort.symm j))) := by
  intro inRecW seatMetaW totIn
  have hInRecW_pos : 0 < inRecW := by dsimp only [inRecW]; omega
  have hA_lt : ∀ (i : Fin T_in) (r : ℕ), r < inRecW → i.1 * inRecW + r < T_in * inRecW := by
    intro i r hr
    have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW := Nat.mul_le_mul_right inRecW (by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hB_ge : ∀ (j : Fin totPorts) (r : ℕ), ¬ ((T_in + j.1) * inRecW + r < T_in * inRecW) := by
    intro j r; rw [Nat.add_mul]; omega
  have hB_div : ∀ (j : Fin totPorts) (r : ℕ), r < inRecW →
      ((T_in + j.1) * inRecW + r - T_in * inRecW) / inRecW = j.1 := by
    intro j r hr
    have hsub : (T_in + j.1) * inRecW + r - T_in * inRecW = j.1 * inRecW + r := by
      rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm j.1 inRecW, Nat.mul_add_div hInRecW_pos, Nat.div_eq_of_lt hr, add_zero]
  have hB_mod : ∀ (j : Fin totPorts) (r : ℕ), r < inRecW →
      ((T_in + j.1) * inRecW + r - T_in * inRecW) % inRecW = r := by
    intro j r hr
    have hsub : (T_in + j.1) * inRecW + r - T_in * inRecW = j.1 * inRecW + r := by
      rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm j.1 inRecW, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; unfold seatMatchWire
    have hlt := hA_lt i 0 hInRecW_pos; rw [add_zero] at hlt
    dsimp only [inRecW] at hlt ⊢
    simp only [hlt, ↓reduceDIte, Sum.elim_inr]
  · intro i; congr 1; funext b; unfold seatMatchWire
    have hlt : i.1 * inRecW + 1 + b.1 < T_in * inRecW := by
      have := hA_lt i (1 + b.1) (by dsimp only [inRecW]; omega); omega
    dsimp only [inRecW] at hlt ⊢
    simp only [hlt, ↓reduceDIte, Sum.elim_inr]
  · intro i b; have hb0 : b.1 = 0 := by omega
    unfold seatMatchWire
    have hlt : i.1 * inRecW + 1 + (B_v + B_p) + b.1 < T_in * inRecW := by
      have := hA_lt i (1 + (B_v + B_p)) (by dsimp only [inRecW]; omega); omega
    dsimp only [inRecW] at hlt ⊢
    simp only [hlt, ↓reduceDIte, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro j; unfold seatMatchWire
    have hge := hB_ge j 0; rw [add_zero] at hge
    have hd := hB_div j 0 hInRecW_pos; rw [add_zero] at hd
    have hm := hB_mod j 0 hInRecW_pos; rw [add_zero] at hm
    dsimp only [inRecW, seatMetaW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inl]
    have hj : (⟨((T_in + j.1) * (1 + (B_v + B_p) + 1) - T_in * (1 + (B_v + B_p) + 1)) /
        (1 + (B_v + B_p) + 1), by omega⟩ : Fin totPorts) = j := Fin.ext hd
    rw [hj, hPA]
  · intro j
    rw [bitsToNat_concat]
    congr 1
    · congr 1; funext b; unfold seatMatchWire
      have hge : ¬ ((T_in + j.1) * inRecW + 1 + b.1 < T_in * inRecW) := by
        have := hB_ge j (1 + b.1); omega
      have hd : ((T_in + j.1) * inRecW + 1 + b.1 - T_in * inRecW) / inRecW = j.1 := by
        have := hB_div j (1 + b.1) (by dsimp only [inRecW]; omega)
        rwa [← Nat.add_assoc] at this
      have hm : ((T_in + j.1) * inRecW + 1 + b.1 - T_in * inRecW) % inRecW = 1 + b.1 := by
        have := hB_mod j (1 + b.1) (by dsimp only [inRecW]; omega)
        rwa [← Nat.add_assoc] at this
      have hne0 : 1 + b.1 ≠ 0 := by omega
      have hlt1 : 1 + b.1 < 1 + B_v := by omega
      have hsub : 1 + b.1 - 1 = b.1 := by omega
      dsimp only [inRecW, seatMetaW] at hge hd hm ⊢
      have hj : (⟨((T_in + j.1) * (1 + (B_v + B_p) + 1) + 1 + b.1 - T_in * (1 + (B_v + B_p) + 1)) /
          (1 + (B_v + B_p) + 1), by omega⟩ : Fin totPorts) = j := Fin.ext hd
      simp only [hge, ↓reduceDIte, hm, hne0, hlt1, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hj])
    · congr 1
      have hhi : (fun b : Fin B_p => Sum.elim assign x (seatMatchWire u_seat seatKind ePort
          ⟨(T_in + j.1) * inRecW + 1 + (B_v + b.1), by
            have h1 := Nat.mul_le_mul_right inRecW (show T_in + j.1 + 1 ≤ T_in + totPorts by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩)) =
          (fun b : Fin B_p => Nat.testBit (ePort.symm j).2.1 b.1) := by
        funext b; unfold seatMatchWire
        have hge : ¬ ((T_in + j.1) * inRecW + 1 + (B_v + b.1) < T_in * inRecW) := by
          have := hB_ge j (1 + B_v + b.1); omega
        have hd : ((T_in + j.1) * inRecW + 1 + (B_v + b.1) - T_in * inRecW) / inRecW = j.1 := by
          have := hB_div j (1 + B_v + b.1) (by dsimp only [inRecW]; omega)
          have heq : (T_in + j.1) * inRecW + 1 + (B_v + b.1) =
              (T_in + j.1) * inRecW + (1 + B_v + b.1) := by omega
          rw [heq]; exact this
        have hm : ((T_in + j.1) * inRecW + 1 + (B_v + b.1) - T_in * inRecW) % inRecW =
            1 + B_v + b.1 := by
          have := hB_mod j (1 + B_v + b.1) (by dsimp only [inRecW]; omega)
          have heq : (T_in + j.1) * inRecW + 1 + (B_v + b.1) =
              (T_in + j.1) * inRecW + (1 + B_v + b.1) := by omega
          rw [heq]; exact this
        have hne0 : 1 + B_v + b.1 ≠ 0 := by omega
        have hnot1 : ¬ (1 + B_v + b.1 < 1 + B_v) := by omega
        have hlt2 : 1 + B_v + b.1 < 1 + B_v + B_p := by omega
        have hsub : 1 + B_v + b.1 - (1 + B_v) = b.1 := by omega
        dsimp only [inRecW, seatMetaW] at hge hd hm ⊢
        have hj : (⟨((T_in + j.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + b.1) - T_in * (1 + (B_v + B_p) + 1)) /
            (1 + (B_v + B_p) + 1), by omega⟩ : Fin totPorts) = j := Fin.ext hd
        simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hlt2, hsub]
        rw [hj]
        cases Nat.testBit (ePort.symm j).2.1 b.1 <;> simp [hF, hT]
      rw [hhi, bitsToNat_natToBits (lt_trans (ePort.symm j).2.2 (hBp (seatKind (ePort.symm j).1)))]
  · intro j b; have hb0 : b.1 = 0 := by omega
    unfold seatMatchWire
    have hge : ¬ ((T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1 < T_in * inRecW) := by
      have := hB_ge j (1 + B_v + B_p); omega
    have hd : ((T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1 - T_in * inRecW) / inRecW = j.1 := by
      have := hB_div j (1 + B_v + B_p) (by dsimp only [inRecW]; omega)
      have heq : (T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1 =
          (T_in + j.1) * inRecW + (1 + B_v + B_p) := by omega
      rw [heq]; exact this
    have hm : ((T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1 - T_in * inRecW) % inRecW =
        1 + B_v + B_p := by
      have := hB_mod j (1 + B_v + B_p) (by dsimp only [inRecW]; omega)
      have heq : (T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1 =
          (T_in + j.1) * inRecW + (1 + B_v + B_p) := by omega
      rw [heq]; exact this
    have hne0 : 1 + B_v + B_p ≠ 0 := by omega
    have hnot1 : ¬ (1 + B_v + B_p < 1 + B_v) := by omega
    have hnot2 : ¬ (1 + B_v + B_p < 1 + B_v + B_p) := by omega
    dsimp only [inRecW, seatMetaW] at hge hd hm ⊢
    have hj : (⟨((T_in + j.1) * (1 + (B_v + B_p) + 1) + 1 + (B_v + B_p) + b.1 - T_in * (1 + (B_v + B_p) + 1)) /
        (1 + (B_v + B_p) + 1), by omega⟩ : Fin totPorts) = j := Fin.ext hd
    simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hnot2, Sum.elim_inl]
    rw [hj]

/-- Part 3: Single-slot universal seat-pool compiler via `AbstractSeatModNet` + Part 2. -/
private lemma seatPoolNet_exists {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (K_seat : ℕ)
    (u_seat : Fin K_seat → ℕ)
    (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
    (hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
    (S : ℕ) (seatKind : Fin S → Fin K_seat)
    (T_in B_v B_p : ℕ)
    (hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p) :
    let totPorts : ℕ := ∑ s : Fin S, u_seat (seatKind s)
    let k : ℕ := max 1 (Nat.clog 2 (T_in + totPorts))
    let inRecW : ℕ := 1 + (B_v + B_p) + 1
    let seatMetaW : ℕ := 1 + B_v + B_p
    let totIn : ℕ := T_in * inRecW + S * seatMetaW
    ∃ N : TensorNet K totIn,
      (∀ v : Fin N.numVerts,
        N.deg v ≤ 3 ∨
        ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
          ∀ y : Fin (N.deg v) → Bool,
            N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
      (∀ x : Fin totIn → Bool,
        let actIn (i : Fin T_in) : Bool :=
          x ⟨i.1 * inRecW, by
            have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
              Nat.mul_le_mul_right inRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
        let keyIn (i : Fin T_in) : ℕ :=
          bitsToNat fun b : Fin (B_v + B_p) =>
            x ⟨i.1 * inRecW + 1 + b.1, by
              have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
        let bitIn (i : Fin T_in) : Bool :=
          x ⟨i.1 * inRecW + 1 + (B_v + B_p), by
            have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
              Nat.mul_le_mul_right inRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
        let actSeat (s : Fin S) : Bool :=
          x ⟨T_in * inRecW + s.1 * seatMetaW, by
            have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
              Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        let vIdSeat (s : Fin S) : ℕ :=
          bitsToNat fun b : Fin B_v =>
            x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + b.1, by
              have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                Nat.mul_le_mul_right seatMetaW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        let degSeat (s : Fin S) : ℕ :=
          bitsToNat fun b : Fin B_p =>
            x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
              have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                Nat.mul_le_mul_right seatMetaW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        let portAct (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
          actSeat s && decide (p.1 < degSeat s)
        let portKey (s : Fin S) (p : Fin (u_seat (seatKind s))) : ℕ :=
          vIdSeat s + 2 ^ B_v * p.1
        let validMatch : Prop :=
          (∀ s : Fin S, actSeat s = true → degSeat s ≤ u_seat (seatKind s)) ∧
          (∀ i₁ i₂ : Fin T_in, actIn i₁ = true → actIn i₂ = true → keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
          (∀ s₁ s₂ : Fin S, ∀ (p₁ : Fin (u_seat (seatKind s₁))) (p₂ : Fin (u_seat (seatKind s₂))),
            portAct s₁ p₁ = true → portAct s₂ p₂ = true →
            portKey s₁ p₁ = portKey s₂ p₂ → (⟨s₁, p₁⟩ : Σ s, Fin (u_seat (seatKind s))) = ⟨s₂, p₂⟩) ∧
          (∀ i : Fin T_in, actIn i = true →
            ∃ (s : Fin S) (p : Fin (u_seat (seatKind s))),
              portAct s p = true ∧ portKey s p = keyIn i) ∧
          (∀ (s : Fin S) (p : Fin (u_seat (seatKind s))), portAct s p = true →
            ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p)
        let seatBits (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
          if h : portAct s p = true ∧ ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p then
            bitIn (Classical.choose h.2)
          else false
        N.eval x =
          if validMatch then
            ∏ s : Fin S, W_seat (seatKind s) (seatBits s)
          else 0) ∧
      N.size ≤ (116 * C_arith + 12600) * 2 ^ k * (k + 1) ^ 2 * (B_v + B_p + k + 2) := by
  intro totPorts k inRecW seatMetaW totIn
  let PortIdx : Type := Σ s : Fin S, Fin (u_seat (seatKind s))
  have hCardPort : Fintype.card PortIdx = totPorts := by
    simp [PortIdx, totPorts]
  let ePort : PortIdx ≃ Fin totPorts := Fintype.equivFinOfCardEq hCardPort
  have hS_le_tot : S ≤ totPorts := by
    calc S = ∑ _s : Fin S, 1 := by simp
      _ ≤ ∑ s : Fin S, u_seat (seatKind s) := Finset.sum_le_sum fun s _ => hPos (seatKind s)
  have hInRecW_pos : 0 < inRecW := by dsimp only [inRecW]; omega
  -- Optimal trivalent gadgets for `leFun B_p` and `matchPairsFun T_in totPorts (B_v + B_p) 1`
  let leFunBp : (Fin (2 * B_p + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_p, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_p => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_p => y ⟨B_p + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunBp
  let matchFun : (Fin ((T_in + totPorts) * inRecW) → Bool) → K := fun input =>
    let actA (i : Fin T_in) : Bool :=
      input ⟨i.1 * inRecW, by
        have h1 : (i.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
          Nat.mul_le_mul_right inRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    let keyA (i : Fin T_in) : ℕ :=
      bitsToNat fun b : Fin (B_v + B_p) =>
        input ⟨i.1 * inRecW + 1 + b.1, by
          have h1 : (i.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
            Nat.mul_le_mul_right inRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    let valA (i : Fin T_in) (b : Fin 1) : Bool :=
      input ⟨i.1 * inRecW + 1 + (B_v + B_p) + b.1, by
        have h1 : (i.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
          Nat.mul_le_mul_right inRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    let actB (j : Fin totPorts) : Bool :=
      input ⟨(T_in + j.1) * inRecW, by
        have h1 : (T_in + j.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
          Nat.mul_le_mul_right inRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    let keyB (j : Fin totPorts) : ℕ :=
      bitsToNat fun b : Fin (B_v + B_p) =>
        input ⟨(T_in + j.1) * inRecW + 1 + b.1, by
          have h1 : (T_in + j.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
            Nat.mul_le_mul_right inRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    let valB (j : Fin totPorts) (b : Fin 1) : Bool :=
      input ⟨(T_in + j.1) * inRecW + 1 + (B_v + B_p) + b.1, by
        have h1 : (T_in + j.1 + 1) * inRecW ≤ (T_in + totPorts) * inRecW :=
          Nat.mul_le_mul_right inRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [inRecW] at h1 ⊢; omega⟩
    if (∀ i₁ i₂ : Fin T_in, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
       (∀ j₁ j₂ : Fin totPorts, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
       (∀ i : Fin T_in, actA i = true →
         ∃ j : Fin totPorts, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
       (∀ j : Fin totPorts, actB j = true →
         ∃ i : Fin T_in, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
    then 1 else 0
  obtain ⟨N_match, hMtT, hMtE, hMtSz⟩ := netVol_exists_optimal matchFun
  have hMtVol : netVol K matchFun ≤
      (57 * C_arith + 6200) * 2 ^ k * (k + 1) ^ 2 * ((B_v + B_p) + 1 + k + 2) :=
    batcher_matchPairsFun_bound C_arith hCa hLe T_in totPorts (B_v + B_p) 1
  -- Construct `AbstractSeatModNet` over `Mod := SeatTrivMod S PortIdx ⊕ Fin S`
  let IntVar := SeatVar S PortIdx
  let Mod := SeatTrivMod S PortIdx ⊕ Fin S
  let modKind : Mod → Option (Fin K_seat)
    | Sum.inl _ => none
    | Sum.inr s => some (seatKind s)
  let trivArity : Mod → ℕ
    | Sum.inl .mFalse => 1
    | Sum.inl .mTrue => 1
    | Sum.inl (.mDegLe _) => 2 * B_p + 1
    | Sum.inl (.mDegChk _) => 2
    | Sum.inl (.mPortLe _) => 2 * B_p + 1
    | Sum.inl (.mPortAct _) => 3
    | Sum.inl (.mPortZero _) => 2
    | Sum.inl .mMatch => (T_in + totPorts) * inRecW
    | Sum.inr _ => 0
  let trivNet : ∀ m : Mod, TensorNet K (trivArity m)
    | Sum.inl .mFalse => singleVertNet 1 (fun y => if y 0 = false then 1 else 0)
    | Sum.inl .mTrue => singleVertNet 1 (fun y => if y 0 = true then 1 else 0)
    | Sum.inl (.mDegLe _) => N_le
    | Sum.inl (.mDegChk _) => singleVertNet 2 (fun y => if y 0 = true → y 1 = true then 1 else 0)
    | Sum.inl (.mPortLe _) => N_le
    | Sum.inl (.mPortAct _) => singleVertNet 3 (fun y => if y 2 = (y 0 && !y 1) then 1 else 0)
    | Sum.inl (.mPortZero _) => singleVertNet 2 (fun y => if y 0 = false → y 1 = false then 1 else 0)
    | Sum.inl .mMatch => N_match
    | Sum.inr _ => singleVertNet 0 (fun _ => 1)
  have hTriv : ∀ m : Mod, (trivNet m).isTrivalent := fun m => by
    rcases m with tm | s
    · cases tm <;> dsimp only [trivArity, trivNet] <;>
        first | exact singleVertNet_triv (by omega) _ | exact hLeT | exact hMtT
    · dsimp only [trivArity, trivNet]; exact singleVertNet_triv (by omega) _
  let arity (m : Mod) : ℕ :=
    match modKind m with
    | none => trivArity m
    | some r => u_seat r
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin totIn
    | Sum.inl .mFalse => fun _ => Sum.inl .vFalse
    | Sum.inl .mTrue => fun _ => Sum.inl .vTrue
    | Sum.inl (.mDegLe s) => fun q =>
        if hq1 : q.1 < B_p then
          Sum.inr ⟨T_in * inRecW + s.1 * seatMetaW + 1 + B_v + q.1, by
            have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
              Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        else if hq2 : q.1 < 2 * B_p then
          if Nat.testBit (u_seat (seatKind s)) (q.1 - B_p) then Sum.inl .vTrue else Sum.inl .vFalse
        else Sum.inl (.vDegOk s)
    | Sum.inl (.mDegChk s) => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨T_in * inRecW + s.1 * seatMetaW, by
            have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
              Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        else Sum.inl (.vDegOk s)
    | Sum.inl (.mPortLe qp) => fun q =>
        if hq1 : q.1 < B_p then
          Sum.inr ⟨T_in * inRecW + qp.1.1 * seatMetaW + 1 + B_v + q.1, by
            have h1 : (qp.1.1 + 1) * seatMetaW ≤ S * seatMetaW :=
              Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        else if hq2 : q.1 < 2 * B_p then
          if Nat.testBit qp.2.1 (q.1 - B_p) then Sum.inl .vTrue else Sum.inl .vFalse
        else Sum.inl (.vPortLe qp)
    | Sum.inl (.mPortAct qp) => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨T_in * inRecW + qp.1.1 * seatMetaW, by
            have h1 : (qp.1.1 + 1) * seatMetaW ≤ S * seatMetaW :=
              Nat.mul_le_mul_right seatMetaW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
        else if q.1 = 1 then Sum.inl (.vPortLe qp)
        else Sum.inl (.vPortAct qp)
    | Sum.inl (.mPortZero qp) => fun q =>
        if q.1 = 0 then Sum.inl (.vPortAct qp) else Sum.inl (.vPortVal qp)
    | Sum.inl .mMatch => seatMatchWire u_seat seatKind ePort
    | Sum.inr s => fun p => Sum.inl (.vPortVal ⟨s, p⟩)
  have hPrep3 := (SimpleOmega94.compression_prep).2.2.1
  obtain ⟨N, hNDeg, hNEval, hNSize⟩ :=
    hPrep3 K totIn K_seat u_seat W_seat IntVar Mod modKind trivArity trivNet hTriv wire
  refine ⟨N, hNDeg, ?_, ?_⟩
  · intro x actIn keyIn bitIn actSeat vIdSeat degSeat portAct portKey validMatch seatBits
    rw [hNEval x]
    let good : IntVar → Bool
      | .vFalse => false
      | .vTrue => true
      | .vDegOk s => decide (degSeat s ≤ u_seat (seatKind s))
      | .vPortLe qp => decide (degSeat qp.1 ≤ qp.2.1)
      | .vPortAct qp => portAct qp.1 qp.2
      | .vPortVal qp => seatBits qp.1 qp.2
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    -- Helper: evaluating `wire (Sum.inl .mMatch)` on side A and side B slots
    have hMatchWire := fun assign hF hT hPA =>
      seatMatchWire_eval u_seat seatKind hBp ePort x assign hF hT hPA
    -- Evaluate the product over `Mod = SeatTrivMod S PortIdx ⊕ Fin S`
    let modEval (m : Mod) : (Fin (arity m) → Bool) → K :=
      match h : modKind m with
      | none => fun y => (trivNet m).eval (fun p => y (Fin.cast (by simp [arity, h]) p))
      | some r => fun y => W_seat r (fun p => y (Fin.cast (by simp [arity, h]) p))
    have hprod_eval : ∀ assign : IntVar → Bool,
        (∏ m : Mod, modEval m (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          if validMatch then ∏ s : Fin S, W_seat (seatKind s) (seatBits s) else 0
        else 0 := by
      intro assign
      rw [Fintype.prod_sum_type]
      have hLeftEq : ∀ tm : SeatTrivMod S PortIdx,
          modEval (Sum.inl tm) (fun p => Sum.elim assign x (wire (Sum.inl tm) p)) =
          (trivNet (Sum.inl tm)).eval (fun p => Sum.elim assign x (wire (Sum.inl tm) p)) := fun _ => rfl
      have hRightEq : ∀ s : Fin S,
          modEval (Sum.inr s) (fun p => Sum.elim assign x (wire (Sum.inr s) p)) =
          W_seat (seatKind s) (fun p => assign (.vPortVal ⟨s, p⟩)) := fun _ => rfl
      simp_rw [hLeftEq, hRightEq]
      have h01 : ∀ tm : SeatTrivMod S PortIdx,
          (trivNet (Sum.inl tm)).eval (fun p => Sum.elim assign x (wire (Sum.inl tm) p)) = 0 ∨
          (trivNet (Sum.inl tm)).eval (fun p => Sum.elim assign x (wire (Sum.inl tm) p)) = 1 := fun tm => by
        cases tm
        · dsimp only [trivNet]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [trivNet]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunBp]; split_ifs <;> simp
        · dsimp only [trivNet]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunBp]; split_ifs <;> simp
        · dsimp only [trivNet]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [trivNet]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_match.eval _ = 0 ∨ _; rw [hMtE]; dsimp only [matchFun]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hTrivIff : (∀ tm : SeatTrivMod S PortIdx,
          (trivNet (Sum.inl tm)).eval (fun p => Sum.elim assign x (wire (Sum.inl tm) p)) = 1) ↔
          (assign = good ∧ validMatch) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [trivNet, wire] at h1
            rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [trivNet, wire] at h1
            rw [singleVertNet_eval, hite1] at h1; exact h1
          have hDegOk : ∀ s : Fin S, assign (.vDegOk s) = decide (degSeat s ≤ u_seat (seatKind s)) := by
            intro s; have h1 := hall (.mDegLe s); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunBp] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun i : Fin B_p =>
                Sum.elim assign x (wire (Sum.inl (.mDegLe s)) ⟨i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                degSeat s := by
              dsimp only [degSeat]; congr 1; funext i; dsimp only [wire]; simp [i.2]
            have hb : bitsToNat (fun i : Fin B_p =>
                Sum.elim assign x (wire (Sum.inl (.mDegLe s)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                u_seat (seatKind s) := by
              have hvec : (fun i : Fin B_p => Sum.elim assign x
                  (wire (Sum.inl (.mDegLe s)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                  (fun i : Fin B_p => Nat.testBit (u_seat (seatKind s)) i.1) := by
                funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit (u_seat (seatKind s)) i.1 <;> simp [hF, hT]
              rw [hvec, bitsToNat_natToBits (hBp (seatKind s))]
            have hc : Sum.elim assign x (wire (Sum.inl (.mDegLe s)) ⟨2 * B_p, by dsimp only [arity, modKind, trivArity]; omega⟩) =
                assign (.vDegOk s) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_p < B_p) := by omega
              have h2' : ¬ (2 * B_p < 2 * B_p) := by omega
              simp [h1', h2']
            rw [ha, hb, hc] at h1; exact h1
          have hDegValid : ∀ s : Fin S, actSeat s = true → degSeat s ≤ u_seat (seatKind s) := by
            intro s hact; have h1 := hall (.mDegChk s); dsimp only [trivNet, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one, Nat.one_ne_zero, Sum.elim_inl] at h1
            have hd := h1 hact; rw [hDegOk s, decide_eq_true_eq] at hd; exact hd
          have hPortLe : ∀ qp : PortIdx, assign (.vPortLe qp) = decide (degSeat qp.1 ≤ qp.2.1) := by
            intro qp; have h1 := hall (.mPortLe qp); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunBp] at h1; rw [hite1] at h1
            have ha : bitsToNat (fun i : Fin B_p =>
                Sum.elim assign x (wire (Sum.inl (.mPortLe qp)) ⟨i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                degSeat qp.1 := by
              dsimp only [degSeat]; congr 1; funext i; dsimp only [wire]; simp [i.2]
            have hb : bitsToNat (fun i : Fin B_p =>
                Sum.elim assign x (wire (Sum.inl (.mPortLe qp)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                qp.2.1 := by
              have hvec : (fun i : Fin B_p => Sum.elim assign x
                  (wire (Sum.inl (.mPortLe qp)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                  (fun i : Fin B_p => Nat.testBit qp.2.1 i.1) := by
                funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit qp.2.1 i.1 <;> simp [hF, hT]
              rw [hvec, bitsToNat_natToBits (lt_trans qp.2.2 (hBp (seatKind qp.1)))]
            have hc : Sum.elim assign x (wire (Sum.inl (.mPortLe qp)) ⟨2 * B_p, by dsimp only [arity, modKind, trivArity]; omega⟩) =
                assign (.vPortLe qp) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_p < B_p) := by omega
              have h2' : ¬ (2 * B_p < 2 * B_p) := by omega
              simp [h1', h2']
            rw [ha, hb, hc] at h1; exact h1
          have hPortAct : ∀ qp : PortIdx, assign (.vPortAct qp) = portAct qp.1 qp.2 := by
            intro qp; have h1 := hall (.mPortAct qp); dsimp only [trivNet, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl, hPortLe qp] at h1
            rw [h1]; dsimp only [portAct, actSeat]; congr 1
            rw [Bool.eq_iff_iff]; simp
          have hPortZero : ∀ qp : PortIdx, portAct qp.1 qp.2 = false → assign (.vPortVal qp) = false := by
            intro qp hpa; have h1 := hall (.mPortZero qp); dsimp only [trivNet, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Sum.elim_inl, hPortAct qp] at h1
            exact h1 hpa
          -- Extract matching clauses from `.mMatch`
          obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ := hMatchWire assign hF hT hPortAct
          have hMt := hall .mMatch
          change N_match.eval (fun p => Sum.elim assign x (seatMatchWire u_seat seatKind ePort p)) = 1 at hMt
          rw [hMtE] at hMt; dsimp only [matchFun, inRecW, seatMetaW] at hMt; rw [hite1] at hMt
          obtain ⟨hInjA_raw, hInjB_raw, hAB_raw, hBA_raw⟩ := hMt
          have hInjA : ∀ i₁ i₂ : Fin T_in, actIn i₁ = true → actIn i₂ = true → keyIn i₁ = keyIn i₂ → i₁ = i₂ := by
            intro i₁ i₂ h1 h2 hk
            exact hInjA_raw i₁ i₂ (by rw [hA_act i₁]; exact h1) (by rw [hA_act i₂]; exact h2)
              (by rw [hA_key i₁, hA_key i₂]; exact hk)
          have hpaEq : ∀ a b : PortIdx, a = b → portAct a.1 a.2 = portAct b.1 b.2 :=
            fun _ _ h => by subst h; rfl
          have hpkEq : ∀ a b : PortIdx, a = b → portKey a.1 a.2 = portKey b.1 b.2 :=
            fun _ _ h => by subst h; rfl
          have hInjB : ∀ s₁ s₂ : Fin S, ∀ (p₁ : Fin (u_seat (seatKind s₁))) (p₂ : Fin (u_seat (seatKind s₂))),
              portAct s₁ p₁ = true → portAct s₂ p₂ = true →
              portKey s₁ p₁ = portKey s₂ p₂ → (⟨s₁, p₁⟩ : PortIdx) = ⟨s₂, p₂⟩ := by
            intro s₁ s₂ p₁ p₂ h1 h2 hk
            let j₁ := ePort ⟨s₁, p₁⟩; let j₂ := ePort ⟨s₂, p₂⟩
            have hj1 : ePort.symm j₁ = ⟨s₁, p₁⟩ := ePort.symm_apply_apply _
            have hj2 : ePort.symm j₂ = ⟨s₂, p₂⟩ := ePort.symm_apply_apply _
            have hjeq := hInjB_raw j₁ j₂
              (by rw [hB_act j₁]; change portAct _ _ = true; rw [hpaEq _ _ hj1]; exact h1)
              (by rw [hB_act j₂]; change portAct _ _ = true; rw [hpaEq _ _ hj2]; exact h2)
              (by rw [hB_key j₁, hB_key j₂]; change portKey _ _ = portKey _ _;
                  rw [hpkEq _ _ hj1, hpkEq _ _ hj2]; exact hk)
            exact ePort.injective hjeq
          have hAB : ∀ i : Fin T_in, actIn i = true →
              ∃ (s : Fin S) (p : Fin (u_seat (seatKind s))),
                portAct s p = true ∧ portKey s p = keyIn i := by
            intro i hi
            obtain ⟨j, hbj, hkj, _⟩ := hAB_raw i (by rw [hA_act i]; exact hi)
            rw [hB_act j] at hbj; rw [hB_key j, hA_key i] at hkj
            exact ⟨(ePort.symm j).1, (ePort.symm j).2, hbj, hkj⟩
          have hBA : ∀ (s : Fin S) (p : Fin (u_seat (seatKind s))), portAct s p = true →
              ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p ∧
                assign (.vPortVal ⟨s, p⟩) = bitIn i := by
            intro s p hsp
            let j := ePort ⟨s, p⟩
            have hj : ePort.symm j = ⟨s, p⟩ := ePort.symm_apply_apply _
            obtain ⟨i, hai, hki, hvi⟩ := hBA_raw j
              (by rw [hB_act j]; change portAct _ _ = true; rw [hpaEq _ _ hj]; exact hsp)
            rw [hA_act i] at hai; rw [hA_key i, hB_key j] at hki
            change keyIn i = portKey (ePort.symm j).1 (ePort.symm j).2 at hki
            rw [hpkEq _ _ hj] at hki
            have hv0 := congrFun hvi ⟨0, by omega⟩
            rw [hA_val i ⟨0, by omega⟩, hB_val j ⟨0, by omega⟩, hj] at hv0
            exact ⟨i, hai, hki, hv0.symm⟩
          have hPortVal : ∀ qp : PortIdx, assign (.vPortVal qp) = seatBits qp.1 qp.2 := by
            intro qp; dsimp only [seatBits]
            by_cases hpa : portAct qp.1 qp.2 = true
            · obtain ⟨i, hai, hki, hvi⟩ := hBA qp.1 qp.2 hpa
              have hex : portAct qp.1 qp.2 = true ∧ ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey qp.1 qp.2 :=
                ⟨hpa, i, hai, hki⟩
              rw [dif_pos hex]
              have hch := Classical.choose_spec hex.2
              have hieq : i = Classical.choose hex.2 := hInjA i _ hai hch.1 (hki.trans hch.2.symm)
              rw [hvi, hieq]
            · have hpaf : portAct qp.1 qp.2 = false := Bool.eq_false_iff.mpr hpa
              rw [dif_neg (fun h => hpa h.1)]
              exact hPortZero qp hpaf
          have hAss : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vDegOk s => exact hDegOk s
            | vPortLe qp => exact hPortLe qp
            | vPortAct qp => exact hPortAct qp
            | vPortVal qp => exact hPortVal qp
          refine ⟨hAss, hDegValid, hInjA, hInjB, hAB, fun s p hsp => ?_⟩
          obtain ⟨i, hai, hki, _⟩ := hBA s p hsp
          exact ⟨i, hai, hki⟩
        · rintro ⟨rfl, hDegValid, hInjA, hInjB, hAB, hBA⟩ tm
          cases tm with
          | mFalse => dsimp only [trivNet, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mTrue => dsimp only [trivNet, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mDegLe s =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunBp]; rw [hite1]
            have ha : bitsToNat (fun i : Fin B_p =>
                Sum.elim good x (wire (Sum.inl (.mDegLe s)) ⟨i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                degSeat s := by
              dsimp only [degSeat]; congr 1; funext i; dsimp only [wire]; simp [i.2]
            have hb : bitsToNat (fun i : Fin B_p =>
                Sum.elim good x (wire (Sum.inl (.mDegLe s)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                u_seat (seatKind s) := by
              have hvec : (fun i : Fin B_p => Sum.elim good x
                  (wire (Sum.inl (.mDegLe s)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                  (fun i : Fin B_p => Nat.testBit (u_seat (seatKind s)) i.1) := by
                funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit (u_seat (seatKind s)) i.1 <;> simp [good]
              rw [hvec, bitsToNat_natToBits (hBp (seatKind s))]
            have hc : Sum.elim good x (wire (Sum.inl (.mDegLe s)) ⟨2 * B_p, by dsimp only [arity, modKind, trivArity]; omega⟩) =
                good (.vDegOk s) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_p < B_p) := by omega
              have h2' : ¬ (2 * B_p < 2 * B_p) := by omega
              simp [h1', h2']
            rw [ha, hb, hc]
          | mDegChk s =>
            dsimp only [trivNet, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one, Nat.one_ne_zero, Sum.elim_inl, good]
            intro hact; exact decide_eq_true (hDegValid s hact)
          | mPortLe qp =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunBp]; rw [hite1]
            have ha : bitsToNat (fun i : Fin B_p =>
                Sum.elim good x (wire (Sum.inl (.mPortLe qp)) ⟨i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                degSeat qp.1 := by
              dsimp only [degSeat]; congr 1; funext i; dsimp only [wire]; simp [i.2]
            have hb : bitsToNat (fun i : Fin B_p =>
                Sum.elim good x (wire (Sum.inl (.mPortLe qp)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                qp.2.1 := by
              have hvec : (fun i : Fin B_p => Sum.elim good x
                  (wire (Sum.inl (.mPortLe qp)) ⟨B_p + i.1, by dsimp only [arity, modKind, trivArity]; omega⟩)) =
                  (fun i : Fin B_p => Nat.testBit qp.2.1 i.1) := by
                funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [h1', h2', ↓reduceDIte, Nat.add_sub_cancel_left]
                cases Nat.testBit qp.2.1 i.1 <;> simp [good]
              rw [hvec, bitsToNat_natToBits (lt_trans qp.2.2 (hBp (seatKind qp.1)))]
            have hc : Sum.elim good x (wire (Sum.inl (.mPortLe qp)) ⟨2 * B_p, by dsimp only [arity, modKind, trivArity]; omega⟩) =
                good (.vPortLe qp) := by
              dsimp only [wire]
              have h1' : ¬ (2 * B_p < B_p) := by omega
              have h2' : ¬ (2 * B_p < 2 * B_p) := by omega
              simp [h1', h2']
            rw [ha, hb, hc]
          | mPortAct qp =>
            dsimp only [trivNet, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl, good]
            dsimp only [portAct, actSeat]; congr 1; rw [Bool.eq_iff_iff]; simp
          | mPortZero qp =>
            dsimp only [trivNet, wire]; rw [singleVertNet_eval, hite1]
            simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Sum.elim_inl, good]
            intro hpa; dsimp only [seatBits]; rw [dif_neg (by simp [hpa])]
          | mMatch =>
            obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ :=
              hMatchWire good rfl rfl (fun _ => rfl)
            change N_match.eval (fun p => Sum.elim good x (seatMatchWire u_seat seatKind ePort p)) = 1
            rw [hMtE]; dsimp only [matchFun, inRecW, seatMetaW]; rw [hite1]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i₁ i₂ h1 h2 hk
              rw [hA_act i₁] at h1; rw [hA_act i₂] at h2; rw [hA_key i₁, hA_key i₂] at hk
              exact hInjA i₁ i₂ h1 h2 hk
            · intro j₁ j₂ h1 h2 hk
              rw [hB_act j₁] at h1; rw [hB_act j₂] at h2; rw [hB_key j₁, hB_key j₂] at hk
              have hqp := hInjB (ePort.symm j₁).1 (ePort.symm j₂).1 (ePort.symm j₁).2 (ePort.symm j₂).2 h1 h2 hk
              exact ePort.symm.injective hqp
            · intro i hi
              rw [hA_act i] at hi
              obtain ⟨s, p, hsp, hks⟩ := hAB i hi
              let j := ePort ⟨s, p⟩
              have hj : ePort.symm j = ⟨s, p⟩ := ePort.symm_apply_apply _
              have hpaEq : ∀ a b : PortIdx, a = b → portAct a.1 a.2 = portAct b.1 b.2 :=
                fun _ _ h => by subst h; rfl
              have hpkEq : ∀ a b : PortIdx, a = b → portKey a.1 a.2 = portKey b.1 b.2 :=
                fun _ _ h => by subst h; rfl
              refine ⟨j,
                by rw [hB_act j]; change portAct _ _ = true; rw [hpaEq _ _ hj]; exact hsp,
                by rw [hB_key j, hA_key i]; change portKey _ _ = keyIn i; rw [hpkEq _ _ hj]; exact hks, ?_⟩
              funext b
              rw [hB_val j b, hA_val i b, hj]; dsimp only [good, seatBits]
              have hex : portAct s p = true ∧ ∃ i' : Fin T_in, actIn i' = true ∧ keyIn i' = portKey s p :=
                ⟨hsp, i, hi, hks.symm⟩
              rw [dif_pos hex]
              have hch := Classical.choose_spec hex.2
              have hieq : Classical.choose hex.2 = i := hInjA _ i hch.1 hi (hch.2.trans hks)
              rw [hieq]
            · intro j hj
              rw [hB_act j] at hj
              obtain ⟨i, hi, hki⟩ := hBA (ePort.symm j).1 (ePort.symm j).2 hj
              refine ⟨i, by rw [hA_act i]; exact hi, by rw [hA_key i, hB_key j]; exact hki, ?_⟩
              funext b
              rw [hA_val i b, hB_val j b]; dsimp only [good, seatBits]
              have hex : portAct (ePort.symm j).1 (ePort.symm j).2 = true ∧
                  ∃ i' : Fin T_in, actIn i' = true ∧ keyIn i' = portKey (ePort.symm j).1 (ePort.symm j).2 :=
                ⟨hj, i, hi, hki⟩
              rw [dif_pos hex]
              have hch := Classical.choose_spec hex.2
              have hieq : Classical.choose hex.2 = i := hInjA _ i hch.1 hi (hch.2.trans hki.symm)
              rw [hieq]
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hv : validMatch
        · rw [if_pos (hTrivIff.mpr ⟨hg, hv⟩), if_pos hv, one_mul]
          subst hg; rfl
        · rw [if_neg (fun h => hv (hTrivIff.mp h).2), if_neg hv, zero_mul]
      · rw [if_neg hg, if_neg (fun h => hg (hTrivIff.mp h).1), zero_mul]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod_eval assign) (sum_ite_eq_val good _)
  -- Size bound
  · let modBaseSize (m : Mod) : ℕ :=
      match modKind m with
      | none => (trivNet m).numVerts + (trivNet m).numIntEdges
      | some _ => 1
    have hModSum : (∑ m : Mod, (modBaseSize m + 3 * arity m)) ≤
        N_match.size + 3 * ((T_in + totPorts) * inRecW) +
        (S + totPorts) * (N_le.size + 6 * B_p + 3) + 7 * S + 17 * totPorts + 8 +
        (S + 3 * totPorts) := by
      rw [Fintype.sum_sum_type]
      have hSeatSum : (∑ s : Fin S, (modBaseSize (Sum.inr s) + 3 * arity (Sum.inr s))) =
          S + 3 * totPorts := by
        have hterm : ∀ s : Fin S, modBaseSize (Sum.inr s) + 3 * arity (Sum.inr s) =
            1 + 3 * u_seat (seatKind s) := fun _ => rfl
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ← Finset.mul_sum]; rfl
      rw [hSeatSum, sum_seatTrivMod (fun tm => modBaseSize (Sum.inl tm) + 3 * arity (Sum.inl tm))]
      have sF : modBaseSize (Sum.inl .mFalse) + 3 * arity (Sum.inl .mFalse) = 4 := rfl
      have sT : modBaseSize (Sum.inl .mTrue) + 3 * arity (Sum.inl .mTrue) = 4 := rfl
      have sM : modBaseSize (Sum.inl .mMatch) + 3 * arity (Sum.inl .mMatch) ≤
          N_match.size + 3 * ((T_in + totPorts) * inRecW) := by
        change N_match.numVerts + N_match.numIntEdges + 3 * ((T_in + totPorts) * inRecW) ≤ _
        unfold TensorNet.size; omega
      have sDL : (∑ s : Fin S, (modBaseSize (Sum.inl (.mDegLe s)) + 3 * arity (Sum.inl (.mDegLe s)))) ≤
          S * (N_le.size + 6 * B_p + 3) := by
        calc (∑ _s : Fin S, (N_le.numVerts + N_le.numIntEdges + 3 * (2 * B_p + 1)))
            ≤ ∑ _s : Fin S, (N_le.size + 6 * B_p + 3) :=
              Finset.sum_le_sum fun _ _ => by unfold TensorNet.size; omega
          _ = S * (N_le.size + 6 * B_p + 3) := by simp
      have sDC : (∑ s : Fin S, (modBaseSize (Sum.inl (.mDegChk s)) + 3 * arity (Sum.inl (.mDegChk s)))) =
          7 * S := by
        have : ∀ s : Fin S, modBaseSize (Sum.inl (.mDegChk s)) + 3 * arity (Sum.inl (.mDegChk s)) = 7 :=
          fun _ => rfl
        simp_rw [this]; simp [Nat.mul_comm]
      have sPL : (∑ qp : PortIdx, (modBaseSize (Sum.inl (.mPortLe qp)) + 3 * arity (Sum.inl (.mPortLe qp)))) ≤
          totPorts * (N_le.size + 6 * B_p + 3) := by
        calc (∑ _qp : PortIdx, (N_le.numVerts + N_le.numIntEdges + 3 * (2 * B_p + 1)))
            ≤ ∑ _qp : PortIdx, (N_le.size + 6 * B_p + 3) :=
              Finset.sum_le_sum fun _ _ => by unfold TensorNet.size; omega
          _ = totPorts * (N_le.size + 6 * B_p + 3) := by simp [hCardPort]
      have sPA : (∑ qp : PortIdx, (modBaseSize (Sum.inl (.mPortAct qp)) + 3 * arity (Sum.inl (.mPortAct qp)))) =
          10 * totPorts := by
        have : ∀ qp : PortIdx, modBaseSize (Sum.inl (.mPortAct qp)) + 3 * arity (Sum.inl (.mPortAct qp)) = 10 :=
          fun _ => rfl
        simp_rw [this]; simp [hCardPort, Nat.mul_comm]
      have sPZ : (∑ qp : PortIdx, (modBaseSize (Sum.inl (.mPortZero qp)) + 3 * arity (Sum.inl (.mPortZero qp)))) =
          7 * totPorts := by
        have : ∀ qp : PortIdx, modBaseSize (Sum.inl (.mPortZero qp)) + 3 * arity (Sum.inl (.mPortZero qp)) = 7 :=
          fun _ => rfl
        simp_rw [this]; simp [hCardPort, Nat.mul_comm]
      rw [sF, sT, sDC, sPA, sPZ]
      have hDist : (S + totPorts) * (N_le.size + 6 * B_p + 3) =
          S * (N_le.size + 6 * B_p + 3) + totPorts * (N_le.size + 6 * B_p + 3) := Nat.add_mul _ _ _
      omega
    have hCardInt : Fintype.card IntVar = 2 + S + 3 * totPorts := by
      dsimp only [IntVar]
      rw [Fintype.card_congr (seatVarEquiv S PortIdx)]
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hCardPort]
      omega
    change N.size ≤ (∑ m : Mod, (modBaseSize m + 3 * arity m)) + Fintype.card IntVar + totIn at hNSize
    exact seatPool_size_arith C_arith S totPorts T_in B_v B_p N_match.size N_le.size N.size
      hS_le_tot (by rw [hLeSz]; exact hLe B_p) (by rw [hMtSz]; exact hMtVol)
      (by dsimp only [inRecW, seatMetaW, totIn] at hModSum hNSize; omega)

end SimpleOmega94.Batcher

open SimpleOmega94

theorem solution :
    ∃ C_bs : ℕ, 1 ≤ C_bs ∧
      -- =======================================================================
      -- PART 1: Deterministic Batcher bitonic sorting bound on `sortFun`
      -- =======================================================================
      (∀ (K : Type) [Field K] (k lkey v : ℕ),
        netVol K (sortFun K k lkey v) ≤
          C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 1)) ∧
      -- =======================================================================
      -- PART 2: Arbitrary-width local 1-to-1 keyed active-record matching
      -- =======================================================================
      (∀ (K : Type) [Field K] (N_A N_B lkey v : ℕ),
        let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
        let recW : ℕ := 1 + lkey + v
        let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
          let actA (i : Fin N_A) : Bool :=
            input ⟨i.1 * recW, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let keyA (i : Fin N_A) : ℕ :=
            bitsToNat fun b : Fin lkey =>
              input ⟨i.1 * recW + 1 + b.1, by
                have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                  Nat.mul_le_mul_right recW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let valA (i : Fin N_A) (b : Fin v) : Bool :=
            input ⟨i.1 * recW + 1 + lkey + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let actB (j : Fin N_B) : Bool :=
            input ⟨(N_A + j.1) * recW, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let keyB (j : Fin N_B) : ℕ :=
            bitsToNat fun b : Fin lkey =>
              input ⟨(N_A + j.1) * recW + 1 + b.1, by
                have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                  Nat.mul_le_mul_right recW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let valB (j : Fin N_B) (b : Fin v) : Bool :=
            input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
             (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
             (∀ i : Fin N_A, actA i = true →
               ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
             (∀ j : Fin N_B, actB j = true →
               ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
          then 1 else 0
        netVol K matchPairsFun ≤
          C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2)) ∧
      -- =======================================================================
      -- PART 3: Single-slot universal seat-pool compiler
      -- =======================================================================
      (∀ (K : Type) [Field K] (K_seat : ℕ)
        (u_seat : Fin K_seat → ℕ)
        (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
        (_hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
        (S : ℕ) (seatKind : Fin S → Fin K_seat)
        (T_in B_v B_p : ℕ)
        (_hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p),
        let totPorts : ℕ := ∑ s : Fin S, u_seat (seatKind s)
        let k : ℕ := max 1 (Nat.clog 2 (T_in + totPorts))
        let inRecW : ℕ := 1 + (B_v + B_p) + 1
        let seatMetaW : ℕ := 1 + B_v + B_p
        let totIn : ℕ := T_in * inRecW + S * seatMetaW
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin totIn → Bool,
            let actIn (i : Fin T_in) : Bool :=
              x ⟨i.1 * inRecW, by
                have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                  Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let keyIn (i : Fin T_in) : ℕ :=
              bitsToNat fun b : Fin (B_v + B_p) =>
                x ⟨i.1 * inRecW + 1 + b.1, by
                  have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let bitIn (i : Fin T_in) : Bool :=
              x ⟨i.1 * inRecW + 1 + (B_v + B_p), by
                have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                  Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let actSeat (s : Fin S) : Bool :=
              x ⟨T_in * inRecW + s.1 * seatMetaW, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                  Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let vIdSeat (s : Fin S) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + b.1, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let degSeat (s : Fin S) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let portAct (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
              actSeat s && decide (p.1 < degSeat s)
            let portKey (s : Fin S) (p : Fin (u_seat (seatKind s))) : ℕ :=
              vIdSeat s + 2 ^ B_v * p.1
            let validMatch : Prop :=
              (∀ s : Fin S, actSeat s = true → degSeat s ≤ u_seat (seatKind s)) ∧
              (∀ i₁ i₂ : Fin T_in, actIn i₁ = true → actIn i₂ = true → keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
              (∀ s₁ s₂ : Fin S, ∀ (p₁ : Fin (u_seat (seatKind s₁))) (p₂ : Fin (u_seat (seatKind s₂))),
                portAct s₁ p₁ = true → portAct s₂ p₂ = true →
                portKey s₁ p₁ = portKey s₂ p₂ → (⟨s₁, p₁⟩ : Σ s, Fin (u_seat (seatKind s))) = ⟨s₂, p₂⟩) ∧
              (∀ i : Fin T_in, actIn i = true →
                ∃ (s : Fin S) (p : Fin (u_seat (seatKind s))),
                  portAct s p = true ∧ portKey s p = keyIn i) ∧
              (∀ (s : Fin S) (p : Fin (u_seat (seatKind s))), portAct s p = true →
                ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p)
            let seatBits (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
              if h : portAct s p = true ∧ ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p then
                bitIn (Classical.choose h.2)
              else false
            N.eval x =
              if validMatch then
                ∏ s : Fin S, W_seat (seatKind s) (seatBits s)
              else 0) ∧
          N.size ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (B_v + B_p + k + 2)) := by
  obtain ⟨C_arith, hCa, hArith⟩ := (SimpleOmega94.compression_prep).2.2.2.1
  refine ⟨116 * C_arith + 12600, by omega, ?_, ?_, ?_⟩
  · intro K _ k lkey v
    have hLe := (hArith K).2.1
    have h1 := SimpleOmega94.Batcher.batcher_sortFun_bound (K := K) C_arith hCa hLe k lkey v
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  · intro K _ N_A N_B lkey v
    have hLe := (hArith K).2.1
    have h1 := SimpleOmega94.Batcher.batcher_matchPairsFun_bound (K := K) C_arith hCa hLe N_A N_B lkey v
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  · intro K _ K_seat u_seat W_seat hPos S seatKind T_in B_v B_p hBp
    have hLe := (hArith K).2.1
    exact SimpleOmega94.Batcher.seatPoolNet_exists (K := K) C_arith hCa hLe K_seat u_seat W_seat hPos S seatKind T_in B_v B_p hBp
