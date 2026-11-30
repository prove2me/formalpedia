-- Prove2me | solution 1 for SennottDP.BOR.chain_bridges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:16.776022+00:00
-- url     : https://prove2.me/submissions/3a7666fa-28df-4897-9e0c-45bbaf72cec7

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}

lemma key_mc {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
    (d : RandStationaryPolicy M) (G : Set S) : ∀ (t : ℕ) (i : S) (g : S → ℝ≥0∞),
    (∑' s : Fin (t+1) → S, ∑' as : Fin t → Act,
      if (∀ k : Fin (t+1), 1 ≤ k.val → s k ∉ G) then
        histProb d.toPolicy i t s as * g (s (Fin.last t)) else 0)
    = ∑' j, pw (kerG d G) t i j * g j := by
  intro t
  induction t with
  | zero =>
    intro i g
    rw [← (Equiv.funUnique (Fin 1) S).symm.tsum_eq]
    simp [histProb, pw]
  | succ t ih =>
    intro i g
    have hpt : ∀ (x : S) (s' : Fin (t+1) → S) (a : Act) (as' : Fin t → Act),
        (if (∀ k : Fin (t+2), 1 ≤ k.val → (Fin.snoc s' x : Fin (t+2) → S) k ∉ G) then
          histProb d.toPolicy i (t+1) (Fin.snoc s' x) (Fin.snoc as' a) *
            g ((Fin.snoc s' x : Fin (t+2) → S) (Fin.last (t+1))) else 0)
        = if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then
            histProb d.toPolicy i t s' as' *
              (if x ∈ G then 0 else d.dist (s' (Fin.last t)) a * M.P (s' (Fin.last t)) a x * g x)
          else 0 := by
      intro x s' a as'
      have hc : (∀ k : Fin (t+2), 1 ≤ k.val → (Fin.snoc s' x : Fin (t+2) → S) k ∉ G) ↔
          ((∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) ∧ x ∉ G) := by
        constructor
        · intro h
          refine ⟨fun k hk => ?_, ?_⟩
          · have := h (Fin.castSucc k) (by simpa using hk)
            simpa using this
          · have := h (Fin.last (t+1)) (by simp)
            simpa using this
        · rintro ⟨h1, h2⟩ k hk
          induction k using Fin.lastCases with
          | last => simpa using h2
          | cast k => simpa using h1 k (by simpa using hk)
      rw [if_congr hc rfl rfl]
      simp only [histProb, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
        RandStationaryPolicy.toPolicy]
      by_cases h1 : (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) <;> by_cases h2 : x ∈ G <;>
        simp [h1, h2, mul_assoc]
    calc (∑' s : Fin (t+2) → S, ∑' as : Fin (t+1) → Act,
          if (∀ k : Fin (t+2), 1 ≤ k.val → s k ∉ G) then
            histProb d.toPolicy i (t+1) s as * g (s (Fin.last (t+1))) else 0)
        = ∑' x : S, ∑' s' : Fin (t+1) → S, ∑' a : Act, ∑' as' : Fin t → Act,
            if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then
              histProb d.toPolicy i t s' as' *
                (if x ∈ G then 0 else d.dist (s' (Fin.last t)) a * M.P (s' (Fin.last t)) a x * g x)
            else 0 := by
          rw [← (Fin.snocEquiv (fun _ => S)).tsum_eq, ENNReal.tsum_prod']
          refine tsum_congr (fun x => tsum_congr (fun s' => ?_))
          rw [← (Fin.snocEquiv (fun _ => Act)).tsum_eq, ENNReal.tsum_prod']
          refine tsum_congr (fun a => tsum_congr (fun as' => ?_))
          exact hpt x s' a as'
      _ = ∑' s' : Fin (t+1) → S, ∑' as' : Fin t → Act,
            if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then
              histProb d.toPolicy i t s' as' *
                (fun k => ∑' x, kerG d G k x * g x) (s' (Fin.last t))
            else 0 := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr (fun s' => ?_)
          conv_lhs => enter [1, x]; rw [ENNReal.tsum_comm]
          rw [ENNReal.tsum_comm]
          refine tsum_congr (fun as' => ?_)
          split_ifs with h1
          · simp only [kerG]
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr (fun x => ?_)
            split_ifs with h2
            · simp
            · rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          · simp
      _ = ∑' j, pw (kerG d G) (t+1) i j * g j := by
          refine (ih i (fun k => ∑' x, kerG d G k x * g x)).trans ?_
          simp only [pw]
          simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_comm]
          refine tsum_congr (fun k => tsum_congr (fun x => ?_))
          ring

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := by
  rw [← key_mc d ∅ t i (cst d)]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, implies_true, if_true]
  rfl

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j := by
  unfold passageCost
  refine tsum_congr (fun t => ?_)
  rw [← key_mc d G t i (cst d)]
  rfl

lemma fh_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S) :
    fh d G i (t+1) j = if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0 := rfl

lemma fh_zero (d : RandStationaryPolicy M) (G : Set S) (i j : S) : fh d G i 0 j = 0 := rfl

lemma histProb_snoc (d : RandStationaryPolicy M) (i : S) (t : ℕ) (s' : Fin (t+1) → S) (x : S)
    (as' : Fin t → Act) (a : Act) :
    histProb d.toPolicy i (t+1) (Fin.snoc s' x) (Fin.snoc as' a) =
      histProb d.toPolicy i t s' as' * d.dist (s' (Fin.last t)) a * M.P (s' (Fin.last t)) a x := by
  simp only [histProb, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
    RandStationaryPolicy.toPolicy]

lemma split_last (d : RandStationaryPolicy M) (i : S) (t : ℕ)
    (F : (Fin (t+1) → S) → S → ℝ≥0∞) :
    ∑' s : Fin (t+1+1) → S, ∑' as : Fin (t+1) → Act,
        histProb d.toPolicy i (t+1) s as * F (Fin.init s) (s (Fin.last (t+1))) =
      ∑' s' : Fin (t+1) → S, ∑' as' : Fin t → Act, histProb d.toPolicy i t s' as' *
        ∑' y, kerG d ∅ (s' (Fin.last t)) y * F s' y := by
  rw [← (Fin.snocEquiv (fun _ => S)).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr (fun s' => ?_)
  have e : ∀ x : S, ∑' as : Fin (t+1) → Act,
      histProb d.toPolicy i (t+1) ((Fin.snocEquiv (fun _ => S)) (x, s')) as *
        F (Fin.init ((Fin.snocEquiv (fun _ => S)) (x, s')))
          (((Fin.snocEquiv (fun _ => S)) (x, s')) (Fin.last (t+1))) =
      ∑' as' : Fin t → Act, ∑' a : Act, histProb d.toPolicy i t s' as' *
        (d.dist (s' (Fin.last t)) a * M.P (s' (Fin.last t)) a x * F s' x) := by
    intro x
    rw [← (Fin.snocEquiv (fun _ => Act)).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr (fun as' => tsum_congr (fun a => ?_))
    change histProb d.toPolicy i (t+1) (Fin.snoc s' x) (Fin.snoc as' a) *
      F (Fin.init (Fin.snoc (α := fun _ => S) s' x)) (Fin.snoc (α := fun _ => S) s' x (Fin.last (t+1))) = _
    rw [histProb_snoc, Fin.init_snoc, Fin.snoc_last]
    ring
  rw [tsum_congr e, ENNReal.tsum_comm]
  refine tsum_congr (fun as' => ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr (fun x => ?_)
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [ENNReal.tsum_mul_right]

lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := by
  have h := key_mc d ∅ t i (fun k => if k = j then 1 else 0)
  simp only [Set.mem_empty_iff_false, not_false_eq_true, implies_true, if_true, mul_ite,
    mul_one, mul_zero] at h
  rw [tsum_eq_single j (fun k hk => by simp [hk])] at h
  simpa [stateProb] using h

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := by
  cases t with
  | zero => simp [firstPassHit, fh_zero]
  | succ t =>
    unfold firstPassHit
    rw [if_neg (Nat.succ_ne_zero t)]
    have hc : ∀ s : Fin (t+1+1) → S,
        ((∀ k : Fin (t + 1 + 1), 1 ≤ k.val → k.val < t + 1 → s k ∉ G) ∧ s (Fin.last (t+1)) ∈ G ∧
          s (Fin.last (t+1)) = j) ↔
        ((∀ k : Fin (t+1), 1 ≤ k.val → Fin.init s k ∉ G) ∧ s (Fin.last (t+1)) ∈ G ∧
          s (Fin.last (t+1)) = j) := by
      intro s
      constructor
      · rintro ⟨H, h2⟩
        refine ⟨fun k hk => ?_, h2⟩
        exact H (Fin.castSucc k) (by simpa using hk) (by simpa using k.isLt)
      · rintro ⟨H, h2⟩
        refine ⟨fun k hk hk2 => ?_, h2⟩
        have := H ⟨k.val, hk2⟩ hk
        simpa [Fin.init] using this
    have e : ∀ s : Fin (t+1+1) → S, ∀ as : Fin (t+1) → Act,
        (if (∀ k : Fin (t + 1 + 1), 1 ≤ k.val → k.val < t + 1 → s k ∉ G) ∧ s (Fin.last (t+1)) ∈ G ∧
          s (Fin.last (t+1)) = j then histProb d.toPolicy i (t+1) s as else 0) =
        histProb d.toPolicy i (t+1) s as *
          (fun (s' : Fin (t+1) → S) (y : S) =>
            if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) ∧ y ∈ G ∧ y = j then (1 : ℝ≥0∞) else 0)
            (Fin.init s) (s (Fin.last (t+1))) := by
      intro s as
      simp only
      rw [if_congr (hc s) rfl rfl]
      split_ifs <;> simp
    rw [tsum_congr (fun s => tsum_congr (fun as => e s as))]
    refine (split_last d i t (fun s' y =>
      if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) ∧ y ∈ G ∧ y = j then (1 : ℝ≥0∞) else 0)).trans ?_
    have e2 : ∀ (s' : Fin (t+1) → S),
        ∑' y, kerG d ∅ (s' (Fin.last t)) y *
          (if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) ∧ y ∈ G ∧ y = j then (1 : ℝ≥0∞) else 0) =
        if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then
          (if j ∈ G then kerG d ∅ (s' (Fin.last t)) j else 0) else 0 := by
      intro s'
      rw [tsum_eq_single j]
      · by_cases h1 : (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) <;> by_cases h2 : j ∈ G <;>
          simp [h1, h2]
      · intro y hy; simp [hy]
    simp_rw [e2]
    have h := key_mc d G t i (fun k => if j ∈ G then kerG d ∅ k j else 0)
    rw [fh_succ]
    have e3 : ∀ (s' : Fin (t+1) → S) (as' : Fin t → Act),
        histProb d.toPolicy i t s' as' * (if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then
          (if j ∈ G then kerG d ∅ (s' (Fin.last t)) j else 0) else 0) =
        if (∀ k : Fin (t+1), 1 ≤ k.val → s' k ∉ G) then histProb d.toPolicy i t s' as' *
          (if j ∈ G then kerG d ∅ (s' (Fin.last t)) j else 0) else 0 := by
      intro s' as'; split_ifs <;> simp
    simp_rw [e3]
    rw [h]
    by_cases hj : j ∈ G <;> simp [hj]

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) :
    (∀ i t j, stateProb d.toPolicy i t j = pw (kerG d ∅) t i j) ∧
    (∀ i G t j, firstPassHit d.toPolicy i G t j = fh d G i t j) ∧
    (∀ i t, expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j) ∧
    (∀ i G, passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j) :=
  ⟨fun i t j => stateProb_eq_pw d i t j, fun i G t j => firstPassHit_eq_fh d i G t j,
   fun i t => expCost_eq_mc d i t, fun i G => passageCost_eq_mc d i G⟩
