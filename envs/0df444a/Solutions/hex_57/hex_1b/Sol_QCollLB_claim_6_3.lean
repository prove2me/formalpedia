-- Prove2me | solution 1 for QCollLB.claim_6_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:33:25.276554+00:00
-- url     : https://prove2.me/submissions/af639def-66cc-4210-bfde-baedb7f82f7d

import Mathlib
import Definitions.hex_ff.hex_68.Def_QCollLB_Buckets

open QCollLB

lemma qcoll_xPi_mem {n N q k : ℕ} [NeZero q] (ι : Fin N ↪ ZMod q)
    (b : Fin n → Fin N) (hb : IsBucketMap k b) (π : Equiv.Perm (Fin n)) :
    xPi ι b π ∈ balancedSet k ι := by
  classical
  simp only [balancedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y
  have h1 : (Finset.univ.filter fun i => xPi ι b π i = ι y) =
      (Finset.univ.filter fun u => b u = y).map π.symm.toEmbedding := by
    ext i
    simp [xPi]
  rw [h1, Finset.card_map]
  exact hb y

lemma qcoll_surj {n N q k : ℕ} [NeZero q] (ι : Fin N ↪ ZMod q)
    (b : Fin n → Fin N) (hb : IsBucketMap k b) (x : Fin n → ZMod q)
    (hx : x ∈ balancedSet k ι) : ∃ σ : Equiv.Perm (Fin n), xPi ι b σ = x := by
  classical
  simp only [balancedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hn : n = N * k := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := b) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [this, Finset.sum_congr rfl (fun y _ => hb y)]
    simp
  have hrange : ∀ i, ∃ y, x i = ι y := by
    have hS : (Finset.univ.biUnion fun y => Finset.univ.filter fun i => x i = ι y) =
        Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion]
      · simp [hx, hn]
      · intro y _ y' _ hyy'
        rw [Function.onFun, Finset.disjoint_filter]
        intro i _ h1 h2
        exact hyy' (ι.injective (h1.symm.trans h2))
    intro i
    have : i ∈ (Finset.univ.biUnion fun y => Finset.univ.filter fun i => x i = ι y) := by
      rw [hS]; exact Finset.mem_univ _
    simpa using this
  choose xt hxt using hrange
  have hfib : ∀ y, Fintype.card {a // xt a = y} = Fintype.card {u // b u = y} := by
    intro y
    rw [Fintype.card_subtype, Fintype.card_subtype, hb y, ← hx y]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [hxt i, h]
    · intro h; rw [hxt i] at h; exact ι.injective h
  let e : ∀ y, {a // xt a = y} ≃ {u // b u = y} := fun y => Fintype.equivOfCardEq (hfib y)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  simp only [xPi]
  rw [Equiv.ofFiberEquiv_map e i, ← hxt i]

theorem solution {n N q k : ℕ} [NeZero q] (_hk : 2 ≤ k) (ι : Fin N ↪ ZMod q)
    (b : Fin n → Fin N) (hb : IsBucketMap k b) :
    (∀ π : Equiv.Perm (Fin n), xPi ι b π ∈ balancedSet k ι) ∧
      ∀ x ∈ balancedSet (n := n) k ι,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => xPi ι b π = x).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
          1 / ((balancedSet (n := n) k ι).card : ℝ) := by
  classical
  refine ⟨qcoll_xPi_mem ι b hb, ?_⟩
  set X := balancedSet (n := n) k ι with hX
  set x0 := xPi ι b 1 with hx0
  let F : (Fin n → ZMod q) → Finset (Equiv.Perm (Fin n)) := fun x =>
    Finset.univ.filter fun π : Equiv.Perm (Fin n) => xPi ι b π = x
  have hF : ∀ x ∈ X, (F x).card = (F x0).card := by
    intro x hx
    obtain ⟨σ, rfl⟩ := qcoll_surj ι b hb x hx
    symm
    refine Finset.card_bij (fun π _ => π * σ) ?_ ?_ ?_
    · intro π hπ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext i
      have := congrFun hπ (σ i)
      simpa [xPi, x0] using this
    · intro π _ π' _ h
      exact mul_right_cancel h
    · intro ρ hρ
      refine ⟨ρ * σ⁻¹, ?_, by simp⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      funext i
      have := congrFun hρ (σ⁻¹ i)
      simpa [xPi, x0] using this
  have hsum : Fintype.card (Equiv.Perm (Fin n)) = X.card * (F x0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := xPi ι b) (t := X)
      (fun π _ => qcoll_xPi_mem ι b hb π)]
    rw [Finset.sum_congr rfl (fun x hx => hF x hx), Finset.sum_const, smul_eq_mul]
  have hXpos : (X.card : ℝ) ≠ 0 := by
    have : 0 < X.card := Finset.card_pos.mpr ⟨_, qcoll_xPi_mem ι b hb 1⟩
    positivity
  intro x hx
  have hFpos : ((F x0).card : ℝ) ≠ 0 := by
    have : 0 < (F x0).card := Finset.card_pos.mpr ⟨1, by simp [F, x0]⟩
    positivity
  change ((F x).card : ℝ) / _ = _
  rw [hF x hx, hsum]
  push_cast
  field_simp
