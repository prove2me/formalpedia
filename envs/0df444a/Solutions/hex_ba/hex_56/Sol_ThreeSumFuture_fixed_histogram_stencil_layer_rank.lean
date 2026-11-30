-- Prove2me | solution 1 for ThreeSumFuture.fixed_histogram_stencil_layer_rank
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:49:23.583836+00:00
-- url     : https://prove2.me/submissions/1a17c58d-3fb3-4550-820d-c66b227d765d

import Theorems.hex_64.hex_6c.Thm_ThreeSumFuture_fixed_histogram_ternary_split
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

set_option maxHeartbeats 1000000

theorem solution {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (point : E → I → K) (queries below : Finset (I → ℕ))
    (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K) (layer a1 a2 : ℕ)
    (hquery : ∀ q ∈ queries, ∀ i, q i ≤ 2)
    (hgrade : ∀ q ∈ queries, (∑ i, q i) = 2*a1 + 4*a2)
    (hlayer : ∀ r ∈ below, (∑ i, r i) = layer)
    (htwos : ∀ r ∈ below, 2*a2 ≤ (Finset.univ.filter fun i => r i = 2).card)
    (hbelow : ∀ r ∈ below, ∃ q ∈ queries, (∀ i, r i ≤ q i) ∧
      (∑ i, (q i - r i)) ≤ 2*a2)
    (hexact : ∀ q ∈ queries, ∀ a b : I → ℕ, (∀ i, a i ≤ 2) → (∀ i, b i ≤ 2) →
        (Finset.univ.filter fun i => a i = 1).card = a1 →
        (Finset.univ.filter fun i => b i = 1).card = a1 →
        (Finset.univ.filter fun i => a i = 2).card = a2 →
        (Finset.univ.filter fun i => b i = 2).card = a2 →
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ (a i + b i)) =
        if (fun i => a i + b i) = q then 1 else 0) :
    below.card ≤ (queries.biUnion stencil).card := by
  classical
  let nodes := queries.biUnion stencil
  let degree (a : I → ℕ) : ℕ := ∑ i, a i
  let value (e : E) (a : I → ℕ) : K := ∏ i, point e i ^ a i
  let q (r : below) := Classical.choose (hbelow r.val r.property)
  have hq (r : below) : q r ∈ queries ∧ (∀ i, r.val i ≤ q r i) ∧
      (∑ i, (q r i - r.val i)) ≤ 2*a2 :=
    Classical.choose_spec (hbelow r.val r.property)
  let diff (r : below) (i : I) : ℕ := q r i - r.val i
  let W (r : below) (e : nodes) : K :=
    if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val (diff r) else 0
  have basis (r s : below) :
      (∑ e : nodes, W r e * value e.val s.val) = if s = r then 1 else 0 := by
    let shifted (i : I) := s.val i + diff r i
    have hsum : degree (diff r) + degree r.val = degree (q r) := by
      unfold degree
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel ((hq r).2.1 i)
    have hshift : degree shifted = degree s.val + degree (diff r) := by
      simp only [degree, shifted, Finset.sum_add_distrib]
    have hdegree' : degree shifted = degree (q r) := by
      have hS := hlayer s.val s.property
      have hR := hlayer r.val r.property
      change degree s.val = layer at hS
      change degree r.val = layer at hR
      omega
    have hcap (i : I) : shifted i ≤ 4 := by
      have hqR := hquery (q r) (hq r).1 i
      have hqS := hquery (q s) (hq s).1 i
      have hs := (hq s).2.1 i
      change s.val i + (q r i - r.val i) ≤ 4
      omega
    have hpow (e : E) : value e (diff r) * value e s.val = value e shifted := by
      unfold value
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [shifted, pow_add]
      rw [mul_comm]
    have hdetect : shifted = q r ↔ s = r := by
      constructor
      · intro hs
        apply Subtype.ext
        funext i
        have hi := congrFun hs i
        change s.val i + (q r i - r.val i) = q r i at hi
        have hqri := (hq r).2.1 i
        omega
      · intro hs
        subst s
        funext i
        change r.val i + (q r i - r.val i) = q r i
        exact Nat.add_sub_of_le ((hq r).2.1 i)
    have hinc : stencil (q r) ⊆ nodes :=
      fun e he => Finset.mem_biUnion.mpr ⟨q r, (hq r).1, he⟩
    calc
      (∑ e : nodes, W r e * value e.val s.val) =
        ∑ e : nodes, if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val shifted else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          dsimp [W]
          split_ifs with he
          · rw [mul_assoc, hpow]
          · rw [zero_mul]
      _ = ∑ e ∈ nodes, if e ∈ stencil (q r) then coeff (q r) e * value e shifted else 0 := by
          exact Finset.sum_coe_sort nodes (fun e => if e ∈ stencil (q r) then coeff (q r) e * value e shifted else (0 : K))
      _ = ∑ e ∈ stencil (q r), coeff (q r) e * value e shifted := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hinc h, h⟩⟩
      _ = if s = r then 1 else 0 := by
          have hsumX : (∑ i, shifted i) = 2*a1 + 4*a2 :=
            hdegree'.trans (hgrade (q r) (hq r).1)
          have hlo : (∑ i, (shifted i - 2)) ≤ 2*a2 := by
            apply le_trans _ (hq r).2.2
            apply Finset.sum_le_sum
            intro i _
            have hs := ((hq s).2.1 i).trans (hquery (q s) (hq s).1 i)
            change s.val i + (q r i - r.val i) - 2 ≤ q r i - r.val i
            omega
          have hhi : 2*a2 ≤ ∑ i, shifted i / 2 := by
            calc
              _ ≤ (Finset.univ.filter fun i => s.val i = 2).card := htwos s.val s.property
              _ = ∑ i, if s.val i = 2 then (1 : ℕ) else 0 := by
                simp only [Finset.sum_boole, Nat.cast_id]
              _ ≤ _ := Finset.sum_le_sum (fun i _ => by
                by_cases hs : s.val i = 2
                · rw [if_pos hs]
                  change 1 ≤ (s.val i + diff r i) / 2
                  omega
                · simp [hs])
          obtain ⟨a,b,hsplit,ha1,hb1,ha2,hb2⟩ :=
            ThreeSumFuture.fixed_histogram_ternary_split shifted a1 a2 hcap hsumX hlo hhi
          have hAB : (fun i => a i + b i) = shifted := funext (fun i => (hsplit i).2.2)
          have h := hexact (q r) (hq r).1 a b (fun i => (hsplit i).1)
            (fun i => (hsplit i).2.1) ha1 hb1 ha2 hb2
          change (∑ e ∈ stencil (q r), coeff (q r) e * value e (fun i => a i + b i)) =
            (if (fun i => a i + b i) = q r then 1 else 0) at h
          rw [hAB] at h
          simpa only [hdetect] using h
  have hindependent : LinearIndependent K W := by
    apply linearIndependent_iff'.mpr
    intro xs g heq s hs

    have hcol (e : nodes) : (∑ i ∈ xs, g i * W i e) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun heq e
    have hsum : (∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
    have hone (i : below) :
        g i * (∑ e : nodes, W i e * value e.val s.val) = if i = s then g s else 0 := by
      rw [basis i s]
      by_cases his : i = s
      · subst i
        simp
      · simp [his, Ne.symm his]
    calc
      g s = ∑ i ∈ xs, if i = s then g s else 0 := by simp [hs]
      _ = ∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val := by
        exact Finset.sum_congr rfl (fun i hi => (hone i).symm)
      _ = 0 := hsum
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, nodes] using
    hindependent.fintype_card_le_finrank



