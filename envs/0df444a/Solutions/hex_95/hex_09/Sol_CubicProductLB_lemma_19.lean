-- Prove2me | solution 1 for CubicProductLB.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:13:49.227694+00:00
-- url     : https://prove2.me/submissions/54c84330-45ff-4336-92a8-6283bebc1a0d

import Mathlib
import Definitions.hex_84.hex_c0.Def_CubicProductLB_TriplePartition
import Definitions.hex_ef.hex_f4.Def_CubicProductLB_IsTwoSimple
import Definitions.hex_47.hex_5a.Def_CubicProductLB_HasObsRep

open CubicProductLB

namespace L19

/-- every fibre of the block map has exactly three elements -/
def Valid {α β : Type} [Fintype α] [DecidableEq β] (blk : α → β) : Prop :=
  ∀ j, (Finset.univ.filter fun i => blk i = j).card = 3

/-- some block is monochromatic -/
def Mono {α β C : Type} (χ : α → C) (blk : α → β) : Prop :=
  ∃ j, ∀ i i', blk i = j → blk i' = j → χ i = χ i'

def Good (C α β : Type) [Fintype α] [DecidableEq β] (θ : ℝ) : Prop :=
  ∀ (ι : Type) (I : Finset ι) (χ : ι → α → C), ∃ blk : α → β, Valid blk ∧
    ∃ J ⊆ I, (∀ q ∈ I, q ∉ J → Mono (χ q) blk) ∧ (J.card : ℝ) ≤ θ * I.card

lemma good_sum {C α β α' β' : Type} [Fintype α] [DecidableEq β] [Fintype α'] [DecidableEq β']
    {θ₁ θ₂ : ℝ} (h2 : 0 ≤ θ₂) (h₁ : Good C α β θ₁) (h₂ : Good C α' β' θ₂) :
    Good C (α ⊕ α') (β ⊕ β') (θ₁ * θ₂) := by
  intro ι I χ
  obtain ⟨b1, v1, J1, hJ1, m1, c1⟩ := h₁ ι I (fun q a => χ q (Sum.inl a))
  obtain ⟨b2, v2, J2, hJ2, m2, c2⟩ := h₂ ι J1 (fun q a => χ q (Sum.inr a))
  refine ⟨Sum.map b1 b2, ?_, J2, hJ2.trans hJ1, ?_, ?_⟩
  · intro j
    rcases j with j | j
    · have hs : (Finset.univ.filter fun i : α ⊕ α' => Sum.map b1 b2 i = Sum.inl j)
          = (Finset.univ.filter fun i => b1 i = j).map Function.Embedding.inl := by
        ext x
        rcases x with x | x <;> simp
      rw [hs, Finset.card_map, v1 j]
    · have hs : (Finset.univ.filter fun i : α ⊕ α' => Sum.map b1 b2 i = Sum.inr j)
          = (Finset.univ.filter fun i => b2 i = j).map Function.Embedding.inr := by
        ext x
        rcases x with x | x <;> simp
      rw [hs, Finset.card_map, v2 j]
  · intro q hq hq2
    by_cases hq1 : q ∈ J1
    · obtain ⟨j, hj⟩ := m2 q hq1 hq2
      refine ⟨Sum.inr j, ?_⟩
      intro i i' hi hi'
      rcases i with i | i <;> rcases i' with i' | i' <;> simp at hi hi'
      exact hj i i' hi hi'
    · obtain ⟨j, hj⟩ := m1 q hq hq1
      refine ⟨Sum.inl j, ?_⟩
      intro i i' hi hi'
      rcases i with i | i <;> rcases i' with i' | i' <;> simp at hi hi'
      exact hj i i' hi hi'
  · calc (J2.card : ℝ) ≤ θ₂ * J1.card := c2
      _ ≤ θ₂ * (θ₁ * I.card) := mul_le_mul_of_nonneg_left c1 h2
      _ = θ₁ * θ₂ * I.card := by ring

lemma good_equiv {C α β α' β' : Type} [Fintype α] [DecidableEq β] [Fintype α'] [DecidableEq β']
    {θ : ℝ} (ea : α ≃ α') (eb : β ≃ β') (h : Good C α β θ) : Good C α' β' θ := by
  intro ι I χ
  obtain ⟨b, v, J, hJ, m, c⟩ := h ι I (fun q a => χ q (ea a))
  refine ⟨fun x => eb (b (ea.symm x)), ?_, J, hJ, ?_, c⟩
  · intro j
    rw [← v (eb.symm j), ← Finset.card_map ea.toEmbedding]
    congr 1
    show (Finset.univ.filter fun x => eb (b (ea.symm x)) = j)
      = (Finset.univ.filter fun i => b i = eb.symm j).map ea.toEmbedding
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hx
      exact ⟨ea.symm x, by rw [← hx]; simp, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simp [hy]
  · intro q hq hq1
    obtain ⟨j, hj⟩ := m q hq hq1
    refine ⟨eb j, ?_⟩
    intro i i' hi hi'
    have := hj (ea.symm i) (ea.symm i') (eb.injective hi) (eb.injective hi')
    simpa using this

lemma fib {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β × Fin 3) (j : β) :
    (Finset.univ.filter fun i => (e i).1 = j).card = 3 := by
  have h1 : (Finset.univ.filter fun i => (e i).1 = j)
      = (({j} : Finset β) ×ˢ (Finset.univ : Finset (Fin 3))).map e.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_singleton, and_true]
    constructor
    · intro hx
      exact ⟨e x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [h1, Finset.card_map, Finset.card_product]
  simp

lemma exists_perm {α : Type} [Fintype α] [DecidableEq α] (t t' : Finset α)
    (h : t.card = t'.card) : ∃ σ : Equiv.Perm α, ∀ i, σ i ∈ t' → i ∈ t := by
  classical
  have e1 : {a // a ∈ t} ≃ {a // a ∈ t'} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  have e2 : {a // ¬ a ∈ t} ≃ {a // ¬ a ∈ t'} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp [Fintype.card_coe, h])
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  intro i hi
  by_contra hit
  have : Equiv.subtypeCongr e1 e2 i = (e2 ⟨i, hit⟩ : α) := by
    simp [Equiv.subtypeCongr, hit]
  rw [this] at hi
  exact (e2 ⟨i, hit⟩).2 hi

lemma exists_valid_with {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hc : Fintype.card α = 3 * Fintype.card β) (t : Finset α) (ht : t.card = 3) :
    ∃ blk : α → β, Valid blk ∧ ∃ j, ∀ i, blk i = j → i ∈ t := by
  have e0 : α ≃ β × Fin 3 := Fintype.equivOfCardEq (by simp [hc, mul_comm])
  have hpos : 0 < Fintype.card β := by
    by_contra h0
    have : Fintype.card α = 0 := by rw [hc]; simp; omega
    have h3 : t.card ≤ Fintype.card α := Finset.card_le_univ t
    omega
  obtain ⟨b0⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨σ, hσ⟩ := exists_perm t (Finset.univ.filter fun i => (e0 i).1 = b0)
    (by rw [ht, fib e0 b0])
  refine ⟨fun i => (e0 (σ i)).1, ?_, b0, ?_⟩
  · intro j
    exact fib (σ.trans e0) j
  · intro i hi
    apply hσ
    simp [hi]

lemma good_base (C α β : Type) [Fintype C] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (hc : Fintype.card α = 3 * Fintype.card β)
    (hC : 2 * Fintype.card C < Fintype.card α) :
    Good C α β (1 - 1 / ((Fintype.card (α → β) : ℝ) + 2)) := by
  classical
  intro ι I χ
  set T : ℝ := (Fintype.card (α → β) : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  -- each colouring has a valid block map with a monochromatic block
  have key : ∀ χ0 : α → C, ∃ blk : α → β, Valid blk ∧ Mono χ0 blk := by
    intro χ0
    obtain ⟨c, hcc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := χ0) (n := 2)
      (by rw [mul_comm] at hC; exact hC)
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun x => χ0 x = c)
      (n := 3) (by omega)
    obtain ⟨blk, hv, j, hj⟩ := exists_valid_with hc t ht
    refine ⟨blk, hv, j, ?_⟩
    intro i i' hi hi'
    have h1 := hts (hj i hi)
    have h2 := hts (hj i' hi')
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2]
  by_cases hI : I = ∅
  · subst hI
    have h3 : 3 ≤ (Finset.univ : Finset α).card := by
      rw [Finset.card_univ]
      have : 0 < Fintype.card β := by
        by_contra h0
        omega
      omega
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨blk, hv, -⟩ := exists_valid_with (β := β) hc t ht
    exact ⟨blk, hv, ∅, Finset.Subset.refl _, by simp, by simp⟩
  choose g hgv hgm using key
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := I) (t := (Finset.univ : Finset (α → β))) (f := fun q => g (χ q))
    (b := (I.card : ℝ) / (T + 2)) (fun _ _ => Finset.mem_univ _)
    ⟨g (χ (Finset.nonempty_iff_ne_empty.mpr hI).choose), Finset.mem_univ _⟩
    (by
      rw [Finset.card_univ, nsmul_eq_mul, ← hT]
      have hIc : (0:ℝ) ≤ I.card := by positivity
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith)
  have hIpos : (0:ℝ) < I.card := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
    exact_mod_cast this
  have hfpos : 0 < (I.filter fun q => g (χ q) = y).card := by
    have : (0:ℝ) < ((I.filter fun q => g (χ q) = y).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hy
    exact_mod_cast this
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hfpos
  have hyv : Valid y := by
    rw [← (Finset.mem_filter.mp hq0).2]
    exact hgv _
  refine ⟨y, hyv, I.filter (fun q => ¬ g (χ q) = y), Finset.filter_subset _ _, ?_, ?_⟩
  · intro q hq hqJ
    have : g (χ q) = y := by
      by_contra hne
      exact hqJ (Finset.mem_filter.mpr ⟨hq, hne⟩)
    rw [← this]
    exact hgm _
  · have hsplit := Finset.card_filter_add_card_filter_not (s := I)
      (fun q => g (χ q) = y)
    have hs : ((I.filter fun q => g (χ q) = y).card : ℝ)
        + ((I.filter fun q => ¬ g (χ q) = y).card : ℝ) = I.card := by
      exact_mod_cast hsplit
    have : (1 - 1 / (T + 2)) * (I.card : ℝ) = I.card - (I.card : ℝ) / (T + 2) := by ring
    rw [this]
    linarith

lemma good_pow (C : Type) [Fintype C] (e : ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (h0 : Good C (Fin (3 * 2 ^ e)) (Fin (2 ^ e)) θ) :
    ∀ k : ℕ, Good C (Fin (3 * 2 ^ (e + k))) (Fin (2 ^ (e + k))) (θ ^ (2 ^ k)) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h := good_sum (pow_nonneg hθ _) ih ih
    have h' := good_equiv
      (finSumFinEquiv.trans (finCongr (by ring : 3 * 2 ^ (e + k) + 3 * 2 ^ (e + k)
        = 3 * 2 ^ (e + (k + 1)))))
      (finSumFinEquiv.trans (finCongr (by ring : 2 ^ (e + k) + 2 ^ (e + k)
        = 2 ^ (e + (k + 1))))) h
    have he : θ ^ 2 ^ (k + 1) = θ ^ 2 ^ k * θ ^ 2 ^ k := by
      rw [pow_succ, pow_mul]; ring
    rw [he]
    exact h'

end L19

open L19 in
theorem solution (r : ℕ) (hr : 1 ≤ r) :
    ∃ γ : ℝ, 1 < γ ∧ ∃ N₀ : ℕ, ∀ d : ℕ, N₀ ≤ 3 * 2 ^ d →
      ∀ (S : ℕ) (f : Fin S → (Fin (3 * 2 ^ d) → Bool) → ZMod 2),
        (∀ q, HasObsRep r (f q)) → (S : ℝ) < γ ^ (3 * 2 ^ d) →
        ∃ P : TriplePartition (2 ^ d), IsTwoSimple ((fun z => ∑ q, f q z) ∘ P.iota) := by
  classical
  set C : Type := Fin r → ZMod 3 with hCdef
  set e : ℕ := Fintype.card C with he
  have hcard : Fintype.card (Fin (3 * 2 ^ e)) = 3 * Fintype.card (Fin (2 ^ e)) := by simp
  have hC2 : 2 * Fintype.card C < Fintype.card (Fin (3 * 2 ^ e)) := by
    have := Nat.lt_two_pow_self (n := e)
    simp only [Fintype.card_fin]
    omega
  have hbase := good_base C (Fin (3 * 2 ^ e)) (Fin (2 ^ e)) hcard hC2
  set T : ℝ := (Fintype.card (Fin (3 * 2 ^ e) → Fin (2 ^ e)) : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  set θ : ℝ := 1 - 1 / (T + 2) with hθ
  have hθpos : 0 < θ := by
    rw [hθ, sub_pos, div_lt_one (by linarith)]; linarith
  have hθlt : θ < 1 := by
    rw [hθ]; have : 0 < 1 / (T + 2) := by positivity
    linarith
  have hn0 : (0:ℝ) < ((3 * 2 ^ e : ℕ) : ℝ) := by positivity
  refine ⟨(θ⁻¹) ^ (1 / ((3 * 2 ^ e : ℕ) : ℝ)), ?_, 3 * 2 ^ e, ?_⟩
  · apply Real.one_lt_rpow
    · exact (one_lt_inv₀ hθpos).mpr hθlt
    · positivity
  intro d hd S f hrep hS
  have hed : e ≤ d := by
    have : 2 ^ e ≤ 2 ^ d := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hed
  have hgood := good_pow C e θ hθpos.le hbase k
  -- rewrite the size bound
  have hγ : ((θ⁻¹) ^ (1 / ((3 * 2 ^ e : ℕ) : ℝ))) ^ (3 * 2 ^ (e + k)) = (θ⁻¹) ^ (2 ^ k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hθpos.le)]
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    rw [pow_add]
    field_simp
  rw [hγ] at hS
  choose c lam h hf using hrep
  obtain ⟨blk, hv, J, -, hm, hJ⟩ := hgood (Fin S) Finset.univ (fun q i a => lam q a i)
  have hJ0 : J = ∅ := by
    by_contra hne
    have h1 : (1:ℝ) ≤ J.card := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      exact_mod_cast this
    have h2 : (J.card : ℝ) < 1 := by
      calc (J.card : ℝ) ≤ θ ^ 2 ^ k * (Finset.univ : Finset (Fin S)).card := hJ
        _ = θ ^ 2 ^ k * S := by simp
        _ < θ ^ 2 ^ k * (θ⁻¹) ^ 2 ^ k := by
            apply mul_lt_mul_of_pos_left hS (by positivity)
        _ = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hθpos.ne', one_pow]
    linarith
  have hmono : ∀ q, Mono (fun i a => lam q a i) blk := by
    intro q
    exact hm q (Finset.mem_univ _) (by rw [hJ0]; simp)
  choose j hj using hmono
  have hvalid : ∀ j', (Finset.univ.filter fun i => blk i = j').card = 3 := by
    intro j'
    convert hv j'
  refine ⟨⟨blk, hvalid⟩, S, fun q => f q ∘ (TriplePartition.iota ⟨blk, hvalid⟩), j, ?_, ?_⟩
  · intro y
    simp
  · intro q y b
    simp only [Function.comp, hf]
    congr 1
    funext a
    congr 1
    -- the block j q contributes nothing
    have hz : ∀ g : Fin (2 ^ (e + k)) → Bool,
        ∑ i, lam q a i * (if g (blk i) then (1 : ZMod 3) else 0)
          = ∑ i ∈ Finset.univ.filter (fun i => ¬ blk i = j q),
              lam q a i * (if g (blk i) then (1 : ZMod 3) else 0) := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => blk i = j q)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i => blk i = j q),
          lam q a i * (if g (blk i) then (1 : ZMod 3) else 0) = 0 := by
        have hpos : 0 < (Finset.univ.filter fun i => blk i = j q).card := by
          rw [hvalid]; norm_num
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
        have hi0' : blk i0 = j q := (Finset.mem_filter.mp hi0).2
        rw [Finset.sum_congr rfl (g := fun _ =>
          lam q a i0 * (if g (j q) then (1 : ZMod 3) else 0))]
        · rw [Finset.sum_const, hvalid]
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [nsmul_eq_mul]
          push_cast
          rw [h3, zero_mul]
        · intro i hi
          have hi' : blk i = j q := (Finset.mem_filter.mp hi).2
          have hh : lam q a i = lam q a i0 := congr_fun (hj q i i0 hi' hi0') a
          rw [hi', hh]
      rw [hzero, zero_add]
    have e1 := hz (Function.update y (j q) b)
    have e2 := hz y
    simp only [TriplePartition.iota]
    refine e1.trans (Eq.trans ?_ e2.symm)
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : ¬ blk i = j q := (Finset.mem_filter.mp hi).2
    rw [Function.update_of_ne hi']
