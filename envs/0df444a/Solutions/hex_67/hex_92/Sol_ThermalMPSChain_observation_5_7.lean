-- Prove2me | solution 1 for ThermalMPSChain.observation_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:58.747497+00:00
-- url     : https://prove2.me/submissions/7d9fe2e5-499d-4ede-80f7-5ce50369e73b

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace O57Aux

section general

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ j, Fintype (κ j)]
  [∀ j, DecidableEq (κ j)]

/-- factorization of a sum over all coordinates through the shared coordinates -/
lemma sum_factor (PA PB : ι → Prop) [DecidablePred PA] [DecidablePred PB]
    (hcov : ∀ j, PA j ∨ PB j) (d : ∀ j, κ j) (F G : (∀ j, κ j) → ℂ)
    (hF : ∀ β β' : (∀ j, κ j), (∀ j, PA j → β j = β' j) → F β = F β')
    (hG : ∀ β β' : (∀ j, κ j), (∀ j, PB j → β j = β' j) → G β = G β') :
    ∑ β, F β * G β = ∑ γ : (∀ j : {j // PA j ∧ PB j}, κ j.1),
      (∑ β : (∀ j, κ j), (if (∀ j (h : PA j ∧ PB j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PA j → β j = d j)
        then F β else 0)) *
      (∑ β : (∀ j, κ j), (if (∀ j (h : PA j ∧ PB j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PB j → β j = d j)
        then G β else 0)) := by
  -- expand the right-hand side into a filtered triple sum
  set SA : (∀ j : {j // PA j ∧ PB j}, κ j.1) → (∀ j, κ j) → Prop := fun γ β =>
    (∀ j (h : PA j ∧ PB j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PA j → β j = d j) with hSA
  set SB : (∀ j : {j // PA j ∧ PB j}, κ j.1) → (∀ j, κ j) → Prop := fun γ β =>
    (∀ j (h : PA j ∧ PB j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PB j → β j = d j) with hSB
  have hR : ∀ γ, (∑ β : (∀ j, κ j), (if SA γ β then F β else 0)) *
      (∑ β : (∀ j, κ j), (if SB γ β then G β else 0)) =
      ∑ q : (∀ j, κ j) × (∀ j, κ j), (if SA γ q.1 ∧ SB γ q.2 then F q.1 * G q.2 else 0) := by
    intro γ
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro q _
    by_cases h1 : SA γ q.1 <;> by_cases h2 : SB γ q.2 <;> simp [h1, h2]
  simp only [hSA, hSB] at hR
  rw [Finset.sum_congr rfl (fun γ _ => hR γ), ← Finset.sum_product', ← Finset.sum_filter]
  symm
  apply Finset.sum_nbij'
    (fun p : (∀ j : {j // PA j ∧ PB j}, κ j.1) × (∀ j, κ j) × (∀ j, κ j) =>
      (fun k => if PA k then p.2.1 k else p.2.2 k))
    (fun β : (∀ j, κ j) => (((fun j => β j.1) : ∀ j : {j // PA j ∧ PB j}, κ j.1),
      ((fun k => if PA k then β k else d k) : ∀ j, κ j),
      ((fun k => if PB k then β k else d k) : ∀ j, κ j)))
  · intro p _; exact Finset.mem_univ _
  · intro β _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨⟨fun j h => ?_, fun j h => ?_⟩, ⟨fun j h => ?_, fun j h => ?_⟩⟩
    · simp [h.1]
    · simp [h]
    · simp [h.2]
    · simp [h]
  · intro p hp
    obtain ⟨γ, β, β'⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hp
    simp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      simp only [j.2.1, if_true]
      exact hA1 j.1 j.2
    · funext k
      simp only
      by_cases hk : PA k
      · simp [hk]
      · simp [hk, hA2 k hk]
    · funext k
      simp only
      by_cases hk : PB k
      · by_cases hk' : PA k
        · simp only [hk, hk', if_true]
          rw [hA1 k ⟨hk', hk⟩, hB1 k ⟨hk', hk⟩]
        · simp [hk, hk']
      · simp only [hk, if_false]
        exact (hB2 k hk).symm
  · intro β _
    funext k
    by_cases hk : PA k
    · simp [hk]
    · have := (hcov k).resolve_left hk
      simp [hk, this]
  · intro p hp
    obtain ⟨γ, β, β'⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hp
    simp only
    congr 1
    · apply hF
      intro j hj
      simp [hj]
    · apply hG
      intro j hj
      by_cases hk' : PA j
      · simp only [hk', if_true]
        rw [hA1 j ⟨hk', hj⟩, hB1 j ⟨hk', hj⟩]
      · simp [hk']

end general

section mps

open QuantumFunctionalEstimation.Master.Supplement

variable {n χ : ℕ}

/-- bonds adjacent to a site of `A` / of its complement -/
def PA (A : Finset (Fin n)) (j : Fin (n + 1)) : Prop := ∃ i : Fin n, i ∈ A ∧ (i.castSucc = j ∨ i.succ = j)
def PB (A : Finset (Fin n)) (j : Fin (n + 1)) : Prop := ∃ i : Fin n, i ∉ A ∧ (i.castSucc = j ∨ i.succ = j)

lemma hcov (hn : 1 ≤ n) (A : Finset (Fin n)) (j : Fin (n + 1)) : PA A j ∨ PB A j := by
  by_cases hj : j.val < n
  · by_cases hi : (⟨j.val, hj⟩ : Fin n) ∈ A
    · exact Or.inl ⟨⟨j.val, hj⟩, hi, Or.inl (Fin.ext rfl)⟩
    · exact Or.inr ⟨⟨j.val, hj⟩, hi, Or.inl (Fin.ext rfl)⟩
  · have hj' : j.val = n := by have := j.isLt; omega
    by_cases hi : (⟨n - 1, by omega⟩ : Fin n) ∈ A
    · exact Or.inl ⟨⟨n - 1, by omega⟩, hi, Or.inr (Fin.ext (by simp; omega))⟩
    · exact Or.inr ⟨⟨n - 1, by omega⟩, hi, Or.inr (Fin.ext (by simp; omega))⟩

lemma adj_val {A : Finset (Fin n)} {j : Fin (n + 1)} {i : Fin n}
    (h : i.castSucc = j ∨ i.succ = j) : i.val = j.val ∨ i.val + 1 = j.val := by
  rcases h with h | h
  · left; rw [← h]; simp
  · right; rw [← h]; simp

lemma shared_cases {A : Finset (Fin n)} {j : Fin (n + 1)} (hj : PA A j ∧ PB A j) :
    ∃ i i' : Fin n, i ∈ A ∧ i' ∉ A ∧
      ((i.val + 1 = j.val ∧ i'.val = j.val) ∨ (i.val = j.val ∧ i'.val + 1 = j.val)) := by
  obtain ⟨⟨i, hiA, hi⟩, ⟨i', hi'A, hi'⟩⟩ := hj
  refine ⟨i, i', hiA, hi'A, ?_⟩
  have hne : i.val ≠ i'.val := fun h => hi'A (Fin.ext h ▸ hiA)
  have hv := adj_val (A := A) hi
  have hv' := adj_val (A := A) hi'
  omega

/-- the boundary bonds inject into the boundaries of `A` -/
lemma card_shared_le (hn : 1 ≤ n) (A : Finset (Fin n)) :
    Fintype.card {j : Fin (n + 1) // PA A j ∧ PB A j} ≤ boundaryCount A := by
  rw [Fintype.card_subtype]
  unfold boundaryCount
  apply Finset.card_le_card_of_injOn
    (fun j : Fin (n + 1) => (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n))
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    obtain ⟨i, i', hiA, hi'A, hc⟩ := shared_cases hj
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by omega, ?_⟩
      have e1 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have e2 : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = i' := Fin.ext (by simp; omega)
      simp only [e1, e2]
      tauto
    · refine ⟨by omega, ?_⟩
      have e1 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n) = i' := Fin.ext (by simp; omega)
      have e2 : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      simp only [e1, e2]
      tauto
  · intro j hj j' hj' hjj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    obtain ⟨i, i', _, _, hc⟩ := shared_cases hj
    obtain ⟨k, k', _, _, hc'⟩ := shared_cases hj'
    have h1 : 1 ≤ j.val := by omega
    have h2 : 1 ≤ j'.val := by omega
    have := congrArg Fin.val hjj
    simp only at this
    exact Fin.ext (by omega)

lemma bondSize_pos (hχ : 1 ≤ χ) (j : ℕ) : 0 < bondSize n χ j := by
  unfold bondSize; split_ifs <;> omega

lemma bondSize_le (hχ : 1 ≤ χ) (j : ℕ) : bondSize n χ j ≤ χ := by
  unfold bondSize; split_ifs <;> omega

lemma schmidt_rank_le (hn : 1 ≤ n) (hχ : 1 ≤ χ) (ψ : UnitVector (Config n))
    (hψ : IsQubitMPS χ ψ) (A : Finset (Fin n)) :
    ThermalMPSChain.schmidtRank A ψ.val ≤ χ ^ boundaryCount A := by
  obtain ⟨T, hT⟩ := hψ
  -- the two halves of the contraction
  set FA : (A → Fin 2) → ((j : Fin (n + 1)) → Fin (bondSize n χ j.val)) → ℂ :=
    fun a β => ∏ i : A, T.tensor i.1 (a i) (β i.1.castSucc) (β i.1.succ) with hFA
  set FB : ((Aᶜ : Finset (Fin n)) → Fin 2) →
      ((j : Fin (n + 1)) → Fin (bondSize n χ j.val)) → ℂ :=
    fun b β => ∏ i : (Aᶜ : Finset (Fin n)), T.tensor i.1 (b i) (β i.1.castSucc) (β i.1.succ)
      with hFB
  have hsplit : ∀ (a : A → Fin 2) (b : (Aᶜ : Finset (Fin n)) → Fin 2)
      (β : (j : Fin (n + 1)) → Fin (bondSize n χ j.val)),
      ∏ i : Fin n, T.tensor i (mergeConfig A a b i) (β i.castSucc) (β i.succ) = FA a β * FB b β := by
    intro a b β
    rw [← Finset.prod_mul_prod_compl A]
    simp only [hFA, hFB]
    congr 1
    · rw [← Finset.prod_coe_sort A]
      apply Finset.prod_congr rfl
      intro i _
      simp [mergeConfig, i.2]
    · rw [← Finset.prod_coe_sort Aᶜ]
      apply Finset.prod_congr rfl
      intro i _
      have : i.1 ∉ A := Finset.mem_compl.mp i.2
      simp [mergeConfig, this]
  have hF : ∀ a β β', (∀ j, PA A j → β j = β' j) → FA a β = FA a β' := by
    intro a β β' h
    simp only [hFA]
    apply Finset.prod_congr rfl
    intro i _
    rw [h i.1.castSucc ⟨i.1, i.2, Or.inl rfl⟩, h i.1.succ ⟨i.1, i.2, Or.inr rfl⟩]
  have hG : ∀ b β β', (∀ j, PB A j → β j = β' j) → FB b β = FB b β' := by
    intro b β β' h
    simp only [hFB]
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.1 ∉ A := Finset.mem_compl.mp i.2
    rw [h i.1.castSucc ⟨i.1, hi, Or.inl rfl⟩, h i.1.succ ⟨i.1, hi, Or.inr rfl⟩]
  set d : (j : Fin (n + 1)) → Fin (bondSize n χ j.val) := fun j => ⟨0, bondSize_pos hχ _⟩ with hd
  set U : Matrix (A → Fin 2)
      ((j : {j : Fin (n + 1) // PA A j ∧ PB A j}) → Fin (bondSize n χ j.1.val)) ℂ :=
    fun a γ => ∑ β : (j : Fin (n + 1)) → Fin (bondSize n χ j.val),
      (if (∀ j (h : PA A j ∧ PB A j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PA A j → β j = d j)
        then FA a β else 0) with hU
  set V : Matrix ((Aᶜ : Finset (Fin n)) → Fin 2)
      ((j : {j : Fin (n + 1) // PA A j ∧ PB A j}) → Fin (bondSize n χ j.1.val)) ℂ :=
    fun b γ => ∑ β : (j : Fin (n + 1)) → Fin (bondSize n χ j.val),
      (if (∀ j (h : PA A j ∧ PB A j), β j = γ ⟨j, h⟩) ∧ (∀ j, ¬ PB A j → β j = d j)
        then FB b β else 0) with hV
  set M : Matrix (A → Fin 2) ((Aᶜ : Finset (Fin n)) → Fin 2) ℂ :=
    fun a b => ψ.val (mergeConfig A a b) with hM
  have hMUV : M = U * Vᵀ := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    show ψ.val (mergeConfig A a b) = _
    rw [hT, mpsAmplitude]
    simp only [hsplit]
    convert sum_factor (PA A) (PB A) (hcov hn A) d (FA a) (FB b) (hF a) (hG b)
  have hred : reducedState A ψ.val = M * Mᴴ := by
    ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rfl
  unfold ThermalMPSChain.schmidtRank
  rw [hred]
  calc (M * Mᴴ).rank ≤ M.rank := Matrix.rank_mul_le_left _ _
    _ = (U * Vᵀ).rank := by rw [hMUV]
    _ ≤ U.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card ((j : {j : Fin (n + 1) // PA A j ∧ PB A j}) → Fin (bondSize n χ j.1.val)) :=
        Matrix.rank_le_card_width _
    _ ≤ χ ^ Fintype.card {j : Fin (n + 1) // PA A j ∧ PB A j} := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        calc ∏ j : {j : Fin (n + 1) // PA A j ∧ PB A j}, bondSize n χ j.1.val
            ≤ ∏ _j : {j : Fin (n + 1) // PA A j ∧ PB A j}, χ :=
              Finset.prod_le_prod (fun j _ => Nat.zero_le _) (fun j _ => bondSize_le hχ _)
          _ = χ ^ Fintype.card {j : Fin (n + 1) // PA A j ∧ PB A j} := by
              rw [Finset.prod_const, Finset.card_univ]
    _ ≤ χ ^ boundaryCount A := Nat.pow_le_pow_right hχ (card_shared_le hn A)

end mps

lemma prefix_boundary_le (n ℓ : ℕ) : boundaryCount (prefixFinset n ℓ) ≤ 1 := by
  unfold boundaryCount
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixFinset] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  apply Fin.ext
  have h1 : a.val + 1 = ℓ := by
    by_contra h
    apply ha2
    constructor
    · intro h'; omega
    · intro h'; omega
  have h2 : b.val + 1 = ℓ := by
    by_contra h
    apply hb2
    constructor
    · intro h'; omega
    · intro h'; omega
  omega

end O57Aux

/-- **Observation 5.7.** arXiv:2602.13386v2, Observation 5.7, p. 14.

Let `ρ = ∑_i p_i |ψ_i⟩⟨ψ_i|` be a mixture (`p_i ≥ 0`, `∑_i p_i = 1`, finitely many terms) of
matrix product states `ψ_i` on `n ≥ 1` qubits of bond dimension at most `χ ≥ 1`. Then
(i) for every contiguous bipartition `A = {1, …, ℓ}`, `B = {ℓ+1, …, n}`, `SN(ρ) ≤ χ`; and
(ii) for an arbitrary bipartition `A : [n] ∖ A`, `SN(ρ) ≤ χ^M`, where `M` is the number of
boundaries generated by the bipartition (the number of `j ∈ {1, …, n-1}` with exactly one of
`j, j+1` in `A`). -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (χ : ℕ) (hχ : 1 ≤ χ) (N : ℕ) (p : Fin N → ℝ)
    (ψ : Fin N → QuantumFunctionalEstimation.Master.Supplement.UnitVector (Config n))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hmps : ∀ i, IsQubitMPS χ (ψ i)) :
    (∀ ℓ ≤ n, SchmidtNumberLE (prefixFinset n ℓ) (∑ i, (p i : ℂ) • ketbra (ψ i).val) χ) ∧
    (∀ A : Finset (Fin n),
      SchmidtNumberLE A (∑ i, (p i : ℂ) • ketbra (ψ i).val) (χ ^ boundaryCount A)) := by
  have hrank : ∀ (A : Finset (Fin n)) (i : Fin N),
      ThermalMPSChain.schmidtRank A (ψ i).val ≤ χ ^ boundaryCount A :=
    fun A i => O57Aux.schmidt_rank_le hn hχ (ψ i) (hmps i) A
  refine ⟨fun ℓ _ => ⟨N, p, fun i => (ψ i).val, hp, fun i => (ψ i).2, rfl, fun i => ?_⟩,
    fun A => ⟨N, p, fun i => (ψ i).val, hp, fun i => (ψ i).2, rfl, fun i => hrank A i⟩⟩
  calc ThermalMPSChain.schmidtRank (prefixFinset n ℓ) (ψ i).val
      ≤ χ ^ boundaryCount (prefixFinset n ℓ) := hrank _ i
    _ ≤ χ ^ 1 := Nat.pow_le_pow_right hχ (O57Aux.prefix_boundary_le n ℓ)
    _ = χ := pow_one χ
