-- Prove2me | solution 1 for LinTimeQEC.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:11.944724+00:00
-- url     : https://prove2.me/submissions/bc51795e-d8e8-4866-8a07-98cffa84aba5

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

open LinTimeQEC

namespace L53

variable {n m : ℕ} (G : ZGraph n m)

/-- number of neighbours of `ℓ ∈ L2` in `S1 ∪ S2`. -/
def cnt (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) : ℕ :=
  (S1.filter (fun j => G.b j ℓ = true)).card + (S2.filter (fun r => G.d ℓ r = true)).card

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sum_cnt (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    ∑ ℓ, cnt G S1 S2 ℓ = Δ1 * S1.card + Δ2 * S2.card := by
  obtain ⟨-, -, h1, -, -, h6⟩ := hdeg
  unfold cnt
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j ∈ S1, ∑ ℓ, (if G.b j ℓ = true then 1 else 0) = Δ1 := by
      intro j _
      rw [← Finset.card_filter]; exact h1 j
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ r ∈ S2, ∑ ℓ, (if G.d ℓ r = true then 1 else 0) = Δ2 := by
      intro r _
      rw [← Finset.card_filter]; exact h6 r
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma mem_nbr (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) :
    ℓ ∈ G.nbrL2 S1 S2 ↔ 0 < cnt G S1 S2 ℓ := by
  unfold ZGraph.nbrL2 cnt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨r, hr, hd⟩)
    · have : 0 < (S1.filter (fun j => G.b j ℓ = true)).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hb⟩⟩
      omega
    · have : 0 < (S2.filter (fun r => G.d ℓ r = true)).card :=
        Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hd⟩⟩
      omega
  · intro h
    by_cases h1 : 0 < (S1.filter (fun j => G.b j ℓ = true)).card
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 h1
      rw [Finset.mem_filter] at hj
      exact Or.inl ⟨j, hj.1, hj.2⟩
    · have h2 : 0 < (S2.filter (fun r => G.d ℓ r = true)).card := by omega
      obtain ⟨r, hr⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hr
      exact Or.inr ⟨r, hr.1, hr.2⟩

/-- `|N(S)| + #{ℓ : cnt ≥ 2} ≤ Σ cnt`. -/
lemma nbr_two_le (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    (G.nbrL2 S1 S2).card + (Finset.univ.filter (fun ℓ => 2 ≤ cnt G S1 S2 ℓ)).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega

/-- `2|N(S)| ≤ Σ cnt + #{ℓ : cnt = 1}`. -/
lemma nbr_unique (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    2 * (G.nbrL2 S1 S2).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ + (Finset.univ.filter (fun ℓ => cnt G S1 S2 ℓ = 1)).card := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega


lemma ind_mul (b : Bool) (x : ZMod 2) :
    bitOf b * x = if (b = true ∧ x ≠ 0) then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> cases b <;> simp [bitOf, h]

lemma ind_self (x : ZMod 2) : x = if x ≠ 0 then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> simp [h]

lemma sigma_eq (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m) :
    G.sigmaZ Xx Xq Xz ℓ =
      ((cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ +
        (if Xz ℓ ≠ 0 then 1 else 0) : ℕ) : ZMod 2) := by
  unfold ZGraph.sigmaZ cnt
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ZGraph.D, ZGraph.B, ind_mul]
  rw [Finset.filter_filter, Finset.filter_filter]
  push_cast
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  have e1 : ∀ r, (if G.d ℓ r = true ∧ Xx r ≠ 0 then (1 : ZMod 2) else 0) =
      if Xx r ≠ 0 ∧ G.d ℓ r = true then 1 else 0 := by
    intro r; simp only [and_comm]
  have e2 : ∀ j, (if G.b j ℓ = true ∧ Xq j ≠ 0 then (1 : ZMod 2) else 0) =
      if Xq j ≠ 0 ∧ G.b j ℓ = true then 1 else 0 := by
    intro j; simp only [and_comm]
  simp only [e1, e2]
  conv_lhs => rw [ind_self (Xz ℓ)]
  split_ifs <;> simp <;> ring

lemma sig_one (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 1) :
    Xz ℓ ≠ 0 ∨ 0 < cnt G (Finset.univ.filter fun j => Xq j ≠ 0)
      (Finset.univ.filter fun r => Xx r ≠ 0) ℓ := by
  by_contra hc
  push_neg at hc
  rw [sigma_eq] at h
  rw [if_neg (by simpa using hc.1), Nat.le_zero.1 hc.2] at h
  simp at h

lemma sig_zero_even (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 0) (hT : Xz ℓ = 0) :
    Even (cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ) := by
  rw [sigma_eq, if_neg (by simpa using hT), add_zero] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

lemma split_card {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (w : α → ZMod 2) :
    (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1).card = (Finset.univ.filter P).card := by
  have e0 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0) =
      (Finset.univ.filter P).filter (fun ℓ => w ℓ = 0) := by
    ext ℓ; simp
  have e1 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1) =
      (Finset.univ.filter P).filter (fun ℓ => ¬ (w ℓ = 0)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; decide⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (zmod2_cases (w ℓ)).resolve_left h2⟩
  rw [e0, e1, Finset.card_filter_add_card_filter_not]

lemma tot1 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (j : Fin n) :
    (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 1).card = Δ1 := by
  obtain ⟨-, -, h1, -, -, -⟩ := hdeg
  rw [split_card (fun ℓ => G.b j ℓ = true) w, h1 j]

lemma tot2 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (r : Fin m) :
    (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 1).card = Δ2 := by
  obtain ⟨-, -, -, -, -, h6⟩ := hdeg
  rw [split_card (fun ℓ => G.d ℓ r = true) w, h6 r]


lemma dc {α β : Type} [Fintype α] [Fintype β] (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (B.filter (fun b => R a b)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

instance decQ1 (w : Fin m → ZMod 2) (j : Fin n) : Decidable (G.qualR1 w j) := by
  unfold ZGraph.qualR1; infer_instance

instance decQ2 (w : Fin m → ZMod 2) (r : Fin m) : Decidable (G.qualR2 w r) := by
  unfold ZGraph.qualR2; infer_instance

set_option maxHeartbeats 4000000 in
/-- The key counting inequality of the proof of Lemma 5.3. -/
lemma key53 (Δ1 Δ2 : ℕ) (η1 η2 ε1 ε2 : ℝ) (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2)
    (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hS1 : (((Finset.univ.filter fun j => Xq j ≠ 0) ∪
      (Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j)).card : ℝ) ≤ η1 * n)
    (hS2 : (((Finset.univ.filter fun r => Xx r ≠ 0) ∪
      (Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r)).card : ℝ) ≤ η2 * m) :
    let σ := G.sigmaZ Xx Xq Xz
    let v1 : ℝ := (Finset.univ.filter fun j => Xq j ≠ 0).card
    let v2 : ℝ := (Finset.univ.filter fun r => Xx r ≠ 0).card
    let t : ℝ := (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card
    let c1 : ℝ := (Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 σ j).card
    let c2 : ℝ := (Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 σ r).card
    let f1 : ℝ := (Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ G.qualR1 σ j).card
    let f2 : ℝ := (Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ G.qualR2 σ r).card
    Δ1 * c1 + Δ2 * c2 + Δ1 * f1 + Δ2 * f2 - 2 * (ε1 * Δ1 * c1) - 2 * (ε2 * Δ2 * c2)
      - 4 * (ε1 * Δ1 * f1) - 4 * (ε2 * Δ2 * f2) ≤
      2 * (ε1 * Δ1 * v1) + 2 * (ε2 * Δ2 * v2) + 4 * t := by
  intro σ v1 v2 t c1 c2 f1 f2
  set V1 := Finset.univ.filter fun j => Xq j ≠ 0 with hV1
  set V2 := Finset.univ.filter fun r => Xx r ≠ 0 with hV2
  set T := Finset.univ.filter fun ℓ => Xz ℓ ≠ 0 with hT
  set C1 := Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 σ j with hC1
  set C2 := Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 σ r with hC2
  set F1 := Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ G.qualR1 σ j with hF1
  set F2 := Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ G.qualR2 σ r with hF2
  have hdeg := G.degrees
  have hexp := G.expands.2
  -- notation for the neighbour counts
  set z1 : Fin n → ℕ := fun c => (Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0).card
    with hz1
  set o1 : Fin n → ℕ := fun c => (Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 1).card
    with ho1
  set z2 : Fin m → ℕ := fun c => (Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0).card
    with hz2
  set o2 : Fin m → ℕ := fun c => (Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 1).card
    with ho2
  have hzo1 : ∀ c, z1 c + o1 c = Δ1 := fun c => tot1 G.toZGraph Δ1 Δ2 hdeg σ c
  have hzo2 : ∀ c, z2 c + o2 c = Δ2 := fun c => tot2 G.toZGraph Δ1 Δ2 hdeg σ c
  -- disjointness / cardinalities
  have hdisj1 : Disjoint V1 C1 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have hdisj2 : Disjoint V2 C2 := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h1 h2.1
  have hcardS1 : (V1 ∪ C1).card = V1.card + C1.card := Finset.card_union_of_disjoint hdisj1
  have hcardS2 : (V2 ∪ C2).card = V2.card + C2.card := Finset.card_union_of_disjoint hdisj2
  have hF1V : F1 ⊆ V1 := by
    intro j hj; simp only [hF1, hV1, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hF2V : F2 ⊆ V2 := by
    intro j hj; simp only [hF2, hV2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  -- (A) expansion on S = (V1 ∪ C1, V2 ∪ C2)
  have hA := hexp (V1 ∪ C1) (V2 ∪ C2) hS1 hS2
  rw [hcardS1, hcardS2] at hA
  push_cast at hA
  -- (I) expansion on F
  have hF1s : (F1.card : ℝ) ≤ η1 * n := by
    have : F1.card ≤ (V1 ∪ C1).card :=
      Finset.card_le_card (hF1V.trans Finset.subset_union_left)
    have : (F1.card : ℝ) ≤ (V1 ∪ C1).card := by exact_mod_cast this
    linarith
  have hF2s : (F2.card : ℝ) ≤ η2 * m := by
    have : F2.card ≤ (V2 ∪ C2).card :=
      Finset.card_le_card (hF2V.trans Finset.subset_union_left)
    have : (F2.card : ℝ) ≤ (V2 ∪ C2).card := by exact_mod_cast this
    linarith
  have hI := hexp F1 F2 hF1s hF2s
  -- (B) neighbourhood of S
  have hB : (G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card ≤ (G.nbrL2 V1 V2).card + T.card +
      ∑ c ∈ C1, z1 c + ∑ c ∈ C2, z2 c := by
    have hsub : G.nbrL2 (V1 ∪ C1) (V2 ∪ C2) ⊆ G.nbrL2 V1 V2 ∪ T ∪
        (C1.biUnion fun c => Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0) ∪
        (C2.biUnion fun c => Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0) := by
      intro ℓ hℓ
      have hσ1 : σ ℓ = 1 → ℓ ∈ G.nbrL2 V1 V2 ∨ ℓ ∈ T := by
        intro h1
        rcases sig_one G.toZGraph Xq Xx Xz ℓ h1 with h | h
        · right; simp [hT, h]
        · left; rw [mem_nbr]; exact h
      simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hℓ
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hℓ with ⟨j, hj, hb⟩ | ⟨r, hr, hd⟩
      · rcases hj with hj | hj
        · left; left; left
          simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨j, hj, hb⟩
        · rcases zmod2_cases (σ ℓ) with h0 | h1
          · left; right; exact ⟨j, hj, hb, h0⟩
          · rcases hσ1 h1 with h | h
            · left; left; left; exact h
            · left; left; right; exact h
      · rcases hr with hr | hr
        · left; left; left
          simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨r, hr, hd⟩
        · rcases zmod2_cases (σ ℓ) with h0 | h1
          · right; exact ⟨r, hr, hd, h0⟩
          · rcases hσ1 h1 with h | h
            · left; left; left; exact h
            · left; left; right; exact h
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _).trans ?_
    have e1 : (C1.biUnion fun c => Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0).card
        ≤ ∑ c ∈ C1, z1 c := Finset.card_biUnion_le
    have e2 : (C2.biUnion fun c => Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0).card
        ≤ ∑ c ∈ C2, z2 c := Finset.card_biUnion_le
    omega
  have hB1 : 2 * ∑ c ∈ C1, z1 c ≤ Δ1 * C1.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR1 at hq
    have := hzo1 c
    simp only [hz1, ho1] at this ⊢
    omega
  have hB2 : 2 * ∑ c ∈ C2, z2 c ≤ Δ2 * C2.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR2 at hq
    have := hzo2 c
    simp only [hz2, ho2] at this ⊢
    omega
  -- (C)
  have hC := nbr_two_le G.toZGraph V1 V2
  rw [sum_cnt G.toZGraph Δ1 Δ2 hdeg] at hC
  -- (D)
  have hD : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card ≤
      (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card := by
    apply Finset.card_le_card
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    have hle : cnt G.toZGraph F1 F2 ℓ ≤ cnt G.toZGraph V1 V2 ℓ := by
      unfold cnt
      have a1 := Finset.card_le_card (Finset.filter_subset_filter (fun j => G.b j ℓ = true) hF1V)
      have a2 := Finset.card_le_card (Finset.filter_subset_filter (fun r => G.d ℓ r = true) hF2V)
      omega
    have hev : Even (cnt G.toZGraph V1 V2 ℓ) := sig_zero_even G.toZGraph Xq Xx Xz ℓ hℓ.2.1 hℓ.2.2
    obtain ⟨k, hk⟩ := hev
    have h1 : cnt G.toZGraph F1 F2 ℓ = 1 := hℓ.1
    omega
  -- (E)
  have hE : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card +
        T.card := by
    have hsub : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0) ⊆
        (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0) ∪ T := by
      intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hT] at hℓ ⊢
      by_cases h : Xz ℓ = 0
      · left; exact ⟨hℓ.1, hℓ.2, h⟩
      · right; exact h
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- (F)
  have hF : ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card +
        ∑ ℓ, cnt G.toZGraph F1 F2 ℓ := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ℓ _
    split_ifs <;> simp_all <;> omega
  -- (G)
  have hG : Δ1 * F1.card + Δ2 * F2.card ≤
      2 * ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) := by
    have hsplit : ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) =
        ∑ c ∈ F1, z1 c + ∑ c ∈ F2, z2 c := by
      have h1 := dc F1 (Finset.univ.filter fun ℓ => σ ℓ = 0) (fun j ℓ => G.b j ℓ = true)
      have h2 := dc F2 (Finset.univ.filter fun ℓ => σ ℓ = 0) (fun r ℓ => G.d ℓ r = true)
      have e1 : ∀ c, ((Finset.univ.filter fun ℓ => σ ℓ = 0).filter fun ℓ => G.b c ℓ = true).card
          = z1 c := by
        intro c; simp only [hz1, Finset.filter_filter]; congr 1; ext ℓ; simp [and_comm]
      have e2 : ∀ c, ((Finset.univ.filter fun ℓ => σ ℓ = 0).filter fun ℓ => G.d ℓ c = true).card
          = z2 c := by
        intro c; simp only [hz2, Finset.filter_filter]; congr 1; ext ℓ; simp [and_comm]
      simp only [e1, e2] at h1 h2
      rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ℓ _
      unfold cnt
      split_ifs <;> rfl
    rw [hsplit, mul_add, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro c hc
      simp only [hF1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hq := hc.2
      unfold ZGraph.qualR1 at hq
      have := hzo1 c
      simp only [hz1, ho1] at this ⊢
      omega
    · apply Finset.sum_le_sum
      intro c hc
      simp only [hF2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hq := hc.2
      unfold ZGraph.qualR2 at hq
      have := hzo2 c
      simp only [hz2, ho2] at this ⊢
      omega
  -- (H)
  have hH := nbr_unique G.toZGraph F1 F2
  rw [sum_cnt G.toZGraph Δ1 Δ2 hdeg] at hH hF
  -- cast everything to ℝ and combine
  have rB : ((G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card : ℝ) ≤ (G.nbrL2 V1 V2).card + T.card +
      (∑ c ∈ C1, z1 c : ℕ) + (∑ c ∈ C2, z2 c : ℕ) := by exact_mod_cast hB
  have rB1 : 2 * ((∑ c ∈ C1, z1 c : ℕ) : ℝ) ≤ Δ1 * C1.card := by exact_mod_cast hB1
  have rB2 : 2 * ((∑ c ∈ C2, z2 c : ℕ) : ℝ) ≤ Δ2 * C2.card := by exact_mod_cast hB2
  have rC : ((G.nbrL2 V1 V2).card : ℝ) +
      (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card ≤
      Δ1 * V1.card + Δ2 * V2.card := by exact_mod_cast hC
  have rD : ((Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card
      : ℝ) ≤ (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card := by
    exact_mod_cast hD
  have rE : ((Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card : ℝ) ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card +
        T.card := by exact_mod_cast hE
  have rF : ((∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) : ℕ) : ℝ) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card +
        (Δ1 * F1.card + Δ2 * F2.card) := by exact_mod_cast hF
  have rG : (Δ1 : ℝ) * F1.card + Δ2 * F2.card ≤
      2 * ((∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) : ℕ) : ℝ) := by
    exact_mod_cast hG
  have rH : 2 * ((G.nbrL2 F1 F2).card : ℝ) ≤ (Δ1 * F1.card + Δ2 * F2.card) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card := by exact_mod_cast hH
  have hv1 : v1 = V1.card := rfl
  have hv2 : v2 = V2.card := rfl
  have ht : t = T.card := rfl
  have hc1 : c1 = C1.card := rfl
  have hc2 : c2 = C2.card := rfl
  have hf1 : f1 = F1.card := rfl
  have hf2 : f2 = F2.card := rfl
  rw [hv1, hv2, ht, hc1, hc2, hf1, hf2]
  have hAe : ((G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card : ℝ) ≥
      Δ1 * V1.card + Δ1 * C1.card - ε1 * Δ1 * V1.card - ε1 * Δ1 * C1.card +
      (Δ2 * V2.card + Δ2 * C2.card - ε2 * Δ2 * V2.card - ε2 * Δ2 * C2.card) := by
    have := hA; ring_nf at this ⊢; linarith
  have hIe : ((G.nbrL2 F1 F2).card : ℝ) ≥
      Δ1 * F1.card - ε1 * Δ1 * F1.card + (Δ2 * F2.card - ε2 * Δ2 * F2.card) := by
    have := hI; ring_nf at this ⊢; linarith
  linarith [hAe, hIe, rB, rB1, rB2, rC, rD, rE, rF, rG, rH]


lemma U_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card ≤
      Δ1 * (Finset.univ.filter fun j => Xq j ≠ 0).card +
        Δ2 * (Finset.univ.filter fun r => Xx r ≠ 0).card +
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card := by
  have hsub : (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1) ⊆
      G.nbrL2 (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ∪
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    rcases sig_one G Xq Xx Xz ℓ hℓ with h | h
    · simp [h]
    · rw [Finset.mem_union, mem_nbr]; left; exact h
  have h2 := nbr_two_le G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0)
  rw [sum_cnt G Δ1 Δ2 hdeg] at h2
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma C1_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    (Δ1 : ℝ) * (Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j).card ≤
      2 * ((Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card * ((n : ℝ) / m * Δ1)) := by
  set σ := G.sigmaZ Xx Xq Xz with hσ
  set U := Finset.univ.filter fun ℓ => σ ℓ = 1 with hU
  set C1 := Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 σ j with hC1
  have hdeg4 := hdeg.2.2.2.1
  -- each c ∈ C1 has more than Δ1/2 neighbours in U
  have h1 : Δ1 * C1.card ≤ 2 * ∑ c ∈ C1, (U.filter fun ℓ => G.b c ℓ = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR1 at hq
    have ht := tot1 G Δ1 Δ2 hdeg σ c
    have e : (U.filter fun ℓ => G.b c ℓ = true) =
        Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 1 := by
      ext ℓ; simp [hU, and_comm]
    rw [e]
    omega
  have h2 : ∑ c ∈ C1, (U.filter fun ℓ => G.b c ℓ = true).card ≤
      ∑ c : Fin n, (U.filter fun ℓ => G.b c ℓ = true).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ c : Fin n, (U.filter fun ℓ => G.b c ℓ = true).card =
      ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.b c ℓ = true).card :=
    dc Finset.univ U (fun c ℓ => G.b c ℓ = true)
  have h4 : ∑ ℓ ∈ U, ((Finset.univ.filter fun c => G.b c ℓ = true).card : ℝ) =
      U.card * ((n : ℝ) / m * Δ1) := by
    rw [Finset.sum_congr rfl (fun ℓ _ => hdeg4 ℓ), Finset.sum_const, nsmul_eq_mul]
  have h5 : ((Δ1 * C1.card : ℕ) : ℝ) ≤ 2 * ((∑ ℓ ∈ U, (Finset.univ.filter fun c => G.b c ℓ = true).card : ℕ) : ℝ) := by
    exact_mod_cast (h1.trans (Nat.mul_le_mul_left 2 (h2.trans h3.le)))
  push_cast at h5
  rw [h4] at h5
  exact h5

lemma C2_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    Δ2 * (Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r).card ≤
      2 * ((Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card * Δ2) := by
  set σ := G.sigmaZ Xx Xq Xz with hσ
  set U := Finset.univ.filter fun ℓ => σ ℓ = 1 with hU
  set C2 := Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 σ r with hC2
  have hdeg5 := hdeg.2.2.2.2.1
  have h1 : Δ2 * C2.card ≤ 2 * ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR2 at hq
    have ht := tot2 G Δ1 Δ2 hdeg σ c
    have e : (U.filter fun ℓ => G.d ℓ c = true) =
        Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 1 := by
      ext ℓ; simp [hU, and_comm]
    rw [e]
    omega
  have h2 : ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card ≤
      ∑ c : Fin m, (U.filter fun ℓ => G.d ℓ c = true).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ c : Fin m, (U.filter fun ℓ => G.d ℓ c = true).card =
      ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.d ℓ c = true).card :=
    dc Finset.univ U (fun c ℓ => G.d ℓ c = true)
  have h4 : ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.d ℓ c = true).card = U.card * Δ2 := by
    rw [Finset.sum_congr rfl (fun ℓ _ => hdeg5 ℓ), Finset.sum_const, smul_eq_mul]
  calc Δ2 * C2.card ≤ 2 * ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card := h1
    _ ≤ 2 * (U.card * Δ2) := by rw [← h4, ← h3]; exact Nat.mul_le_mul_left 2 h2


lemma wt_add_le {k : ℕ} (u v : Fin k → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hc
  push_neg at hc
  apply hi
  rw [hc.1, hc.2, add_zero]

lemma wt_resid {k : ℕ} (x : Fin k → ZMod 2) (P : Fin k → Prop) [DecidablePred P]
    (y : Fin k → ZMod 2) (hy : ∀ j, y j = if P j then 1 else 0) :
    wt (x + y) = (Finset.univ.filter fun j => x j = 0 ∧ P j).card +
      (Finset.univ.filter fun j => x j ≠ 0 ∧ ¬ P j).card := by
  unfold wt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply, hy]
    rcases zmod2_cases (x j) with h | h <;> by_cases hp : P j <;> simp [h, hp] <;> decide
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h2.1 h1.1

lemma wt_mulVec (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) :
    (wt (G.A.transpose.mulVec w) : ℝ) ≤ ((n : ℝ) / m * Δ1) * wt w := by
  have hdeg2 := hdeg.2.1
  unfold wt
  have hsub : (Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0) ⊆
      (Finset.univ.filter fun r => w r ≠ 0).biUnion
        (fun r => Finset.univ.filter fun i => G.a i r = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi ⊢
    by_contra hc
    push_neg at hc
    apply hi
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ZGraph.A]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hw : w r = 0
    · rw [hw, mul_zero]
    · have := hc r hw
      simp [bitOf, this]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
      (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) =
      (Finset.univ.filter fun r => w r ≠ 0).card * ((n : ℝ) / m * Δ1) := by
    push_cast
    rw [Finset.sum_congr rfl (fun r _ => hdeg2 r), Finset.sum_const, nsmul_eq_mul]
  have h3 : ((Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0).card : ℝ) ≤
      ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
        (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) := by exact_mod_cast h1
  rw [h2] at h3
  linarith

lemma wt_pos {k : ℕ} (x : Fin k → ZMod 2) (hx : x ≠ 0) : 1 ≤ wt x := by
  unfold wt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

end L53


lemma aux_hc1 (D1 c1 u ρ : ℝ) (hD1 : 0 < D1) (h : D1 * c1 ≤ 2 * (u * (ρ * D1))) :
    c1 ≤ 2 * u * ρ := by
  have h' : D1 * c1 ≤ D1 * (2 * u * ρ) := by linarith [show 2 * (u * (ρ * D1)) = D1 * (2 * u * ρ) by ring]
  exact le_of_mul_le_mul_left h' hD1

lemma aux_u (u A B t a b η m : ℝ) (hU : u ≤ A + B + t) (h1 : A ≤ a * m) (h2 : B ≤ b * m)
    (ha : a ≤ η / 12) (hb : b ≤ η / 12) (ht : t ≤ η / 12 * m) (hm : 0 ≤ m) : u ≤ η / 4 * m := by
  nlinarith

lemma aux_S1 (v1 c1 u ρ η η1 m n : ℝ) (hn : n = ρ * m) (hρ : 0 ≤ ρ) (hm : 0 ≤ m)
    (h1 : v1 ≤ η1 / 2 * n) (hc : c1 ≤ 2 * u * ρ) (hu : u ≤ η / 4 * m) (hη : η ≤ η1) :
    v1 + c1 ≤ η1 * n := by
  subst hn
  have h2 : u * ρ ≤ η / 4 * m * ρ := mul_le_mul_of_nonneg_right hu hρ
  have h3 : η * (ρ * m) ≤ η1 * (ρ * m) := mul_le_mul_of_nonneg_right hη (mul_nonneg hρ hm)
  nlinarith

lemma aux_S2 (v2 c2 u η η2 m : ℝ) (hm : 0 ≤ m) (h1 : v2 ≤ η2 / 2 * m) (hc : c2 ≤ 2 * u)
    (hu : u ≤ η / 4 * m) (hη : η ≤ η2) : v2 + c2 ≤ η2 * m := by
  have h3 : η * m ≤ η2 * m := mul_le_mul_of_nonneg_right hη hm
  nlinarith

open L53 in
set_option maxHeartbeats 4000000 in
theorem solution53 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2),
        ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) →
        (wt Xq : ℝ) ≤ α * n → (wt Xx : ℝ) ≤ β * m → (wt Xz : ℝ) ≤ γ * m →
        (wt (Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.1) : ℝ) <
            32 / Δ1 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (Xx + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).1) : ℝ) <
            32 / Δ2 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (G.toZGraph.xRes Xx Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.2) : ℝ) <
            32 * ((n : ℝ) / m * (Δ1 / Δ2) + 1 / Δ1) * max (wt Xq : ℝ) (wt Xx + wt Xz) := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  set η := min η1 η2 with hη
  have hηpos : 0 < η := lt_min hη1 hη2
  have hηle1 : η ≤ η1 := min_le_left _ _
  have hηle2 : η ≤ η2 := min_le_right _ _
  have habs : 0 < |ρ| + 1 := by positivity
  refine ⟨min (η1 / 2) (η / (12 * Δ1 * (|ρ| + 1))), min (η2 / 2) (η / (12 * Δ2)), η / 12,
    lt_min (by linarith) (by positivity), lt_min (by linarith) (by positivity), by positivity, ?_⟩
  intro n m hnm G Xq Xx Xz hne hq hx hz
  set α := min (η1 / 2) (η / (12 * Δ1 * (|ρ| + 1))) with hα
  set β := min (η2 / 2) (η / (12 * Δ2)) with hβ
  have hα1 : α ≤ η1 / 2 := min_le_left _ _
  have hα2 : α ≤ η / (12 * Δ1 * (|ρ| + 1)) := min_le_right _ _
  have hβ1 : β ≤ η2 / 2 := min_le_left _ _
  have hβ2 : β ≤ η / (12 * Δ2) := min_le_right _ _
  have hα0 : 0 < α := lt_min (by linarith) (by positivity)
  have hβ0 : 0 < β := lt_min (by linarith) (by positivity)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hn : n = 0 := by
      have : (n : ℝ) = 0 := by simpa using hnm
      exact_mod_cast this
    subst hn
    exfalso; apply hne
    exact ⟨funext (fun i => i.elim0), funext (fun i => i.elim0), funext (fun i => i.elim0)⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ : (n : ℝ) / m = ρ := by rw [hnm]; field_simp
  have hρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  set σ := G.toZGraph.sigmaZ Xx Xq Xz with hσ
  set v1 : ℝ := (wt Xq : ℝ) with hv1
  set v2 : ℝ := (wt Xx : ℝ) with hv2
  set t : ℝ := (wt Xz : ℝ) with ht
  have hv10 : 0 ≤ v1 := Nat.cast_nonneg _
  have hv20 : 0 ≤ v2 := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  set u : ℝ := ((Finset.univ.filter fun ℓ => σ ℓ = 1).card : ℝ) with hu
  set c1 : ℝ := ((Finset.univ.filter fun j => Xq j = 0 ∧ G.toZGraph.qualR1 σ j).card : ℝ) with hc1
  set c2 : ℝ := ((Finset.univ.filter fun r => Xx r = 0 ∧ G.toZGraph.qualR2 σ r).card : ℝ) with hc2
  set f1 : ℝ := ((Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ G.toZGraph.qualR1 σ j).card : ℝ) with hf1
  set f2 : ℝ := ((Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ G.toZGraph.qualR2 σ r).card : ℝ) with hf2
  have hc10 : 0 ≤ c1 := Nat.cast_nonneg _
  have hc20 : 0 ≤ c2 := Nat.cast_nonneg _
  have hf10 : 0 ≤ f1 := Nat.cast_nonneg _
  have hf20 : 0 ≤ f2 := Nat.cast_nonneg _
  -- crude bounds
  have hU : u ≤ Δ1 * v1 + Δ2 * v2 + t := by
    have := U_bound G.toZGraph Δ1 Δ2 G.degrees Xq Xx Xz
    have h' : ((Finset.univ.filter fun ℓ => σ ℓ = 1).card : ℝ) ≤
        Δ1 * ((Finset.univ.filter fun j => Xq j ≠ 0).card : ℝ) +
        Δ2 * ((Finset.univ.filter fun r => Xx r ≠ 0).card : ℝ) +
        ((Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card : ℝ) := by exact_mod_cast this
    exact h'
  have hC1b := C1_bound G.toZGraph Δ1 Δ2 G.degrees Xq Xx Xz
  have hC2b : (Δ2 : ℝ) * c2 ≤ 2 * (u * Δ2) := by
    have h := C2_bound G.toZGraph Δ1 Δ2 G.degrees Xq Xx Xz
    have h' : ((Δ2 * (Finset.univ.filter fun r => Xx r = 0 ∧ G.toZGraph.qualR2 σ r).card : ℕ) : ℝ) ≤
        ((2 * ((Finset.univ.filter fun ℓ => σ ℓ = 1).card * Δ2) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  rw [hρ] at hC1b
  have hc1u : c1 ≤ 2 * u * ρ := aux_hc1 Δ1 c1 u ρ hD1 hC1b
  have hc2u : c2 ≤ 2 * u := by
    have : (Δ2 : ℝ) * c2 ≤ Δ2 * (2 * u) := by linarith
    exact le_of_mul_le_mul_left this hD2
  -- the size bound on u
  have hk1 : Δ1 * α * ρ ≤ η / 12 := by
    have h1 : Δ1 * α ≤ η / (12 * (|ρ| + 1)) := by
      calc Δ1 * α ≤ Δ1 * (η / (12 * Δ1 * (|ρ| + 1))) := mul_le_mul_of_nonneg_left hα2 hD1.le
        _ = η / (12 * (|ρ| + 1)) := by field_simp
    have h2 : ρ ≤ |ρ| + 1 := by have := le_abs_self ρ; linarith
    calc Δ1 * α * ρ ≤ η / (12 * (|ρ| + 1)) * ρ := mul_le_mul_of_nonneg_right h1 hρ0
      _ ≤ η / (12 * (|ρ| + 1)) * (|ρ| + 1) := by
          apply mul_le_mul_of_nonneg_left h2; positivity
      _ = η / 12 := by field_simp
  have hk2 : Δ2 * β ≤ η / 12 := by
    calc Δ2 * β ≤ Δ2 * (η / (12 * Δ2)) := mul_le_mul_of_nonneg_left hβ2 hD2.le
      _ = η / 12 := by field_simp
  have hnρ : (n : ℝ) = ρ * m := hnm
  have huη : u ≤ η / 4 * m := by
    have h1 : Δ1 * v1 ≤ Δ1 * (α * n) := mul_le_mul_of_nonneg_left hq hD1.le
    have h2 : Δ2 * v2 ≤ Δ2 * (β * m) := mul_le_mul_of_nonneg_left hx hD2.le
    have h3 : Δ1 * (α * n) = (Δ1 * α * ρ) * m := by rw [hnρ]; ring
    have h5 : Δ2 * (β * m) = (Δ2 * β) * m := by ring
    rw [h3] at h1
    rw [h5] at h2
    exact aux_u u (Δ1 * v1) (Δ2 * v2) t (Δ1 * α * ρ) (Δ2 * β) η m hU h1 h2 hk1 hk2 hz hmR.le
  -- smallness of V ∪ C
  have hS1 : (((Finset.univ.filter fun j => Xq j ≠ 0) ∪
      (Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j)).card : ℝ) ≤ η1 * n := by
    rw [Finset.card_union_of_disjoint]
    · push_cast
      have e1 : ((Finset.univ.filter fun j => Xq j ≠ 0).card : ℝ) = v1 := rfl
      have e2 : ((Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j).card : ℝ)
          = c1 := rfl
      rw [e1, e2]
      have h1 : v1 ≤ η1 / 2 * n := le_trans hq (mul_le_mul_of_nonneg_right hα1 (by positivity))
      exact aux_S1 v1 c1 u ρ η η1 m n hnρ hρ0 hmR.le h1 hc1u huη hηle1
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have hS2 : (((Finset.univ.filter fun r => Xx r ≠ 0) ∪
      (Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r)).card : ℝ) ≤ η2 * m := by
    rw [Finset.card_union_of_disjoint]
    · push_cast
      have e1 : ((Finset.univ.filter fun r => Xx r ≠ 0).card : ℝ) = v2 := rfl
      have e2 : ((Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r).card : ℝ)
          = c2 := rfl
      rw [e1, e2]
      have h1 : v2 ≤ η2 / 2 * m := le_trans hx (mul_le_mul_of_nonneg_right hβ1 (by positivity))
      exact aux_S2 v2 c2 u η η2 m hmR.le h1 hc2u huη hηle2
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have K0 := key53 Δ1 Δ2 η1 η2 ε1 ε2 G Xq Xx Xz hS1 hS2
  have K : (Δ1 : ℝ) * c1 + Δ2 * c2 + Δ1 * f1 + Δ2 * f2 - 2 * (ε1 * Δ1 * c1) - 2 * (ε2 * Δ2 * c2)
      - 4 * (ε1 * Δ1 * f1) - 4 * (ε2 * Δ2 * f2) ≤
      2 * (ε1 * Δ1 * v1) + 2 * (ε2 * Δ2 * v2) + 4 * t := K0
  -- weights of the residuals
  have hw1 : (wt (Xq + (G.toZGraph.alg3 σ).2.1) : ℝ) = c1 + f1 := by
    rw [wt_resid Xq (fun j => G.toZGraph.qualR1 σ j) _ (by
      intro j; by_cases h : G.toZGraph.qualR1 σ j <;> simp [ZGraph.alg3, h])]
    push_cast; rfl
  have hw2 : (wt (Xx + (G.toZGraph.alg3 σ).1) : ℝ) = c2 + f2 := by
    rw [wt_resid Xx (fun r => G.toZGraph.qualR2 σ r) _ (by
      intro r; by_cases h : G.toZGraph.qualR2 σ r <;> simp [ZGraph.alg3, h])]
    push_cast; rfl
  -- the maximum
  set Mx := max v1 (v2 + t) with hMx
  have hM1 : v1 ≤ Mx := le_max_left _ _
  have hM2 : v2 + t ≤ Mx := le_max_right _ _
  have hMpos : 0 < Mx := by
    by_cases h : Xq = 0
    · have : ¬ (Xx = 0 ∧ Xz = 0) := fun h' => hne ⟨h, h'⟩
      have : 1 ≤ v2 + t := by
        by_cases hx0 : Xx = 0
        · have hz0 : Xz ≠ 0 := fun hz0 => this ⟨hx0, hz0⟩
          have h1 := wt_pos Xz hz0
          have h2 : (1 : ℝ) ≤ (wt Xz : ℝ) := by exact_mod_cast h1
          have h3 : (1 : ℝ) ≤ t := h2
          linarith
        · have h1 := wt_pos Xx hx0
          have h2 : (1 : ℝ) ≤ (wt Xx : ℝ) := by exact_mod_cast h1
          have h3 : (1 : ℝ) ≤ v2 := h2
          linarith
      linarith
    · have h1 := wt_pos Xq h
      have h2 : (1 : ℝ) ≤ (wt Xq : ℝ) := by exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ v1 := h2
      linarith
  -- arithmetic
  have hεD1 : ε1 * Δ1 < 2 := by
    have := (lt_div_iff₀ hD1).1 hε1'; linarith
  have hεD2 : ε2 * Δ2 < 2 := by
    have := (lt_div_iff₀ hD2).1 hε2'; linarith
  have d1 : 0 ≤ (Δ1 : ℝ) * c1 := mul_nonneg hD1.le hc10
  have d2 : 0 ≤ (Δ2 : ℝ) * c2 := mul_nonneg hD2.le hc20
  have d3 : 0 ≤ (Δ1 : ℝ) * f1 := mul_nonneg hD1.le hf10
  have d4 : 0 ≤ (Δ2 : ℝ) * f2 := mul_nonneg hD2.le hf20
  have p1 : ε1 * Δ1 * c1 ≤ 1 / 4 * (Δ1 * c1) := by
    have := mul_le_mul_of_nonneg_right (show ε1 ≤ 1 / 4 by linarith) d1
    calc ε1 * Δ1 * c1 = ε1 * (Δ1 * c1) := by ring
      _ ≤ _ := this
  have p2 : ε1 * Δ1 * f1 ≤ 1 / 8 * (Δ1 * f1) := by
    have := mul_le_mul_of_nonneg_right hε1 d3
    calc ε1 * Δ1 * f1 = ε1 * (Δ1 * f1) := by ring
      _ ≤ _ := this
  have p3 : ε2 * Δ2 * c2 ≤ 1 / 4 * (Δ2 * c2) := by
    have := mul_le_mul_of_nonneg_right (show ε2 ≤ 1 / 4 by linarith) d2
    calc ε2 * Δ2 * c2 = ε2 * (Δ2 * c2) := by ring
      _ ≤ _ := this
  have p4 : ε2 * Δ2 * f2 ≤ 1 / 8 * (Δ2 * f2) := by
    have := mul_le_mul_of_nonneg_right hε2 d4
    calc ε2 * Δ2 * f2 = ε2 * (Δ2 * f2) := by ring
      _ ≤ _ := this
  have q1 : ε1 * Δ1 * v1 ≤ 2 * v1 := mul_le_mul_of_nonneg_right hεD1.le hv10
  have q2 : ε2 * Δ2 * v2 ≤ 2 * v2 := mul_le_mul_of_nonneg_right hεD2.le hv20
  have e1 : (Δ1 : ℝ) * (c1 + f1) = Δ1 * c1 + Δ1 * f1 := by ring
  have e2 : (Δ2 : ℝ) * (c2 + f2) = Δ2 * c2 + Δ2 * f2 := by ring
  have hfin1 : (Δ1 : ℝ) * (c1 + f1) ≤ 16 * Mx := by
    rw [e1]; linarith
  have hfin2 : (Δ2 : ℝ) * (c2 + f2) ≤ 16 * Mx := by
    rw [e2]; linarith
  have r1 : c1 + f1 < 32 / Δ1 * Mx := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD1]; linarith
  have r2 : c2 + f2 < 32 / Δ2 * Mx := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD2]; linarith
  refine ⟨by rw [hw1]; exact r1, by rw [hw2]; exact r2, ?_⟩
  -- the residual X error
  have hsum : G.toZGraph.xRes Xx Xq + (G.toZGraph.alg3 σ).2.2 =
      G.toZGraph.A.transpose.mulVec (Xx + (G.toZGraph.alg3 σ).1) + (Xq + (G.toZGraph.alg3 σ).2.1) := by
    simp only [ZGraph.xRes, ZGraph.alg3, Matrix.mulVec_add]
    abel
  rw [hsum]
  have hle1 := wt_add_le (G.toZGraph.A.transpose.mulVec (Xx + (G.toZGraph.alg3 σ).1))
    (Xq + (G.toZGraph.alg3 σ).2.1)
  have hle1R : (wt (G.toZGraph.A.transpose.mulVec (Xx + (G.toZGraph.alg3 σ).1) +
      (Xq + (G.toZGraph.alg3 σ).2.1)) : ℝ) ≤
      (wt (G.toZGraph.A.transpose.mulVec (Xx + (G.toZGraph.alg3 σ).1)) : ℝ) +
        (wt (Xq + (G.toZGraph.alg3 σ).2.1) : ℝ) := by exact_mod_cast hle1
  have hle2 := wt_mulVec G.toZGraph Δ1 Δ2 G.degrees (Xx + (G.toZGraph.alg3 σ).1)
  rw [hw2] at hle2
  rw [hw1] at hle1R
  have hnm0 : 0 ≤ (n : ℝ) / m * Δ1 := by positivity
  have h3 : (n : ℝ) / m * Δ1 * (c2 + f2) ≤ (n : ℝ) / m * Δ1 * (32 / Δ2 * Mx) :=
    mul_le_mul_of_nonneg_left r2.le hnm0
  have e : 32 * ((n : ℝ) / m * (Δ1 / Δ2) + 1 / Δ1) * Mx =
      (n : ℝ) / m * Δ1 * (32 / Δ2 * Mx) + 32 / Δ1 * Mx := by
    field_simp
  rw [e]
  linarith

/-- **Lemma 5.3** (arXiv:2603.04543v2, p. 28; corrected: nonzero error). Consider the quantum
error-reduction code built from an `(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph with
`ε1, ε2 ≤ 1/8`, `ε1 < 2/Δ1`, `ε2 < 2/Δ2`. There are constants `α, β, γ > 0` (depending only on
`ρ = n/m`, the degrees, the `η`'s and the `ε`'s) such that for every nonzero X error with
`|Xq| ≤ αn` (101), `|Xx| ≤ βm` (102), `|Xz| ≤ γm` (103), at the end of the parallel
error-reduction algorithm for X errors (Algorithm 3), with `M = max(|Xq|, |Xx| + |Xz|)`,
`|Xq + X̃q| < (32/Δ1) M` (104), `|Xx + X̃x| < (32/Δ2) M` (105) and
`|XRes + X̃Res| < 32((n/m)(Δ1/Δ2) + 1/Δ1) M` (106). -/
theorem solution (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2),
        ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) →
        (wt Xq : ℝ) ≤ α * n → (wt Xx : ℝ) ≤ β * m → (wt Xz : ℝ) ≤ γ * m →
        (wt (Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.1) : ℝ) <
            32 / Δ1 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (Xx + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).1) : ℝ) <
            32 / Δ2 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (G.toZGraph.xRes Xx Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.2) : ℝ) <
            32 * ((n : ℝ) / m * (Δ1 / Δ2) + 1 / Δ1) * max (wt Xq : ℝ) (wt Xx + wt Xz) :=
  solution53 Δ1 Δ2 hΔ1 hΔ2 η1 η2 ε1 ε2 ρ hη1 hη2 hε1 hε2 hε1' hε2'
