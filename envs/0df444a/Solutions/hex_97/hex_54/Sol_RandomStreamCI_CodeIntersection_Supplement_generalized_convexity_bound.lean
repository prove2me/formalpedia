-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.Supplement.generalized_convexity_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:42:31.829811+00:00
-- url     : https://prove2.me/submissions/2d52a826-0031-4a89-97b8-a2cf7c0a7e03

import Definitions.hex_54.hex_08.Def_RandomStreamCI_CodeIntersection_Supplement_Potential

noncomputable section

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace L24Aux

lemma eventMass_congr {α : Type*} [Fintype α] (p : α → ℝ) {E F : α → Prop}
    (h : ∀ x, E x ↔ F x) : eventMass p E = eventMass p F := by
  unfold eventMass
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : E x
  · rw [if_pos hx, if_pos ((h x).mp hx)]
  · rw [if_neg hx, if_neg (fun hF => hx ((h x).mpr hF))]

lemma eventMass_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (E : α → Prop) : 0 ≤ eventMass p E := by
  unfold eventMass
  refine Finset.sum_nonneg (fun x _ => ?_)
  split_ifs
  · exact hp x
  · exact le_rfl

lemma eventMass_mono {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) {E F : α → Prop}
    (h : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  unfold eventMass
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx : E x
  · rw [if_pos hx, if_pos (h x hx)]
  · rw [if_neg hx]
    split_ifs
    · exact hp x
    · exact le_rfl

lemma eventMass_false {α : Type*} [Fintype α] (p : α → ℝ) :
    eventMass p (fun _ => False) = 0 := by
  simp [eventMass]

lemma eventMass_partition {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (f : α → β)
    (E : α → Prop) : ∑ v, eventMass p (fun x => f x = v ∧ E x) = eventMass p E := by
  unfold eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : E x
  · simp [hx]
  · simp [hx]

lemma eventMass_le_one {α : Type*} [Fintype α] (E : α → Prop) :
    eventMass (fun _ : α => ((Fintype.card α : ℝ))⁻¹) E ≤ 1 := by
  calc eventMass (fun _ : α => ((Fintype.card α : ℝ))⁻¹) E
      ≤ eventMass (fun _ : α => ((Fintype.card α : ℝ))⁻¹) (fun _ => True) :=
        eventMass_mono (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ _ => trivial)
    _ = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ))⁻¹ := by
        simp [eventMass, Finset.sum_const, Finset.card_univ]
    _ ≤ 1 := by
        rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
        · simp [h]
        · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

lemma sp_nonneg {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] (E : Sample n Alphabet → Prop) :
    0 ≤ streamProbability E :=
  eventMass_nonneg (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) E

lemma sp_mono {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] {E F : Sample n Alphabet → Prop}
    (h : ∀ x, E x → F x) : streamProbability E ≤ streamProbability F :=
  eventMass_mono (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) h

lemma sp_congr {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] {E F : Sample n Alphabet → Prop}
    (h : ∀ x, E x ↔ F x) : streamProbability E = streamProbability F :=
  eventMass_congr _ h

lemma sp_false {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] :
    streamProbability (fun _ : Sample n Alphabet => False) = 0 := by
  unfold streamProbability uniformProbability
  exact eventMass_false _

lemma sp_partition {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] {β : Type*} [Fintype β]
    (f : Sample n Alphabet → β) (E : Sample n Alphabet → Prop) :
    ∑ v, streamProbability (fun x => f x = v ∧ E x) = streamProbability E := by
  unfold streamProbability uniformProbability
  exact eventMass_partition _ f E

lemma sp_le_one {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] (E : Sample n Alphabet → Prop) :
    streamProbability E ≤ 1 := by
  unfold streamProbability uniformProbability
  exact eventMass_le_one E


lemma mul_max_div (η q r : ℝ) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    q * max (r / q - 2 * η) 0 = max (r - 2 * η * q) 0 := by
  rcases (hr0.trans hrq).eq_or_lt with hq | hq
  · have hr : r = 0 := le_antisymm (hq ▸ hrq) hr0
    rw [← hq, hr]
    simp
  · rw [mul_max_of_nonneg _ _ hq.le, mul_zero, mul_sub, mul_div_cancel₀ _ hq.ne']
    ring_nf

lemma max_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    max (∑ i ∈ s, x i) 0 ≤ ∑ i ∈ s, max (x i) 0 :=
  max_le (Finset.sum_le_sum (fun i _ => le_max_left _ _))
    (Finset.sum_nonneg (fun i _ => le_max_right _ _))

lemma reshuffle {ι α γ : Type*} [Fintype ι] (S : Finset α) (F : α → Finset γ)
    (q : ι → α → ℝ) (W : α → γ → ℝ) (m : ι → α → γ → ℝ) :
    ∑ i, ∑ A ∈ S, q i A * ∑ c ∈ F A, W A c * m i A c =
      ∑ A ∈ S, ∑ c ∈ F A, W A c * ∑ i, q i A * m i A c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring


lemma reshuffle2 {ι α γ δ : Type*} [Fintype ι] (S : Finset α) (F : α → Finset γ)
    (J : α → γ → Finset δ) (q : ι → α → ℝ) (W : α → γ → δ → ℝ) (m : ι → α → γ → δ → ℝ) :
    ∑ i, ∑ A ∈ S, q i A * ∑ c ∈ F A, ∑ j ∈ J A c, W A c j * m i A c j =
      ∑ A ∈ S, ∑ c ∈ F A, ∑ j ∈ J A c, W A c j * ∑ i, q i A * m i A c j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma beta_nonneg (m : ℕ) (r : ℤ) : 0 ≤ beta m r := by
  unfold beta
  split_ifs
  · positivity
  · exact le_rfl

end L24Aux

open L24Aux in
/-- Lemma 24, p. 19: positivity of kappa only; (78) is not assumed. -/
theorem solution {n w : ℕ} {Alphabet : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet] (B : BranchingProgram n Alphabet w)
    (C : Finset (Word n Alphabet)) (η : ℝ) (κ : ℕ → ℕ) (τ : ℕ)
    (hη0 : 0 < η) (hη1 : η < 1/2) (hτ0 : 1 ≤ τ) (hτn : τ ≤ n)
    (hκ : PositiveThreshold n κ) (t : Fin (Fintype.card (Address n Alphabet))) :
    vertexPotential B C η κ τ (t.val + 1) ≤ edgePotential B C η κ τ t := by
  -- the transition map on edges
  set δ : Fin w × Input n Alphabet → Fin w := fun e => B.transition t e.1 e.2 with hδ
  have hstate : ∀ ω : Sample n Alphabet, B.state ω (t.val + 1) = δ (B.edge ω t) := by
    intro ω
    simp only [BranchingProgram.state, t.isLt, dif_pos, hδ, BranchingProgram.edge, Fin.eta]
  -- vertex masses are sums of the masses of the incoming edges
  have hsplit : ∀ (A : Finset (Address n Alphabet)) (X : Oracle n Alphabet → Prop) (v : Fin w),
      streamProbability (fun ω => B.vertexEvent (t.val + 1) v A ω ∧ X ω.1) =
        ∑ e ∈ Finset.univ.filter (fun e => δ e = v),
          streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) := by
    intro A X v
    rw [← sp_partition (fun ω => B.edge ω t), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases he : δ e = v
    · rw [if_pos he]
      apply sp_congr
      intro ω
      simp only [BranchingProgram.vertexEvent, BranchingProgram.edgeEvent, hstate]
      constructor
      · rintro ⟨h1, ⟨h2, _⟩, h4⟩; exact ⟨⟨h2, h1⟩, h4⟩
      · rintro ⟨⟨h2, h1⟩, h4⟩; exact ⟨h1, ⟨h2, h1 ▸ he⟩, h4⟩
    · rw [if_neg he]
      have : streamProbability (fun ω => B.edge ω t = e ∧ B.vertexEvent (t.val + 1) v A ω ∧ X ω.1) =
          streamProbability (fun _ : Sample n Alphabet => False) := by
        apply sp_congr
        intro ω
        simp only [BranchingProgram.vertexEvent, hstate, iff_false, not_and]
        intro h1 h2 _
        exact he (h1 ▸ h2.2)
      rw [this, sp_false]
  have hsplit' : ∀ (A : Finset (Address n Alphabet)) (v : Fin w),
      streamProbability (B.vertexEvent (t.val + 1) v A) =
        ∑ e ∈ Finset.univ.filter (fun e => δ e = v), streamProbability (B.edgeEvent t e A) := by
    intro A v
    have h1 := hsplit A (fun _ => True) v
    have h2 : streamProbability (B.vertexEvent (t.val + 1) v A) =
        streamProbability (fun ω => B.vertexEvent (t.val + 1) v A ω ∧ True) :=
      sp_congr (fun ω => by simp)
    rw [h2, h1]
    refine Finset.sum_congr rfl (fun e _ => sp_congr (fun ω => by simp))
  -- the convexity step for a fixed seen set `A` and predicate `X`
  have hkey : ∀ (A : Finset (Address n Alphabet)) (X : Oracle n Alphabet → Prop),
      ∑ v : Fin w, streamProbability (B.vertexEvent (t.val + 1) v A) *
          max (B.posterior (t.val + 1) v A X - 2 * η) 0 ≤
        ∑ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A) *
          max (B.edgePosterior t e A X - 2 * η) 0 := by
    intro A X
    have hv : ∀ v : Fin w, streamProbability (B.vertexEvent (t.val + 1) v A) *
        max (B.posterior (t.val + 1) v A X - 2 * η) 0 =
        max (∑ e ∈ Finset.univ.filter (fun e => δ e = v),
          (streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) -
            2 * η * streamProbability (B.edgeEvent t e A))) 0 := by
      intro v
      rw [show B.posterior (t.val + 1) v A X =
          streamProbability (fun ω => B.vertexEvent (t.val + 1) v A ω ∧ X ω.1) /
            streamProbability (B.vertexEvent (t.val + 1) v A) from rfl,
        mul_max_div η _ _ (sp_nonneg _) (sp_mono (fun ω h => h.1)),
        hsplit A X v, hsplit' A v, Finset.sum_sub_distrib, Finset.mul_sum]
    have he : ∀ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A) *
        max (B.edgePosterior t e A X - 2 * η) 0 =
        max (streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) -
            2 * η * streamProbability (B.edgeEvent t e A)) 0 := by
      intro e
      rw [show B.edgePosterior t e A X =
          streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) /
            streamProbability (B.edgeEvent t e A) from rfl,
        mul_max_div η _ _ (sp_nonneg _) (sp_mono (fun ω h => h.1))]
    rw [Finset.sum_congr rfl (fun v _ => hv v), Finset.sum_congr rfl (fun e _ => he e)]
    calc ∑ v : Fin w, max (∑ e ∈ Finset.univ.filter (fun e => δ e = v),
            (streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) -
              2 * η * streamProbability (B.edgeEvent t e A))) 0
        ≤ ∑ v : Fin w, ∑ e ∈ Finset.univ.filter (fun e => δ e = v),
            max (streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) -
              2 * η * streamProbability (B.edgeEvent t e A)) 0 :=
          Finset.sum_le_sum (fun v _ => max_sum_le _ _)
      _ = ∑ e : Fin w × Input n Alphabet,
            max (streamProbability (fun ω => B.edgeEvent t e A ω ∧ X ω.1) -
              2 * η * streamProbability (B.edgeEvent t e A)) 0 :=
          Finset.sum_fiberwise Finset.univ δ _
  -- reorganize both potentials and compare termwise
  unfold vertexPotential edgePotential
  rw [reshuffle2 (Finset.univ.powersetCard (t.val + 1)) (fun _ => C)
      (fun A c => Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ))
      (fun v A => streamProbability (B.vertexEvent (t.val + 1) v A))
      (fun A c j => beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)))
      (fun v A c j => max (B.posterior (t.val + 1) v A (fun H => j ≤ value H c A) - 2 * η) 0),
    reshuffle2 (Finset.univ.powersetCard (t.val + 1)) (fun _ => C)
      (fun A c => Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ))
      (fun e A => streamProbability (B.edgeEvent t e A))
      (fun A c j => beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)))
      (fun e A c j => max (B.edgePosterior t e A (fun H => j ≤ value H c A) - 2 * η) 0)]
  refine Finset.sum_le_sum (fun A _ => Finset.sum_le_sum (fun c _ =>
    Finset.sum_le_sum (fun j _ => ?_)))
  exact mul_le_mul_of_nonneg_left (hkey A _) (beta_nonneg _ _)
