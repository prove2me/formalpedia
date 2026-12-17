-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.potential_bounds_success
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:33:00.662786+00:00
-- url     : https://prove2.me/submissions/6ad66921-7145-411f-b36b-5cd40e3b0ab7

import Definitions.hex_be.hex_81.Def_RandomStreamCI_CodeIntersection_Potential

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace L14Aux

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

end L14Aux

open L14Aux in
/-- Lemma 14, p. 11 (30), both initial and terminal assertions. -/
theorem solution {n w : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] (B : BranchingProgram n Alphabet w)
    (C : Finset (Word n Alphabet)) (κ : ℤ) (hκ : 1 ≤ κ) (hκn : κ ≤ (n : ℤ))
    (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) :
    vertexPotential B C η κ 0 = 0 ∧
      B.success C ≤ 2 * η + vertexPotential B C η κ (Fintype.card (Address n Alphabet)) := by
  constructor
  · -- at time `0` nothing has been observed, so the threshold `κ ≥ 1` is never met
    have hk0 : ¬ κ ≤ 0 := by omega
    simp [vertexPotential, Finset.powersetCard_zero, observedCount, hk0]
  · set M := Fintype.card (Address n Alphabet) with hM
    -- at the end every address has been seen
    have hseen : ∀ π : Order n Alphabet, seen π M = Finset.univ := by
      intro π
      ext u
      simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (π.symm u).isLt
    have hpow : (Finset.univ : Finset (Address n Alphabet)).powersetCard M = {Finset.univ} := by
      rw [hM, ← Finset.card_univ]
      exact Finset.powersetCard_self _
    have hobs : ∀ c : Word n Alphabet, observedCount c Finset.univ = n := by
      intro c
      simp [observedCount, wordAddresses]
    have hval : ∀ (H : Oracle n Alphabet) (c : Word n Alphabet),
        (value H c Finset.univ = observedCount c Finset.univ) ↔ ∀ i, H (i, c i) = true := by
      intro H c
      unfold value observedCount
      rw [Finset.inter_univ, Finset.card_filter_eq_iff]
      simp [wordAddresses]
      exact Iff.rfl
    have hfilt : ∀ c : Word n Alphabet, κ ≤ ((observedCount c Finset.univ : ℕ) : ℤ) := by
      intro c; rw [hobs]; exact hκn
    -- the potential at the end
    have hpot : vertexPotential B C η κ M =
        ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) *
          ∑ c ∈ C, max (B.posterior M v Finset.univ
            (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0 := by
      unfold vertexPotential
      rw [hpow]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_singleton, Finset.filter_true_of_mem (fun c _ => hfilt c)]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hobs]
      simp
    have hvE : ∀ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) =
        streamProbability (fun ω => B.state ω M = v) := by
      intro v
      apply sp_congr
      intro ω
      simp only [BranchingProgram.vertexEvent, hseen, true_and]
    -- per-vertex bound
    have hper : ∀ v : Fin w,
        streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 (B.output v)) ≤
          streamProbability (B.vertexEvent M v Finset.univ) *
            (2 * η + ∑ c ∈ C, max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0) := by
      intro v
      have hq0 := sp_nonneg (B.vertexEvent M v Finset.univ)
      have hsum0 : 0 ≤ ∑ c ∈ C, max (B.posterior M v Finset.univ
          (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0 :=
        Finset.sum_nonneg (fun c _ => le_max_right _ _)
      have hRHS : 0 ≤ streamProbability (B.vertexEvent M v Finset.univ) *
          (2 * η + ∑ c ∈ C, max (B.posterior M v Finset.univ
            (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0) :=
        mul_nonneg hq0 (by linarith)
      rcases hout : B.output v with _ | c₀
      · -- no output: never valid
        have h0 : streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 none) =
            streamProbability (fun _ : Sample n Alphabet => False) :=
          sp_congr (fun ω => by simp [ValidOutput])
        rw [h0, sp_false]; exact hRHS
      · by_cases hc₀ : c₀ ∈ C
        · -- output `c₀ ∈ C`
          set q := streamProbability (B.vertexEvent M v Finset.univ) with hq
          set r := streamProbability (fun ω => B.vertexEvent M v Finset.univ ω ∧
            value ω.1 c₀ Finset.univ = observedCount c₀ Finset.univ) with hr
          have hLHS : streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 (some c₀)) = r := by
            rw [hr]
            apply sp_congr
            intro ω
            simp only [ValidOutput, BranchingProgram.vertexEvent, hseen, true_and, hval, hc₀]
          rw [hLHS]
          have hpost : B.posterior M v Finset.univ
              (fun H => value H c₀ Finset.univ = observedCount c₀ Finset.univ) = r / q := rfl
          have hrq : r ≤ q := sp_mono (fun ω h => h.1)
          have hsingle : max (r / q - 2 * η) 0 ≤ ∑ c ∈ C, max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0 := by
            rw [← hpost]
            exact Finset.single_le_sum (f := fun c => max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0)
              (fun c _ => le_max_right _ _) hc₀
          rcases hq0.eq_or_lt with hq0' | hqpos
          · have : r = 0 := le_antisymm (hrq.trans hq0'.symm.le) (sp_nonneg _)
            rw [this]; exact hRHS
          · have h1 : r = q * (r / q) := by field_simp
            have h2 : r / q ≤ 2 * η + max (r / q - 2 * η) 0 := by
              have := le_max_left (r / q - 2 * η) 0; linarith
            calc r = q * (r / q) := h1
              _ ≤ q * (2 * η + max (r / q - 2 * η) 0) := mul_le_mul_of_nonneg_left h2 hq0
              _ ≤ q * (2 * η + ∑ c ∈ C, max (B.posterior M v Finset.univ
                    (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0) :=
                  mul_le_mul_of_nonneg_left (by linarith) hq0
        · have h0 : streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 (some c₀)) =
              streamProbability (fun _ : Sample n Alphabet => False) :=
            sp_congr (fun ω => by simp [ValidOutput, hc₀])
          rw [h0, sp_false]; exact hRHS
    -- assemble
    have hsucc : B.success C =
        ∑ v : Fin w, streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 (B.output v)) := by
      unfold BranchingProgram.success
      rw [← sp_partition (fun ω => B.state ω M)]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      apply sp_congr
      intro ω
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1.symm ▸ h2⟩
    have htot : ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) ≤ 1 := by
      rw [Finset.sum_congr rfl (fun v _ => hvE v)]
      have h1 : ∀ v : Fin w, streamProbability (fun ω : Sample n Alphabet => B.state ω M = v) =
          streamProbability (fun ω : Sample n Alphabet => B.state ω M = v ∧ True) :=
        fun v => sp_congr (fun ω => by simp)
      rw [Finset.sum_congr rfl (fun v _ => h1 v), sp_partition (fun ω => B.state ω M)]
      exact sp_le_one _
    rw [hsucc, hpot]
    calc ∑ v : Fin w, streamProbability (fun ω => B.state ω M = v ∧ ValidOutput C ω.1 (B.output v))
        ≤ ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) *
            (2 * η + ∑ c ∈ C, max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0) :=
          Finset.sum_le_sum (fun v _ => hper v)
      _ = 2 * η * ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) +
          ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) *
            ∑ c ∈ C, max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          ring
      _ ≤ 2 * η + ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) *
            ∑ c ∈ C, max (B.posterior M v Finset.univ
              (fun H => value H c Finset.univ = observedCount c Finset.univ) - 2 * η) 0 := by
          have : 2 * η * ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ) ≤ 2 * η := by
            have h2η : 0 ≤ 2 * η := by linarith
            calc 2 * η * ∑ v : Fin w, streamProbability (B.vertexEvent M v Finset.univ)
                ≤ 2 * η * 1 := mul_le_mul_of_nonneg_left htot h2η
              _ = 2 * η := mul_one _
          linarith
