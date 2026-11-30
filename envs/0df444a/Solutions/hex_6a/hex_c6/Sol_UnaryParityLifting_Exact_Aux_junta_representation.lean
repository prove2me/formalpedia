-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.junta_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:47.657081+00:00
-- url     : https://prove2.me/submissions/d06d6b04-532e-4295-a7b0-5dadf023269e

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

namespace JUN

theorem termValue_eq {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) (x : V → Bool) :
    termValue t x = if (∀ v b, t v = some b → x v = b) then 1 else 0 := by
  classical
  unfold termValue termPolynomial
  rw [map_prod]
  trans ∏ v, (if (∀ b, t v = some b → x v = b) then (1:ℝ) else 0)
  · apply Finset.prod_congr rfl
    intro v _
    rcases h : t v with _ | _ | _ <;> cases hx : x v <;> simp [realBit, hx]
  · rw [Finset.prod_boole]
    simp

theorem junta {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (f : (V → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hU : ∀ x y : V → Bool, (∀ v ∈ U, x v = y v) → f x = f y) :
    ∃ J : ConicalRepresentation V, J.DegreeLE U.card ∧ (∀ x, J.value x = f x) ∧
      J.mass * (2 : ℝ) ^ Fintype.card V = (2 : ℝ) ^ U.card * ∑ x, f x := by
  classical
  let restr : (V → Bool) → Term V := fun x v => if v ∈ U then some (x v) else none
  let fill : Term V → (V → Bool) := fun t v => (t v).getD false
  let D : Term V → Prop := fun t => ∀ v, (t v).isSome = true ↔ v ∈ U
  have hDr : ∀ x, D (restr x) := by
    intro x v; by_cases hv : v ∈ U <;> simp [restr, hv]
  have hfr : ∀ x, f (fill (restr x)) = f x := by
    intro x; apply hU; intro v hv; simp [fill, restr, hv]
  have hnone : ∀ t, D t → ∀ v, v ∉ U → t v = none := by
    intro t hD v hv
    cases htv : t v with
    | none => rfl
    | some b => exact absurd ((hD v).mp (by simp [htv])) hv
  have hsome : ∀ t, D t → ∀ v, v ∈ U → t v = some (fill t v) := by
    intro t hD v hv
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hD v).mpr hv)
    simp [fill, hb]
  have hiff : ∀ t x, D t → (restr x = t ↔ ∀ v, v ∈ U → x v = fill t v) := by
    intro t x hD
    constructor
    · rintro rfl v hv
      simp [fill, restr, hv]
    · intro h; funext v
      by_cases hv : v ∈ U
      · simp [restr, hv, h v hv, hsome t hD v hv]
      · simp [restr, hv, hnone t hD v hv]
  have hval : ∀ t x, D t → termValue t x = if t = restr x then 1 else 0 := by
    intro t x hD
    rw [termValue_eq]
    have : (∀ v b, t v = some b → x v = b) ↔ t = restr x := by
      rw [eq_comm, hiff t x hD]
      constructor
      · intro h v hv; exact h v _ (hsome t hD v hv)
      · intro h v b hb
        by_cases hv : v ∈ U
        · rw [h v hv]; rw [hsome t hD v hv] at hb; exact Option.some_inj.mp hb
        · rw [hnone t hD v hv] at hb; cases hb
    simp only [this]
  let J : ConicalRepresentation V := ⟨fun t => if D t then ⟨f (fill t), hf _⟩ else 0⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · intro t ht
    have hD : D t := by
      by_contra h; exact ht (by simp [J, h])
    unfold termDegree
    apply le_of_eq
    congr 1
    ext v; simp [hD v]
  · intro x
    unfold ConicalRepresentation.value
    have : ∀ t, ((J.coefficient t : NNReal) : ℝ) * termValue t x =
        if t = restr x then f x else 0 := by
      intro t
      by_cases hD : D t
      · have hc : ((J.coefficient t : NNReal) : ℝ) = f (fill t) := by simp [J, hD]; rfl
        rw [hc, hval t x hD]
        split_ifs with h
        · rw [h, hfr]; ring
        · ring
      · have : t ≠ restr x := fun h => hD (h ▸ hDr x)
        simp [J, hD, this]
    rw [Finset.sum_congr rfl (fun t _ => this t)]
    simp
  · -- mass
    have hcard : ∀ t, D t → ((Finset.univ.filter (fun x => restr x = t)).card : ℝ) =
        (2 : ℝ) ^ (Fintype.card V - U.card) := by
      intro t hD
      have hset : Finset.univ.filter (fun x => restr x = t) =
          Fintype.piFinset (fun v => if v ∈ U then ({fill t v} : Finset Bool) else Finset.univ) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        rw [hiff t x hD]
        constructor
        · intro h v
          by_cases hv : v ∈ U
          · simp [hv, h v hv]
          · simp [hv]
        · intro h v hv
          have := h v
          simpa [hv] using this
      rw [hset, Fintype.card_piFinset]
      have hp : ∀ v, (if v ∈ U then ({fill t v} : Finset Bool) else Finset.univ).card =
          if v ∈ U then 1 else 2 := by
        intro v; by_cases hv : v ∈ U <;> simp [hv]
      simp only [hp]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
      have h1 : (Finset.univ.filter (fun v => ¬ v ∈ U)).card = Fintype.card V - U.card := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (fun v => v ∈ U)
        have h2 : (Finset.univ.filter (fun v => v ∈ U)) = U := by ext v; simp
        rw [h2, Finset.card_univ] at this
        omega
      rw [h1]; push_cast; ring
    have hsum : ∑ x, f x = (2 : ℝ) ^ (Fintype.card V - U.card) * J.mass := by
      calc ∑ x, f x = ∑ x, f (fill (restr x)) := by simp [hfr]
        _ = ∑ t, ∑ x ∈ Finset.univ.filter (fun x => restr x = t), f (fill (restr x)) :=
            (Finset.sum_fiberwise _ _ _).symm
        _ = ∑ t, (if D t then (2 : ℝ) ^ (Fintype.card V - U.card) * f (fill t) else 0) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_congr rfl (g := fun _ => f (fill t))
              (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
            rw [Finset.sum_const, nsmul_eq_mul]
            by_cases hD : D t
            · rw [if_pos hD, hcard t hD]
            · rw [if_neg hD]
              have : Finset.univ.filter (fun x => restr x = t) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                intro h; exact hD (h ▸ hDr x)
              simp [this]
        _ = (2 : ℝ) ^ (Fintype.card V - U.card) * J.mass := by
            unfold ConicalRepresentation.mass
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            by_cases hD : D t
            · simp [J, hD]; rfl
            · simp [J, hD]
    rw [hsum, ← mul_assoc, mul_comm ((2:ℝ) ^ U.card), mul_assoc, mul_comm (J.mass),
      ← mul_assoc, pow_sub_mul_pow _ (Finset.card_le_univ U)]

end JUN

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (f : (V → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hU : ∀ x y : V → Bool, (∀ v ∈ U, x v = y v) → f x = f y) :
    ∃ J : ConicalRepresentation V, J.DegreeLE U.card ∧ (∀ x, J.value x = f x) ∧
      J.mass * (2 : ℝ) ^ Fintype.card V = (2 : ℝ) ^ U.card * ∑ x, f x :=
  JUN.junta U f hf hU
