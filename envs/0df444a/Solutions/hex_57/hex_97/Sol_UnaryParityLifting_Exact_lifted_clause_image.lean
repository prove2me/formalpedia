-- Prove2me | solution 1 for UnaryParityLifting.Exact.lifted_clause_image
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:12.781883+00:00
-- url     : https://prove2.me/submissions/e8a32d06-1543-486e-888c-a53d0c3ddb38

import Mathlib
import Definitions.hex_45.hex_41.Def_UnaryParityLifting_Exact_averaging

open UnaryParityLifting.Exact

namespace AVGAux

theorem sum_prod_blocks {m N : ℕ} (f : Fin N → (Fin m → Bool) → ℝ) :
    ∑ X : Fin N × Fin m → Bool, ∏ i, f i (fun j => X (i, j)) = ∏ i, ∑ x, f i x := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin N) (Fin m) Bool) _ _ (fun X => rfl)

theorem indicator_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool)
    (X : Fin N × Fin m → Bool) :
    (if X ∈ blockFiber g z then (1:ℝ) else 0) =
      ∏ i, (if g (fun j => X (i, j)) = z i then (1:ℝ) else 0) := by
  simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h i => by rw [← h]; rfl, fun h => funext fun i => h i⟩

theorem card_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool) :
    ((blockFiber g z).card : ℝ) = ∏ i, ((gadgetFiber g (z i)).card : ℝ) := by
  have h1 : ((blockFiber g z).card : ℝ) = ∑ X, (if X ∈ blockFiber g z then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]; simp
  rw [h1]
  simp_rw [indicator_blockFiber]
  rw [sum_prod_blocks (fun i x => if g x = z i then (1:ℝ) else 0)]
  congr 1; funext i
  rw [Finset.sum_boole]; simp [gadgetFiber]

theorem gadgetFiber_nonempty {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (b : Bool) : 0 < (gadgetFiber g b).card := by
  obtain ⟨x, hx⟩ := hg b
  exact Finset.card_pos.2 ⟨x, by simp [gadgetFiber, hx]⟩

theorem card_blockFiber_pos {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (z : Fin N → Bool) : (0:ℝ) < (blockFiber g z).card := by
  rw [card_blockFiber]
  exact Finset.prod_pos fun i _ => by exact_mod_cast gadgetFiber_nonempty g hg (z i)

end AVGAux

namespace AVGAux

theorem falsifies_lift {m N : ℕ} (C : LiftSAParity.Clause (Fin N)) (ξ X : Fin N × Fin m → Bool) :
    LiftSAParity.Falsifies X (LiftSAParity.liftClause C ξ) ↔
      ∀ i ∈ LiftSAParity.clauseVars C, ∀ j, X (i, j) = ξ (i, j) := by
  unfold LiftSAParity.Falsifies LiftSAParity.liftClause
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · intro h i hi j
    have := h ((i, j), !ξ (i, j)) ⟨(i, j), hi, rfl⟩
    cases hX : X (i, j) <;> cases hx : ξ (i, j) <;> simp_all
  · rintro h l ⟨v, hv, rfl⟩
    have := h v.1 hv v.2
    simp [this]

theorem var_bit {m N : ℕ} (g : (Fin m → Bool) → Bool) (C : LiftSAParity.Clause (Fin N))
    (hC : NoTautology C) (ξ : Fin N × Fin m → Bool)
    (hξ : LiftSAParity.Falsifies (blockMap g ξ) C) (i : Fin N) (hi : i ∈ LiftSAParity.clauseVars C) :
    g (fun j => ξ (i, j)) = falsifyingBit C i := by
  unfold LiftSAParity.clauseVars at hi
  obtain ⟨⟨i', b⟩, hl, rfl⟩ := Finset.mem_image.1 hi
  have h1 := hξ _ hl
  simp only [blockMap] at h1
  unfold falsifyingBit
  cases b
  · have : (i', true) ∉ C := fun h => hC i' ⟨hl, h⟩
    simp only [this, decide_false, Bool.not_false]
    cases hh : g (fun j => ξ (i', j)) <;> simp_all
  · simp only [hl, decide_true, Bool.not_true]
    cases hh : g (fun j => ξ (i', j)) <;> simp_all

theorem falsifies_iff {m N : ℕ} (g : (Fin m → Bool) → Bool) (C : LiftSAParity.Clause (Fin N))
    (ξ : Fin N × Fin m → Bool)
    (hξ : LiftSAParity.Falsifies (blockMap g ξ) C) (z : Fin N → Bool) :
    LiftSAParity.Falsifies z C ↔ ∀ i ∈ LiftSAParity.clauseVars C, g (fun j => ξ (i, j)) = z i := by
  constructor
  · intro hz i hi
    unfold LiftSAParity.clauseVars at hi
    obtain ⟨⟨i', b⟩, hl, rfl⟩ := Finset.mem_image.1 hi
    have h1 := hξ _ hl
    have h2 := hz _ hl
    simp only [blockMap] at h1 h2 ⊢
    cases b <;> cases hh : g (fun j => ξ (i', j)) <;> cases hz' : z i' <;> simp_all
  · intro h l hl
    have hi : l.1 ∈ LiftSAParity.clauseVars C := Finset.mem_image.2 ⟨l, hl, rfl⟩
    rw [← h l.1 hi]
    exact hξ l hl

end AVGAux

theorem solution (m N : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) (hstifling : LiftSAParity.IsOneStifling g)
    (C : LiftSAParity.Clause (Fin N)) (hC : NoTautology C)
    (ξ : Fin N × Fin m → Bool) (hξ : LiftSAParity.Falsifies (blockMap g ξ) C) :
    0 < clauseTheta g C ∧ clauseTheta g C ≤ 1 ∧
      average g (clauseIndicator (LiftSAParity.liftClause C ξ)) =
        fun z => clauseTheta g C * clauseIndicator C z := by
  classical
  have hF : ∀ b, (0:ℝ) < (gadgetFiber g b).card := fun b => by
    exact_mod_cast AVGAux.gadgetFiber_nonempty g hg b
  refine ⟨?_, ?_, ?_⟩
  · unfold clauseTheta
    exact Finset.prod_pos fun i _ => inv_pos.2 (hF _)
  · unfold clauseTheta
    apply Finset.prod_le_one (fun i _ => (inv_pos.2 (hF _)).le)
    intro i _
    apply inv_le_one_of_one_le₀
    exact_mod_cast AVGAux.gadgetFiber_nonempty g hg _
  · funext z
    set V := LiftSAParity.clauseVars C
    let h : Fin N → (Fin m → Bool) → ℝ := fun i x =>
      (if g x = z i then (1:ℝ) else 0) * (if i ∈ V then (if x = (fun j => ξ (i, j)) then 1 else 0) else 1)
    have hsum : ∑ X ∈ blockFiber g z, clauseIndicator (LiftSAParity.liftClause C ξ) X =
        ∑ X : Fin N × Fin m → Bool, ∏ i, h i (fun j => X (i, j)) := by
      have e1 : ∑ X ∈ blockFiber g z, clauseIndicator (LiftSAParity.liftClause C ξ) X =
          ∑ X : Fin N × Fin m → Bool, (if X ∈ blockFiber g z then (1:ℝ) else 0) *
            clauseIndicator (LiftSAParity.liftClause C ξ) X := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X => X ∈ blockFiber g z)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun X => X ∉ blockFiber g z))
          (fun X hX => by simp only [Finset.mem_filter] at hX; simp [hX.2]), add_zero]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun X hX => by simp [hX]
      rw [e1]
      apply Finset.sum_congr rfl
      intro X _
      simp only [h]
      rw [Finset.prod_mul_distrib, ← AVGAux.indicator_blockFiber]
      congr 1
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
      unfold clauseIndicator
      rw [AVGAux.falsifies_lift]
      congr 1
      exact propext ⟨fun H i hi => funext fun j => H i hi j,
        fun H i hi j => congrFun (H i hi) j⟩
    have hfac : ∀ i, (∑ x, h i x) / ((gadgetFiber g (z i)).card : ℝ) =
        if i ∈ V then (if g (fun j => ξ (i, j)) = z i then (1:ℝ) else 0) *
          ((gadgetFiber g (falsifyingBit C i)).card : ℝ)⁻¹ else 1 := by
      intro i
      by_cases hi : i ∈ V
      · simp only [h, hi, if_true, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ (fun j => ξ (i, j))]
        simp only [Finset.mem_univ, if_true]
        rw [AVGAux.var_bit g C hC ξ hξ i hi]
        split_ifs with hh
        · rw [hh]; ring
        · simp
      · simp only [h, hi, if_false, mul_one]
        rw [Finset.sum_boole]
        have : ((Finset.univ.filter (fun x => g x = z i)).card : ℝ) = (gadgetFiber g (z i)).card := by
          simp [gadgetFiber]
        rw [this, div_self (hF _).ne']
    unfold average
    rw [hsum, AVGAux.sum_prod_blocks h, AVGAux.card_blockFiber, ← Finset.prod_div_distrib]
    simp_rw [hfac]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, mul_comm]
    unfold clauseTheta
    congr 1
    rw [Finset.prod_boole]
    unfold clauseIndicator
    rw [AVGAux.falsifies_iff g C ξ hξ z]
    congr 1
