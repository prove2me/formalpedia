-- Prove2me | solution 1 for SunGroupIso.Class2.lemma_4_15
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T15:58:17.394092+00:00
-- url     : https://prove2.me/submissions/f874791b-e0b4-466a-bb7a-cc24656e91a4

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_f7.hex_f5.Def_SunGroupIso_Class2_Restriction

set_option autoImplicit false

open scoped Classical commutatorElement

open SunGroupIso.Class2

open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

theorem solution : ¬ (∀ c₀ c₁ : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ A C : ℕ,
      ∀ (p n N : ℕ) (G : Type) [Group G] [Finite G] (e : G ≃ Fin N) (δ τ d : ℕ)
        (lam : G → Fin d → ZMod (p ^ δ)),
        p.Prime → IsPGroupClass2 p G → Nat.card G = p ^ n → 0 < δ → δ + 2 ≤ τ →
        d ≤ (n + 1) ^ c₀ →
        (∃ J : Subgroup G, J ≤ Dsub p δ G ∧ Subgroup.center G ≤ J ∧
          (∃ S : List G, (S.length : ℝ) ≤ c₁ * (δ : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 9) * Real.log p ^ 2 ∧
            (∀ x ∈ S, x ∈ Dsub p δ G) ∧ Subgroup.closure ((J : Set G) ∪ {x | x ∈ S}) = Dsub p δ G) ∧
          (∃ S : List G, (S.length : ℝ) ≤ c₁ * (δ : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 9) * Real.log p ^ 2 ∧
            Subgroup.closure {x | x ∈ S} =
              Subgroup.closure {c | ∃ g ∈ Dsub p δ G, lam g = 0 ∧ ∃ j ∈ J, c = ⁅g, j⁆})) →
        let B : ℝ := (n : ℝ) / δ + (n : ℝ) * δ / τ + (δ : ℝ) ^ 3 * (n : ℝ) ^ ((4 : ℝ) / 9) * Real.log p ^ 2
        let K : ℕ := ppow p (C * n * B)
        let inp : List Bool := encGroup e ++ encUnary δ ++ encUnary τ ++ encodeNat d ++ encLabel e p δ lam
        ∃ L : List (Σ ζ γ : ℕ, Restriction G p ζ γ d τ),
          L ≠ [] ∧
          (∀ (ζ γ : ℕ) (r : Restriction G p ζ γ d τ), ⟨ζ, γ, r⟩ ∈ L →
            IsRestriction p δ r ∧ r.ρ = extLabel p δ τ lam ∧ (ζ : ℝ) ≤ A * B ∧ (γ : ℝ) ≤ A * B) ∧
          (∀ ζ γ (r : Restriction G p ζ γ d τ), IsRestriction p δ r → r.ρ = extLabel p δ τ lam →
            (ζ : ℝ) ≤ A * B → (γ : ℝ) ≤ A * B → ⟨ζ, γ, r⟩ ∈ L) ∧
          L.length ≤ K ∧
          HMBinPacking.OutputsWithin M inp (encList (fun x => encRestriction e δ x.2.2) L)
            (K)) := by
  intro H
  obtain ⟨M, A, C, H⟩ := H 0 100
  -- the dihedral group of order 8: a 2-group of class exactly 2
  have hcomm3 : ∀ a b c : DihedralGroup 4, c * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * c := by
    decide
  have hsq : ∀ a c : DihedralGroup 4, c * (a * a) = (a * a) * c := by
    decide
  have hnc : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 4) := by
    decide
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]
    norm_num
  have hclass : IsPGroupClass2 2 (DihedralGroup 4) := by
    refine ⟨IsPGroup.of_card hcard, ?_, ⟨_, _, hnc⟩⟩
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_center_iff, commutatorElement_def]
    intro c
    exact hcomm3 a b c
  -- `D_{2}(G) = G`: every element of `G/Z(G)` has order at most `2`
  have hD : Dsub 2 1 (DihedralGroup 4) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    apply Subgroup.subset_closure
    show tl g ∈ lowQuot 2 1 (DihedralGroup 4)
    apply Subgroup.subset_closure
    show orderOf (tl g) ≤ 2 ^ 1
    rw [pow_one]
    apply orderOf_le_of_pow_eq_one two_pos
    unfold tl
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro c
    rw [pow_two]
    exact hsq g c
  have hZD : Subgroup.center (DihedralGroup 4) ≤ Dsub 2 1 (DihedralGroup 4) := by
    rw [hD]
    exact le_top
  -- the numerical bound `c₁ δ² n^{4/9} (log p)²` with `c₁ = 100`, `δ = 1`, `n = 3`, `p = 2`
  have hlog : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hrpow : (1 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 9) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hbound : (8 : ℝ) ≤ ((100 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * ((3 : ℕ) : ℝ) ^ ((4 : ℝ) / 9) *
      Real.log ((2 : ℕ) : ℝ) ^ 2 := by
    push_cast
    have hL2 : (0.4 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith [hlog]
    have h3 : (0.4 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 9) * Real.log 2 ^ 2 := by nlinarith [hrpow, hL2]
    nlinarith [h3]
  have hJ : ∃ J : Subgroup (DihedralGroup 4), J ≤ Dsub 2 1 (DihedralGroup 4) ∧
      Subgroup.center (DihedralGroup 4) ≤ J ∧
      (∃ S : List (DihedralGroup 4), (S.length : ℝ) ≤ ((100 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 *
          ((3 : ℕ) : ℝ) ^ ((4 : ℝ) / 9) * Real.log ((2 : ℕ) : ℝ) ^ 2 ∧
        (∀ x ∈ S, x ∈ Dsub 2 1 (DihedralGroup 4)) ∧
        Subgroup.closure ((J : Set (DihedralGroup 4)) ∪ {x | x ∈ S}) = Dsub 2 1 (DihedralGroup 4)) ∧
      (∃ S : List (DihedralGroup 4), (S.length : ℝ) ≤ ((100 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 *
          ((3 : ℕ) : ℝ) ^ ((4 : ℝ) / 9) * Real.log ((2 : ℕ) : ℝ) ^ 2 ∧
        Subgroup.closure {x | x ∈ S} =
          Subgroup.closure {c | ∃ g ∈ Dsub 2 1 (DihedralGroup 4),
            (fun (_ : DihedralGroup 4) (i : Fin 0) => i.elim0 : DihedralGroup 4 → Fin 0 → ZMod (2 ^ 1)) g = 0 ∧
            ∃ j ∈ J, c = ⁅g, j⁆}) := by
    refine ⟨Subgroup.center (DihedralGroup 4), hZD, le_refl _, ?_, ?_⟩
    · refine ⟨(Finset.univ : Finset (DihedralGroup 4)).toList, ?_, ?_, ?_⟩
      · rw [Finset.length_toList, Finset.card_univ, DihedralGroup.card]
        exact le_trans (by norm_num) hbound
      · intro x _
        rw [hD]
        exact Subgroup.mem_top x
      · rw [hD, eq_top_iff]
        intro x _
        apply Subgroup.subset_closure
        right
        simp
    · refine ⟨[], ?_, ?_⟩
      · simp only [List.length_nil, Nat.cast_zero]
        positivity
      · have h2 : Subgroup.closure {c | ∃ g ∈ Dsub 2 1 (DihedralGroup 4),
            (fun (_ : DihedralGroup 4) (i : Fin 0) => i.elim0 : DihedralGroup 4 → Fin 0 → ZMod (2 ^ 1)) g = 0 ∧
            ∃ j ∈ Subgroup.center (DihedralGroup 4), c = ⁅g, j⁆} = ⊥ := by
          rw [eq_bot_iff, Subgroup.closure_le]
          rintro c ⟨g, -, -, j, hj, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_center_iff.mp hj) g
        rw [h2]
        simp
  have h := H 2 3 (Fintype.card (DihedralGroup 4)) (DihedralGroup 4) (Fintype.equivFin _) 1 3 0
    (fun _ i => i.elim0) Nat.prime_two hclass hcard Nat.one_pos (le_refl _) (Nat.zero_le _) hJ
  obtain ⟨L, hL, hmem, -⟩ := h
  obtain ⟨⟨ζ, γ, r⟩, hx⟩ := List.exists_mem_of_ne_nil L hL
  exact absurd (hmem ζ γ r hx).1.2.2.1 (lt_irrefl 0)
