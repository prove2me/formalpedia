-- Prove2me | solution 1 for P07EffectiveEightRankThirtyEight
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:18:07.901039+00:00
-- url     : https://prove2.me/submissions/49bc5a2e-765f-4f85-ae55-661eadae89d8

import Definitions.hex_c4.hex_a8.Def_P07Effective8Rank38
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FullWitness38

private theorem output_distinct : ∀ (j : Fin 256) (a b : Fin 4), a ≠ b →
    Nat.land j.val (terms a) = 0 → Nat.land j.val (terms b) = 0 →
    Nat.lor j.val (terms a) ≠ Nat.lor j.val (terms b) := by decide

theorem multiplication_coefficient (i j : Fin 256) :
    multiplicationMatrix i j =
      (if Nat.land j.val 105 = 0 ∧ Nat.lor j.val 105 = i.val then 1 else 0) +
      (if Nat.land j.val 165 = 0 ∧ Nat.lor j.val 165 = i.val then 1 else 0) +
      (if Nat.land j.val 178 = 0 ∧ Nat.lor j.val 178 = i.val then 1 else 0) +
      (if Nat.land j.val 204 = 0 ∧ Nat.lor j.val 204 = i.val then 1 else 0) := by
  let c0 := Nat.land j.val 105 = 0 ∧ Nat.lor j.val 105 = i.val
  let c1 := Nat.land j.val 165 = 0 ∧ Nat.lor j.val 165 = i.val
  let c2 := Nat.land j.val 178 = 0 ∧ Nat.lor j.val 178 = i.val
  let c3 := Nat.land j.val 204 = 0 ∧ Nat.lor j.val 204 = i.val
  have hout : i.val ∈ outputs j ↔ c0 ∨ c1 ∨ c2 ∨ c3 := by
    simp [outputs, c0, c1, c2, c3, and_comm]
    constructor
    · rintro ⟨a, heq, hland, hcases⟩
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hland, heq⟩
      · exact Or.inr (Or.inl ⟨hland, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))
      · exact Or.inr (Or.inr (Or.inr (⟨hland, heq⟩)))
    · rintro (⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩)
      · exact ⟨105, heq, hland, Or.inl rfl⟩
      · exact ⟨165, heq, hland, Or.inr (Or.inl rfl)⟩
      · exact ⟨178, heq, hland, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨204, heq, hland, Or.inr (Or.inr (Or.inr (rfl)))⟩
  have h01 : ¬(c0 ∧ c1) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 1 (by decide) ha hc (hb.trans hd.symm)
  have h02 : ¬(c0 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 2 (by decide) ha hc (hb.trans hd.symm)
  have h03 : ¬(c0 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 3 (by decide) ha hc (hb.trans hd.symm)
  have h12 : ¬(c1 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 2 (by decide) ha hc (hb.trans hd.symm)
  have h13 : ¬(c1 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 3 (by decide) ha hc (hb.trans hd.symm)
  have h23 : ¬(c2 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 3 (by decide) ha hc (hb.trans hd.symm)
  simp only [multiplicationMatrix, hout]
  change (if c0 ∨ c1 ∨ c2 ∨ c3 then (1 : F2) else 0) =
      (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
  by_cases h0 : c0
  · simp_all
  by_cases h1 : c1
  · simp_all
  by_cases h2 : c2
  · simp_all
  by_cases h3 : c3
  · simp_all
  simp_all

theorem dual_mask_complements :
    (({51, 77, 90, 150} : Finset Nat).image (fun n => Nat.xor 255 n)) = {105, 165, 178, 204} := by decide

private theorem classify_columns (j : Fin 256) :
    match chooseRepresentative j with
    | none => outputs j = ∅
    | some k => outputs j = outputs (representatives k) := by
  have hc : ∀ j : Fin 256, classValid j = true := by decide
  cases h : chooseRepresentative j with
  | none => simpa [classValid, h] using hc j
  | some k => simpa [classValid, h] using hc j

/-- The indicated square-zero quartic has multiplication rank exactly 38.
    The matrix is specified in the squarefree monomial basis above. -/
theorem multiplication_rank_38 : multiplicationMatrix.rank = 38 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := multiplicationMatrix.submatrix pivotRows representatives
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 38 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hlo : 38 ≤ multiplicationMatrix.rank := by
    have h := Matrix.rank_submatrix_le multiplicationMatrix pivotRows representatives
    change N.rank ≤ multiplicationMatrix.rank at h
    rwa [hrank] at h
  have hspan (j : Fin 256) :
      multiplicationMatrix.col j ∈ Submodule.span F2
        (Set.range (fun k : Fin 38 => multiplicationMatrix.col (representatives k))) := by
    cases hc : chooseRepresentative j with
    | none =>
        have hz := classify_columns j
        simp only [hc] at hz
        have hcol : multiplicationMatrix.col j = 0 := by
          funext i
          simp [Matrix.col, multiplicationMatrix, hz]
        rw [hcol]
        exact Submodule.zero_mem _
    | some k =>
        have he := classify_columns j
        simp only [hc] at he
        have hcol : multiplicationMatrix.col j = multiplicationMatrix.col (representatives k) := by
          funext i
          simp [Matrix.col, multiplicationMatrix, he]
        rw [hcol]
        exact Submodule.subset_span ⟨k, rfl⟩
  have hhi : multiplicationMatrix.rank ≤ 38 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank F2 (Submodule.span F2
          (Set.range (fun k : Fin 38 => multiplicationMatrix.col (representatives k)))) := by
        refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      _ ≤ 38 := by
        simpa only [Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := F2)
            (fun k : Fin 38 => multiplicationMatrix.col (representatives k)))
  exact le_antisymm hhi hlo

end P07FullWitness38

namespace P07Witnesses38

theorem witness38_contraction_injective : Function.Injective witness38ContractionLinear := by
  intro x y h
  change (fun t => witness38Contraction x t) = (fun t => witness38Contraction y t) at h
  have h0 : x 0 = y 0 := by
    have hc := congrFun h ⟨50, by decide⟩
    have hb : Nat.testBit 50 0 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h1 : x 1 = y 1 := by
    have hc := congrFun h ⟨49, by decide⟩
    have hb : Nat.testBit 49 1 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h2 : x 2 = y 2 := by
    have hc := congrFun h ⟨73, by decide⟩
    have hb : Nat.testBit 73 2 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h3 : x 3 = y 3 := by
    have hc := congrFun h ⟨69, by decide⟩
    have hb : Nat.testBit 69 3 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h4 : x 4 = y 4 := by
    have hc := congrFun h ⟨35, by decide⟩
    have hb : Nat.testBit 35 4 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h5 : x 5 = y 5 := by
    have hc := congrFun h ⟨19, by decide⟩
    have hb : Nat.testBit 19 5 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h6 : x 6 = y 6 := by
    have hc := congrFun h ⟨13, by decide⟩
    have hb : Nat.testBit 13 6 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  have h7 : x 7 = y 7 := by
    have hc := congrFun h ⟨22, by decide⟩
    have hb : Nat.testBit 22 7 = false := by decide
    simpa [witness38Contraction, witness38Terms, Fin.sum_univ_succ, hb] using hc
  funext i
  fin_cases i <;> assumption

theorem witness38_contraction_rank :
    Module.finrank (ZMod 2) (LinearMap.range witness38ContractionLinear) = 8 := by
  rw [LinearMap.finrank_range_of_inj witness38_contraction_injective]
  exact Module.finrank_fin_fun (ZMod 2)
end P07Witnesses38

theorem solution :
  (∀ i j : Fin 256, P07FullWitness38.multiplicationMatrix i j =
      (if Nat.land j.val 105 = 0 ∧ Nat.lor j.val 105 = i.val then 1 else 0) +
      (if Nat.land j.val 165 = 0 ∧ Nat.lor j.val 165 = i.val then 1 else 0) +
      (if Nat.land j.val 178 = 0 ∧ Nat.lor j.val 178 = i.val then 1 else 0) +
      (if Nat.land j.val 204 = 0 ∧ Nat.lor j.val 204 = i.val then 1 else 0)) ∧
  P07FullWitness38.multiplicationMatrix.rank = 38 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses38.witness38ContractionLinear) = 8 := by
  exact ⟨P07FullWitness38.multiplication_coefficient,
    P07FullWitness38.multiplication_rank_38,
    P07Witnesses38.witness38_contraction_rank⟩

#print axioms solution
