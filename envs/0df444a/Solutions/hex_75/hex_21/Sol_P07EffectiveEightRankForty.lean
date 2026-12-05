-- Prove2me | solution 1 for P07EffectiveEightRankForty
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:20:41.725833+00:00
-- url     : https://prove2.me/submissions/b2c78b69-1341-4b77-a943-41ca79047e53

import Definitions.hex_78.hex_73.Def_P07Effective8Rank40
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FullWitness40

private theorem output_distinct : ∀ (j : Fin 256) (a b : Fin 5), a ≠ b →
    Nat.land j.val (terms a) = 0 → Nat.land j.val (terms b) = 0 →
    Nat.lor j.val (terms a) ≠ Nat.lor j.val (terms b) := by decide

theorem multiplication_coefficient (i j : Fin 256) :
    multiplicationMatrix i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 156 = 0 ∧ Nat.lor j.val 156 = i.val then 1 else 0) +
      (if Nat.land j.val 169 = 0 ∧ Nat.lor j.val 169 = i.val then 1 else 0) +
      (if Nat.land j.val 228 = 0 ∧ Nat.lor j.val 228 = i.val then 1 else 0) := by
  let c0 := Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val
  let c1 := Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val
  let c2 := Nat.land j.val 156 = 0 ∧ Nat.lor j.val 156 = i.val
  let c3 := Nat.land j.val 169 = 0 ∧ Nat.lor j.val 169 = i.val
  let c4 := Nat.land j.val 228 = 0 ∧ Nat.lor j.val 228 = i.val
  have hout : i.val ∈ outputs j ↔ c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 := by
    simp [outputs, c0, c1, c2, c3, c4, and_comm]
    constructor
    · rintro ⟨a, heq, hland, hcases⟩
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hland, heq⟩
      · exact Or.inr (Or.inl ⟨hland, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hland, heq⟩))))
    · rintro (⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩)
      · exact ⟨15, heq, hland, Or.inl rfl⟩
      · exact ⟨114, heq, hland, Or.inr (Or.inl rfl)⟩
      · exact ⟨156, heq, hland, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨169, heq, hland, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨228, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (rfl))))⟩
  have h01 : ¬(c0 ∧ c1) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 1 (by decide) ha hc (hb.trans hd.symm)
  have h02 : ¬(c0 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 2 (by decide) ha hc (hb.trans hd.symm)
  have h03 : ¬(c0 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 3 (by decide) ha hc (hb.trans hd.symm)
  have h04 : ¬(c0 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 4 (by decide) ha hc (hb.trans hd.symm)
  have h12 : ¬(c1 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 2 (by decide) ha hc (hb.trans hd.symm)
  have h13 : ¬(c1 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 3 (by decide) ha hc (hb.trans hd.symm)
  have h14 : ¬(c1 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 4 (by decide) ha hc (hb.trans hd.symm)
  have h23 : ¬(c2 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 3 (by decide) ha hc (hb.trans hd.symm)
  have h24 : ¬(c2 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 4 (by decide) ha hc (hb.trans hd.symm)
  have h34 : ¬(c3 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 4 (by decide) ha hc (hb.trans hd.symm)
  simp only [multiplicationMatrix, hout]
  change (if c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 then (1 : F2) else 0) =
      (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) + (if c4 then 1 else 0)
  by_cases h0 : c0
  · simp_all
  by_cases h1 : c1
  · simp_all
  by_cases h2 : c2
  · simp_all
  by_cases h3 : c3
  · simp_all
  by_cases h4 : c4
  · simp_all
  simp_all

theorem dual_mask_complements :
    (({27, 86, 99, 141, 240} : Finset Nat).image (fun n => Nat.xor 255 n)) = {15, 114, 156, 169, 228} := by decide

private theorem classify_columns (j : Fin 256) :
    match chooseRepresentative j with
    | none => outputs j = ∅
    | some k => outputs j = outputs (representatives k) := by
  have hc : ∀ j : Fin 256, classValid j = true := by decide
  cases h : chooseRepresentative j with
  | none => simpa [classValid, h] using hc j
  | some k => simpa [classValid, h] using hc j

/-- The indicated square-zero quartic has multiplication rank exactly 40.
    The matrix is specified in the squarefree monomial basis above. -/
theorem multiplication_rank_40 : multiplicationMatrix.rank = 40 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := multiplicationMatrix.submatrix pivotRows representatives
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 40 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hlo : 40 ≤ multiplicationMatrix.rank := by
    have h := Matrix.rank_submatrix_le multiplicationMatrix pivotRows representatives
    change N.rank ≤ multiplicationMatrix.rank at h
    rwa [hrank] at h
  have hspan (j : Fin 256) :
      multiplicationMatrix.col j ∈ Submodule.span F2
        (Set.range (fun k : Fin 40 => multiplicationMatrix.col (representatives k))) := by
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
  have hhi : multiplicationMatrix.rank ≤ 40 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank F2 (Submodule.span F2
          (Set.range (fun k : Fin 40 => multiplicationMatrix.col (representatives k)))) := by
        refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      _ ≤ 40 := by
        simpa only [Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := F2)
            (fun k : Fin 40 => multiplicationMatrix.col (representatives k)))
  exact le_antisymm hhi hlo

end P07FullWitness40

namespace P07Witnesses40

theorem witness40_contraction_injective : Function.Injective witness40ContractionLinear := by
  intro x y h
  change (fun t => witness40Contraction x t) = (fun t => witness40Contraction y t) at h
  have h0 : x 0 = y 0 := by
    have hc := congrFun h ⟨26, by decide⟩
    have hb : Nat.testBit 26 0 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h1 : x 1 = y 1 := by
    have hc := congrFun h ⟨25, by decide⟩
    have hb : Nat.testBit 25 1 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h2 : x 2 = y 2 := by
    have hc := congrFun h ⟨137, by decide⟩
    have hb : Nat.testBit 137 2 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h3 : x 3 = y 3 := by
    have hc := congrFun h ⟨19, by decide⟩
    have hb : Nat.testBit 19 3 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h4 : x 4 = y 4 := by
    have hc := congrFun h ⟨11, by decide⟩
    have hb : Nat.testBit 11 4 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h5 : x 5 = y 5 := by
    have hc := congrFun h ⟨67, by decide⟩
    have hb : Nat.testBit 67 5 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h6 : x 6 = y 6 := by
    have hc := congrFun h ⟨35, by decide⟩
    have hb : Nat.testBit 35 6 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  have h7 : x 7 = y 7 := by
    have hc := congrFun h ⟨13, by decide⟩
    have hb : Nat.testBit 13 7 = false := by decide
    simpa [witness40Contraction, witness40Terms, Fin.sum_univ_succ, hb] using hc
  funext i
  fin_cases i <;> assumption

theorem witness40_contraction_rank :
    Module.finrank (ZMod 2) (LinearMap.range witness40ContractionLinear) = 8 := by
  rw [LinearMap.finrank_range_of_inj witness40_contraction_injective]
  exact Module.finrank_fin_fun (ZMod 2)
end P07Witnesses40

theorem solution :
  (∀ i j : Fin 256, P07FullWitness40.multiplicationMatrix i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 156 = 0 ∧ Nat.lor j.val 156 = i.val then 1 else 0) +
      (if Nat.land j.val 169 = 0 ∧ Nat.lor j.val 169 = i.val then 1 else 0) +
      (if Nat.land j.val 228 = 0 ∧ Nat.lor j.val 228 = i.val then 1 else 0)) ∧
  P07FullWitness40.multiplicationMatrix.rank = 40 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses40.witness40ContractionLinear) = 8 := by
  exact ⟨P07FullWitness40.multiplication_coefficient,
    P07FullWitness40.multiplication_rank_40,
    P07Witnesses40.witness40_contraction_rank⟩

#print axioms solution
