-- Prove2me | solution 1 for P07EffectiveEightRankThirty
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T14:45:56.801481+00:00
-- url     : https://prove2.me/submissions/2b8ec60c-dc23-42d2-a038-5e6a40d3932e

import Definitions.hex_76.hex_0b.Def_P07Effective8Rank30
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FullWitness
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Distinct surviving terms cannot contribute the same output monomial. -/
private theorem outputs_pairwise_distinct : ∀ j : Fin 256,
    (Nat.land j.val 23 = 0 → Nat.land j.val 232 = 0 →
      Nat.lor j.val 23 ≠ Nat.lor j.val 232) ∧
    (Nat.land j.val 23 = 0 → Nat.land j.val 240 = 0 →
      Nat.lor j.val 23 ≠ Nat.lor j.val 240) ∧
    (Nat.land j.val 232 = 0 → Nat.land j.val 240 = 0 →
      Nat.lor j.val 232 ≠ Nat.lor j.val 240) := by
  decide

/-- The support definition is the actual sum of the three squarefree product
    coefficients over F₂, including the zero-square rule. -/
theorem multiplication_coefficient (i j : Fin 256) :
    multiplicationMatrix i j =
      (if Nat.land j.val 23 = 0 ∧ Nat.lor j.val 23 = i.val then 1 else 0) +
      (if Nat.land j.val 232 = 0 ∧ Nat.lor j.val 232 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0) := by
  let c1 := Nat.land j.val 23 = 0 ∧ Nat.lor j.val 23 = i.val
  let c2 := Nat.land j.val 232 = 0 ∧ Nat.lor j.val 232 = i.val
  let c3 := Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val
  have hout : i.val ∈ outputs j ↔ c1 ∨ c2 ∨ c3 := by
    simp [outputs, c1, c2, c3, and_comm]
    constructor
    · rintro ⟨a, heq, hland, hcases⟩
      rcases hcases with rfl | rfl | rfl
      · exact Or.inl ⟨hland, heq⟩
      · exact Or.inr (Or.inl ⟨hland, heq⟩)
      · exact Or.inr (Or.inr ⟨hland, heq⟩)
    · rintro (⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩)
      · exact ⟨23, heq, hland, Or.inl rfl⟩
      · exact ⟨232, heq, hland, Or.inr (Or.inl rfl)⟩
      · exact ⟨240, heq, hland, Or.inr (Or.inr rfl)⟩
  have hd := outputs_pairwise_distinct j
  have h12 : ¬(c1 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩
    exact hd.1 ha hc (hb.trans hd'.symm)
  have h13 : ¬(c1 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩
    exact hd.2.1 ha hc (hb.trans hd'.symm)
  have h23 : ¬(c2 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩
    exact hd.2.2 ha hc (hb.trans hd'.symm)
  simp only [multiplicationMatrix, hout]
  change (if c1 ∨ c2 ∨ c3 then (1 : F2) else 0) =
    (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> by_cases h3 : c3 <;> simp_all

/-- The three original masks are complements of the archived dual masks. -/
theorem dual_mask_complements :
    (({15, 23, 232} : Finset Nat).image (fun n => Nat.xor 255 n)) = {23, 232, 240} := by
  decide

private theorem classify_columns (j : Fin 256) :
    match chooseRepresentative j with
    | none => outputs j = ∅
    | some k => outputs j = outputs (representatives k) := by
  have hc : ∀ j : Fin 256, classValid j = true := by decide
  cases h : chooseRepresentative j with
  | none => simpa [classValid, h] using hc j
  | some k => simpa [classValid, h] using hc j

/-- The indicated square-zero quartic has multiplication rank exactly 30.
    The matrix is specified in the squarefree monomial basis above. -/
theorem multiplication_rank_thirty : multiplicationMatrix.rank = 30 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := multiplicationMatrix.submatrix pivotRows representatives
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 30 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hlo : 30 ≤ multiplicationMatrix.rank := by
    have h := Matrix.rank_submatrix_le multiplicationMatrix pivotRows representatives
    change N.rank ≤ multiplicationMatrix.rank at h
    rwa [hrank] at h
  have hspan (j : Fin 256) :
      multiplicationMatrix.col j ∈ Submodule.span F2
        (Set.range (fun k : Fin 30 => multiplicationMatrix.col (representatives k))) := by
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
  have hhi : multiplicationMatrix.rank ≤ 30 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank F2 (Submodule.span F2
          (Set.range (fun k : Fin 30 => multiplicationMatrix.col (representatives k)))) := by
        refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      _ ≤ 30 := by
        simpa only [Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := F2)
            (fun k : Fin 30 => multiplicationMatrix.col (representatives k)))
  exact le_antisymm hhi hlo

end P07FullWitness

namespace P07Witnesses
theorem witness30_contraction_injective :
    Function.Injective witness30ContractionLinear := by
  intro x y h
  change (fun t => witness30Contraction x t) =
      (fun t => witness30Contraction y t) at h
  have h0 : x 0 = y 0 := by
    have hc := congrFun h ⟨14, by decide⟩
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ] using hc
  have h1 : x 1 = y 1 := by
    have hc := congrFun h ⟨13, by decide⟩
    have hb : Nat.testBit 13 1 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  have h2 : x 2 = y 2 := by
    have hc := congrFun h ⟨11, by decide⟩
    have hb : Nat.testBit 11 2 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  have h3 : x 3 = y 3 := by
    have hc := congrFun h ⟨224, by decide⟩
    have hb : Nat.testBit 224 3 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  have h4 : x 4 = y 4 := by
    have hc := congrFun h ⟨7, by decide⟩
    simp [witness30Contraction, witness30Terms, Fin.sum_univ_succ] at hc
    rw [h3] at hc
    exact add_left_cancel hc
  have h5 : x 5 = y 5 := by
    have hc := congrFun h ⟨200, by decide⟩
    have hb : Nat.testBit 200 5 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  have h6 : x 6 = y 6 := by
    have hc := congrFun h ⟨168, by decide⟩
    have hb : Nat.testBit 168 6 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  have h7 : x 7 = y 7 := by
    have hc := congrFun h ⟨104, by decide⟩
    have hb : Nat.testBit 104 7 = false := by decide
    simpa [witness30Contraction, witness30Terms, Fin.sum_univ_succ, hb] using hc
  funext i
  fin_cases i <;> assumption

/-- The contraction's true linear rank is eight, proved from injectivity and
the dimension of its actual eight-coordinate domain. -/
theorem witness30_contraction_rank :
    Module.finrank (ZMod 2) (LinearMap.range witness30ContractionLinear) = 8 := by
  rw [LinearMap.finrank_range_of_inj witness30_contraction_injective]
  exact Module.finrank_fin_fun (ZMod 2)

end P07Witnesses

theorem solution :
  (∀ i j : Fin 256, P07FullWitness.multiplicationMatrix i j =
    (if Nat.land j.val 23 = 0 ∧ Nat.lor j.val 23 = i.val then 1 else 0) +
    (if Nat.land j.val 232 = 0 ∧ Nat.lor j.val 232 = i.val then 1 else 0) +
    (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  P07FullWitness.multiplicationMatrix.rank = 30 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses.witness30ContractionLinear) = 8 := by
  exact ⟨P07FullWitness.multiplication_coefficient,
    P07FullWitness.multiplication_rank_thirty,
    P07Witnesses.witness30_contraction_rank⟩

#print axioms solution
