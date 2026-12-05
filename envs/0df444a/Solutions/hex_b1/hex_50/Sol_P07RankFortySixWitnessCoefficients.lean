-- Prove2me | solution 1 for P07RankFortySixWitnessCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:29:31.223767+00:00
-- url     : https://prove2.me/submissions/b12e744c-2c00-4522-b0ae-d67d29f95157

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07MaxWitness
private theorem output_distinct : ∀ (j : Fin 256) (a b : Fin 9), a ≠ b →
    Nat.land j.val (terms a) = 0 → Nat.land j.val (terms b) = 0 →
    Nat.lor j.val (terms a) ≠ Nat.lor j.val (terms b) := by decide

theorem multiplication_coefficient (i j : Fin 256) :
    M i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val then 1 else 0) +
      (if Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val then 1 else 0) +
      (if Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val then 1 else 0) +
      (if Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val then 1 else 0) +
      (if Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0) := by
  let c0 := Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val
  let c1 := Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val
  let c2 := Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val
  let c3 := Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val
  let c4 := Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val
  let c5 := Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val
  let c6 := Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val
  let c7 := Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val
  let c8 := Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val
  have hout : i.val ∈ outputs j ↔ c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 ∨ c5 ∨ c6 ∨ c7 ∨ c8 := by
    simp [outputs, c0, c1, c2, c3, c4, c5, c6, c7, c8, and_comm]
    constructor
    · rintro ⟨a, heq, hland, hcases⟩
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hland, heq⟩
      · exact Or.inr (Or.inl ⟨hland, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hland, heq⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hland, heq⟩))))))))
    · rintro (⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩ | ⟨hland, heq⟩)
      · exact ⟨15, heq, hland, Or.inl rfl⟩
      · exact ⟨108, heq, hland, Or.inr (Or.inl rfl)⟩
      · exact ⟨114, heq, hland, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨149, heq, hland, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨154, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact ⟨198, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
      · exact ⟨212, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
      · exact ⟨225, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
      · exact ⟨240, heq, hland, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))⟩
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
  have h05 : ¬(c0 ∧ c5) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 5 (by decide) ha hc (hb.trans hd.symm)
  have h06 : ¬(c0 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 6 (by decide) ha hc (hb.trans hd.symm)
  have h07 : ¬(c0 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 7 (by decide) ha hc (hb.trans hd.symm)
  have h08 : ¬(c0 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 0 8 (by decide) ha hc (hb.trans hd.symm)
  have h12 : ¬(c1 ∧ c2) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 2 (by decide) ha hc (hb.trans hd.symm)
  have h13 : ¬(c1 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 3 (by decide) ha hc (hb.trans hd.symm)
  have h14 : ¬(c1 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 4 (by decide) ha hc (hb.trans hd.symm)
  have h15 : ¬(c1 ∧ c5) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 5 (by decide) ha hc (hb.trans hd.symm)
  have h16 : ¬(c1 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 6 (by decide) ha hc (hb.trans hd.symm)
  have h17 : ¬(c1 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 7 (by decide) ha hc (hb.trans hd.symm)
  have h18 : ¬(c1 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 1 8 (by decide) ha hc (hb.trans hd.symm)
  have h23 : ¬(c2 ∧ c3) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 3 (by decide) ha hc (hb.trans hd.symm)
  have h24 : ¬(c2 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 4 (by decide) ha hc (hb.trans hd.symm)
  have h25 : ¬(c2 ∧ c5) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 5 (by decide) ha hc (hb.trans hd.symm)
  have h26 : ¬(c2 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 6 (by decide) ha hc (hb.trans hd.symm)
  have h27 : ¬(c2 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 7 (by decide) ha hc (hb.trans hd.symm)
  have h28 : ¬(c2 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 2 8 (by decide) ha hc (hb.trans hd.symm)
  have h34 : ¬(c3 ∧ c4) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 4 (by decide) ha hc (hb.trans hd.symm)
  have h35 : ¬(c3 ∧ c5) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 5 (by decide) ha hc (hb.trans hd.symm)
  have h36 : ¬(c3 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 6 (by decide) ha hc (hb.trans hd.symm)
  have h37 : ¬(c3 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 7 (by decide) ha hc (hb.trans hd.symm)
  have h38 : ¬(c3 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 3 8 (by decide) ha hc (hb.trans hd.symm)
  have h45 : ¬(c4 ∧ c5) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 4 5 (by decide) ha hc (hb.trans hd.symm)
  have h46 : ¬(c4 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 4 6 (by decide) ha hc (hb.trans hd.symm)
  have h47 : ¬(c4 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 4 7 (by decide) ha hc (hb.trans hd.symm)
  have h48 : ¬(c4 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 4 8 (by decide) ha hc (hb.trans hd.symm)
  have h56 : ¬(c5 ∧ c6) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 5 6 (by decide) ha hc (hb.trans hd.symm)
  have h57 : ¬(c5 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 5 7 (by decide) ha hc (hb.trans hd.symm)
  have h58 : ¬(c5 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 5 8 (by decide) ha hc (hb.trans hd.symm)
  have h67 : ¬(c6 ∧ c7) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 6 7 (by decide) ha hc (hb.trans hd.symm)
  have h68 : ¬(c6 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 6 8 (by decide) ha hc (hb.trans hd.symm)
  have h78 : ¬(c7 ∧ c8) := by
    rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact output_distinct j 7 8 (by decide) ha hc (hb.trans hd.symm)
  simp only [M, hout]
  change (if c0 ∨ c1 ∨ c2 ∨ c3 ∨ c4 ∨ c5 ∨ c6 ∨ c7 ∨ c8 then (1 : F2) else 0) =
      (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) + (if c4 then 1 else 0) + (if c5 then 1 else 0) + (if c6 then 1 else 0) + (if c7 then 1 else 0) + (if c8 then 1 else 0)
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
  by_cases h5 : c5
  · simp_all
  by_cases h6 : c6
  · simp_all
  by_cases h7 : c7
  · simp_all
  by_cases h8 : c8
  · simp_all
  simp_all

theorem dual_mask_complements :
    (({15, 30, 43, 57, 101, 106, 141, 147, 240} : Finset Nat).image (fun n => Nat.xor 255 n)) = {15, 108, 114, 149, 154, 198, 212, 225, 240} := by decide
end P07MaxWitness

namespace P07Witnesses46

theorem witness46_contraction_injective : Function.Injective witness46ContractionLinear := by
  intro x y h
  change (fun t => witness46Contraction x t) = (fun t => witness46Contraction y t) at h
  have h0 : x 0 = y 0 := by
    have hc := congrFun h ⟨146, by decide⟩
    have hb : Nat.testBit 146 0 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h1 : x 1 = y 1 := by
    have hc := congrFun h ⟨145, by decide⟩
    have hb : Nat.testBit 145 1 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h2 : x 2 = y 2 := by
    have hc := congrFun h ⟨137, by decide⟩
    have hb : Nat.testBit 137 2 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h3 : x 3 = y 3 := by
    have hc := congrFun h ⟨7, by decide⟩
    have hb : Nat.testBit 7 3 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h4 : x 4 = y 4 := by
    have hc := congrFun h ⟨131, by decide⟩
    have hb : Nat.testBit 131 4 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h5 : x 5 = y 5 := by
    have hc := congrFun h ⟨69, by decide⟩
    have hb : Nat.testBit 69 5 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h6 : x 6 = y 6 := by
    have hc := congrFun h ⟨37, by decide⟩
    have hb : Nat.testBit 37 6 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  have h7 : x 7 = y 7 := by
    have hc := congrFun h ⟨19, by decide⟩
    have hb : Nat.testBit 19 7 = false := by decide
    simpa [witness46Contraction, witness46Terms, Fin.sum_univ_succ, hb] using hc
  funext i
  fin_cases i <;> assumption

theorem witness46_contraction_rank :
    Module.finrank (ZMod 2) (LinearMap.range witness46ContractionLinear) = 8 := by
  rw [LinearMap.finrank_range_of_inj witness46_contraction_injective]
  exact Module.finrank_fin_fun (ZMod 2)
end P07Witnesses46

theorem solution :
  (∀ i j : Fin 256, P07MaxWitness.M i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val then 1 else 0) +
      (if Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val then 1 else 0) +
      (if Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val then 1 else 0) +
      (if Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val then 1 else 0) +
      (if Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses46.witness46ContractionLinear) = 8 := by
  exact ⟨P07MaxWitness.multiplication_coefficient, P07Witnesses46.witness46_contraction_rank⟩

#print axioms solution
