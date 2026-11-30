-- Prove2me | solution 1 for ChvatalOneHard398.SAT.theorem_26_queryDecoder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:10:53.801485+00:00
-- url     : https://prove2.me/submissions/c2385a94-dbd8-4fc4-ab60-837880a3be8c

import Mathlib
import Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
import Theorems.hex_f7.hex_d3.Thm_ChvatalOneHard398_SAT_Dec_dec_correct
import Theorems.hex_00.hex_6a.Thm_ChvatalOneHard398_SAT_Dec_decNext_polyTime
import Theorems.hex_49.hex_be.Thm_ChvatalOneHard398_SAT_proposition_16
import Theorems.hex_8a.hex_82.Thm_ChvatalOneHard398_SAT_Bridge_poly_of_polyTime
open ChvatalOneHard398.SAT OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem solution
    (f : RoundInput → RoundData)
    (hf : PolyTime encRoundInput encRoundData f)
    (hf_correct : ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 →
      Real.sqrt x.1.n < (x.2 : ℝ) → RoundCorrect x (f x)) :
    ∃ (A : OracleAlg BDDInput Formula (List ℚ)) (rounds : Polynomial ℕ),
      IsPolyOracle encBDD encFormula encOutput A rounds ∧
      SolvesBDDWith A rounds ThinQuery ∧
      ∀ orc x, ∀ F ∈ (oracleRun A orc x (rounds.eval (encBDD x).length) []).queries,
        ConstructedQuery F := by
  have hP := ChvatalOneHard398.SAT.Bridge.poly_of_polyTime hf
  have hq : ∀ y, (encRoundData (f y)).length ≤
      (hP.program.sizeBound.comp (5 * Polynomial.X)).eval (encRoundInput y).length := by
    intro y
    have h := hP.program.length_bound (⟨y⟩ : ChvatalOneHard398.SAT.Bridge.Coded encRoundInput)
    change (encodeList ChvatalOneHard398.SAT.Bridge.symCode (encRoundData (f y))).length ≤
      hP.program.sizeBound.eval (encodeList ChvatalOneHard398.SAT.Bridge.symCode (encRoundInput y)).length at h
    rw [ChvatalOneHard398.SAT.Codec.symWord_enc_length, ChvatalOneHard398.SAT.Codec.symWord_enc_length] at h
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  obtain ⟨N0, h1, h2, h3⟩ := ChvatalOneHard398.SAT.Dec.dec_correct f hf_correct
    (fun a ha => (proposition_16.2 a ha).2.2.1) _ hq
  exact ⟨ChvatalOneHard398.SAT.Dec.decAlg N0 f, _,
    ⟨ChvatalOneHard398.SAT.Dec.decNext_polyTime N0 f hf, h1⟩, h2, h3⟩
