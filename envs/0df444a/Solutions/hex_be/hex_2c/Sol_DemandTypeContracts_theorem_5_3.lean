-- Prove2me | solution 1 for DemandTypeContracts.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:57.291595+00:00
-- url     : https://prove2.me/submissions/b84d8cf6-8ff2-48fd-8e93-b9c4ad475c15

import Theorems.hex_21.hex_cc.Thm_DemandTypeContracts_theorem_5_3_correctness
import Theorems.hex_5b.hex_bf.Thm_DemandTypeContracts_theorem_5_3_implementation

open DemandTypeContracts in
theorem solution :
    (∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
        ∀ R : AlgorithmOneRun V f p, IsDemanded f p R.output) ∧
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) :=
  ⟨theorem_5_3_correctness, theorem_5_3_implementation⟩
