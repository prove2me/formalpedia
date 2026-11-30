-- Prove2me | solution 1 for O3.anchorPrefixMethod_anchorSuffix_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:16.170678+00:00
-- url     : https://prove2.me/submissions/26cb6bb9-b168-4cb6-87b7-581528565b06

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_2c.hex_02.Thm_O3_anchorPrefixMethod_anchorSuffix_of_runAnchor
import Theorems.hex_8b.hex_68.Thm_O3_anchorPrefixMethod_runAnchor_of_anchorSuffix

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ)
    {fuel epoch : ℕ} {history pre : OracleTrace d} {result : RunResult d} :
    (anchorPrefixMethod d).runFuel oracle (fuel + 1)
        (.anchoring input f0 g0 G epoch) (pre ++ history) = some result ↔
      ∃ ar : AnchorResult d,
        runAnchor oracle (anchorPrefixConfig input f0 g0 G)
            fuel epoch history = some ar ∧
        result =
          { returned := ar.acceptedPoint
            queries := pre ++ ar.observations } := by
  constructor
  · exact anchorPrefixMethod_runAnchor_of_anchorSuffix oracle input f0 g0 G
  · rintro ⟨ar, har, rfl⟩
    exact anchorPrefixMethod_anchorSuffix_of_runAnchor oracle input f0 g0 G har
end O3
