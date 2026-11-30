-- Prove2me | solution 1 for V7.Stage1E03.ogmgStep_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:12:04.664795+00:00
-- url     : https://prove2.me/submissions/7c76a426-c9e2-493e-87fb-30b2be955025

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (n : ℕ) (oracle : PairOracle d)
    (M : ℝ) (U : Point d) (i : ℕ) :
    ogmgStep n M i (O3.ogmgState
        (O3.stage9ExecutionConfig n oracle M U) i)
      (oracle.observe (O3.ogmgState
        (O3.stage9ExecutionConfig n oracle M U) i).current) =
      O3.ogmgState (O3.stage9ExecutionConfig n oracle M U) (i + 1) := by
  rfl
end V7.Stage1E03
