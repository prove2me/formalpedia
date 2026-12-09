-- Prove2me | solution 1 for RamanujanPetersson.CupDuality.weil_reciprocity_of_disjoint_support
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:18:09.280332+00:00
-- url     : https://prove2.me/submissions/d9d4471d-817f-4b8e-9421-38949bf12b4d

import Mathlib
import Definitions.hex_60.hex_bf.Def_RPLib_FX_WeilRec_001
import Definitions.hex_0c.hex_38.Def_RPLib_FX_WeilRec_002

set_option autoImplicit false

open Polynomial RamanujanPetersson

theorem solution
    (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F]
    (f g : F) (hf : f ≠ 0) (hg : g ≠ 0)
    (hdis : ∀ P : Places.Place K F, JacComplete.placeVal P g ≠ 1 → JacComplete.placeVal P f = 1) :
    CupDuality.evalD f (PlacesK.div g : Places.Divisor K F) =
      CupDuality.evalD g (PlacesK.div f : Places.Divisor K F) := by
  exact RamanujanPetersson.CupDuality.weil_recip hf hg hdis
