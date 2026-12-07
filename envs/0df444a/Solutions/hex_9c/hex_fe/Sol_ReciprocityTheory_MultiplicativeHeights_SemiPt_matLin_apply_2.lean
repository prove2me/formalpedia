-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.SemiPt.matLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:58.371938+00:00
-- url     : https://prove2.me/submissions/0b4e2bbf-05fd-4b26-af66-6ad1510ac26d

import Definitions.hex_f0.hex_ee.Def_ReciprocityTheory_SemistableReduction_SemiDegG
import Definitions.hex_ba.hex_4a.Def_ReciprocityTheory_SemistableReduction_SemiDegT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder
theorem solution {K : Type} [Field K] [NumberField K] {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) K) (x : Fin r → K) : matLin Q x = Q *ᵥ x := by 
  rfl
