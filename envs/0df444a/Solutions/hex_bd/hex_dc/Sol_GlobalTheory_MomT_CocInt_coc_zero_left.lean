-- Prove2me | solution 1 for GlobalTheory.MomT.CocInt.coc_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:36:15.218821+00:00
-- url     : https://prove2.me/submissions/5ffe926e-6b3c-4acf-9b7d-dd84475d0da2

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CocInt
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution (z : HomE X.E a b) : coc A 0 z = 0 := by
  have h0 : emb A (0 : HomE X.E a b) = 0 := map_zero _
  simp [coc, imH, h0, Formalism.L2.Th1.H.altE]
