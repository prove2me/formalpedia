-- Prove2me | solution 1 for GlobalTheory.MomT.CocInt.emb_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:27:51.744185+00:00
-- url     : https://prove2.me/submissions/4051b9c0-1594-4b27-9af4-d2fd33f9a3ca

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
theorem solution (x y : HomE X.E a b) : emb A (x + y) = emb A x + emb A y := by
  exact map_add (embH _ _) x y
