-- Prove2me | solution 2 for GlobalTheory.MomT.natCast_smul_eq_ring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:28:11.583027+00:00
-- url     : https://prove2.me/submissions/1fbd3c3d-4d48-4082-9bbb-1f0a806b0dd8

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT
theorem solution {E : Type} [Field E] [NumberField E] {a b : ℕ} (n : ℕ) (y : HomE E a b) :
    (n : 𝓞 E) • y = (n : E) • y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
