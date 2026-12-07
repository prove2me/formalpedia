-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LatDictZ.Z0.BR.smul_eq_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:08.234439+00:00
-- url     : https://prove2.me/submissions/d65db02b-4157-41bd-8e11-ec679ee28224

import Mathlib
import Definitions.hex_71.hex_ab.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_UnimodOfSelfDual
import Definitions.hex_bf.hex_7c.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_AlgebraMapNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDictZ Formalism.L2.SG.Pf.LatDictZ.Z0 Formalism.L2.SG.Pf.LatDictZ.Z0.BR
open ReciprocityTheory.ChartRestriction.L3 ReciprocityTheory.ChartRestriction.L3.WA PIW.AdelClassFin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
theorem solution (t : 𝓞 E) (v : Fin n → E) : t • v = (algebraMap (𝓞 E) E t) • v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
