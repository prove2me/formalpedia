-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.ApproximationGraph.euc_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:34:02.497852+00:00
-- url     : https://prove2.me/submissions/5fd06ba2-06b8-4b31-be81-f17dad2a54aa

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_0d.hex_92.Def_ReciprocityTheory_SemistableReduction_ApproxGraphA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
open ComplexConjugate
theorem solution {r : ℕ} (u v : Fin r → ℂ) : euc (u + v) = euc u + euc v := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
