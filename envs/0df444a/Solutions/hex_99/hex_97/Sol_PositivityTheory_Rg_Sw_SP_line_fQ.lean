-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.line_fQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:12.428821+00:00
-- url     : https://prove2.me/submissions/73c961d6-f43a-4571-849d-4174c6450498

import Mathlib
import Definitions.hex_9a.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeB
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Theorems.hex_74.hex_4c.Thm_PositivityTheory_Rg_Sw_SP_hasDerivAt_evQ
import Theorems.hex_cf.hex_1c.Thm_PositivityTheory_Rg_Sw_SP_sum_bool_fin
import Theorems.hex_94.hex_96.Thm_PositivityTheory_Rg_Sw_SP_evQ_add
import Theorems.hex_ff.hex_a5.Thm_PositivityTheory_Rg_Sw_SP_evQ_derPart
import Theorems.hex_5b.hex_5b.Thm_PositivityTheory_Rg_Sw_SP_evQ_multPart
import Theorems.hex_4f.hex_8b.Thm_PositivityTheory_Rg_Sw_SP_hCls
import Theorems.hex_85.hex_65.Thm_PositivityTheory_Rg_Sw_SP_opH_eq
import Theorems.hex_39.hex_cf.Thm_PositivityTheory_Rg_Sw_SP_sandwich_eU
import Theorems.hex_d8.hex_5e.Thm_PositivityTheory_Rg_Sw_SP_trace_eU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution (s : ℂ) (hs : s = 1 ∨ s = -1) (z : ℂ) (m : ℕ) (Q : Fm n) (x : MC n) (hx : x ∈ OmS s) (k l : Fin n) :
    HasDerivAt (fun t : ℂ => fQ s z m Q (x + t • eU k l)) (fQ s z m (opD s m k l Q) x) 0 := by
  have h1 := hCls n s hs z m x (eU k l) hx
  have h2 := hasDerivAt_evQ s z x hx k l Q
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  simp only [fQ, opD, LinearMap.add_apply, opH_eq, evQ_add, evQ_multPart, evQ_derPart, trace_eU, sum_bool_fin, gD,
    Bool.false_eq_true, if_false, if_true, Matrix.smul_apply, sandwich_eU, smul_eq_mul, cB, alB, vals,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, zero_smul, add_zero]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  ring_nf
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    ring
end PositivityTheory.Rg.Sw.SP
