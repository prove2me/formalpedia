-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.hasDerivAt_evQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:16.00332+00:00
-- url     : https://prove2.me/submissions/c9ed09f3-a7da-4c39-8ae5-e512eb55b562

import Mathlib
import Definitions.hex_9a.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeB
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Theorems.hex_07.hex_bf.Thm_PositivityTheory_Rg_Sw_SP_hasDerivAt_vals
import Theorems.hex_73.hex_6f.Thm_PositivityTheory_Rg_Sw_SP_hasDerivAt_eval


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
theorem _root_.solution (s z : ℂ) (x : MC n) (hx : x ∈ OmS s) (k l : Fin n) (Q : Fm n) :
    HasDerivAt (fun t : ℂ => evQ s z Q (x + t • eU k l))
      (∑ kk, evQ s z (MvPolynomial.pderiv kk Q) x * gD s x k l kk) 0 := by
  have h := hasDerivAt_eval (fun t : ℂ => vals s (x + t • eU k l)) (gD s x k l) (hasDerivAt_vals s x hx k l)
    (MvPolynomial.map (Polynomial.evalRingHom z) Q)
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun kk _ => ?_
  rw [MvPolynomial.pderiv_map]
  rfl
end PositivityTheory.Rg.Sw.SP
