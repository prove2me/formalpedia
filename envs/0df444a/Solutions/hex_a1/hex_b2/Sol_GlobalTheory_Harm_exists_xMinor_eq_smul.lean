-- Prove2me | solution 1 for GlobalTheory.Harm.exists_xMinor_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:08:58.362665+00:00
-- url     : https://prove2.me/submissions/29cc1f8a-e513-4a0e-a5f9-590c60e296fe

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_Harm_exists_det_eq_smul_of_mem_span
import Theorems.hex_c6.hex_08.Thm_GlobalTheory_Harm_mem_span_range_lead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (i : Fin p) {ε ε' : Fin p → κ → R}
    (h : ∀ a, ε a ∈ Submodule.span R (ε' '' Set.Iic a)) :
    ∃ r : R, (xMinor t i ε : Poly R T p q κ) = r • xMinor t i ε' :=
  exists_det_eq_smul_of_mem_span (A := Poly R T p q κ) (fun a => xForm t (lead i a)) (fun b => ε (lead i b))
    (fun b => ε' (lead i b)) (mem_span_range_lead h i)
end GlobalTheory.Harm
