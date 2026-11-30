-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ChartInv.isOpen_alt_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T14:40:04.250226+00:00
-- url     : https://prove2.me/submissions/86526e21-8e64-4142-8c84-87f88c2f8416

import Mathlib
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_6f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionLocalChartPolynomial
import Theorems.hex_24.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_ChartInv_proj_diag_ne_zero_iff
import Theorems.hex_d3.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_proj_rep
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ChartInv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ChartInv
theorem _root_.solution (P : Ideal (MvPolynomial (Σ k, ι k) ℂ)) (p : (k : K) → ι k) :
    IsOpen (SncRes.src P p) := by
  have h : SncRes.src P p = ⋂ k, {x : SncRes.Pts P | x.1 ⟨k, (p k, p k)⟩ ≠ 0} := by
    ext x
    simp only [SncRes.src, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall_congr' fun k => ?_
    rw [← SncRes.proj_rep x]
    exact (proj_diag_ne_zero_iff _ k (p k)).symm
  rw [h]
  refine isOpen_iInter_of_finite fun k => ?_
  have hc : Continuous fun x : SncRes.Pts P => x.1 ⟨k, (p k, p k)⟩ :=
    (continuous_apply _).comp continuous_subtype_val
  exact isOpen_ne_fun hc continuous_const
end GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.ChartInv
