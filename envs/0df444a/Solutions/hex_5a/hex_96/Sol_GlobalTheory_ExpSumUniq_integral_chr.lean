-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.integral_chr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:18.771813+00:00
-- url     : https://prove2.me/submissions/e9c7fcbc-2f6f-4c73-b21c-dbb1c353e3d4

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_ExpSumUniq_chr_eq_prod
import Theorems.hex_73.hex_42.Thm_GlobalTheory_ExpSumUniq_rho_prob
import Theorems.hex_9f.hex_9b.Thm_GlobalTheory_ExpSumUniq_integral_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {N : ℕ} {R : ℝ} (hR : 0 < R) (μ : Fin N → ℝ) :
    ∫ t, chr μ t ∂(Measure.pi (fun _ : Fin N => rho R)) = ∏ j, avg R (μ j) := by
  haveI := rho_prob hR
  simp_rw [chr_eq_prod]
  rw [integral_fintype_prod_eq_prod
    (fun j (s : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((μ j : ℂ) * (s : ℂ))))]
  congr 1; ext j; rw [integral_rho hR]; rfl
end GlobalTheory.ExpSumUniq
