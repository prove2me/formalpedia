-- Prove2me | solution 1 for GlobalTheory.ChernReg.hasDerivAt_comp_derivs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:32.262149+00:00
-- url     : https://prove2.me/submissions/6fc38160-efe6-4f63-a7dd-284430c3e5a9

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}
namespace GlobalTheory.ChernReg
theorem _root_.solution {u : ℝ → V d} {m : ℕ} {G : (Fin (m + 1) → V d) → V d} {t : ℝ}
    (hd : ∀ i : Fin (m + 1), DifferentiableAt ℝ (iteratedDeriv i u) t)
    (hG : DifferentiableAt ℂ G (fun i : Fin (m + 1) => iteratedDeriv i u t)) :
    HasDerivAt (fun t => G (fun i : Fin (m + 1) => iteratedDeriv i u t))
      (fderiv ℂ G (fun i : Fin (m + 1) => iteratedDeriv i u t)
        (fun i : Fin (m + 1) => iteratedDeriv (i + 1) u t)) t := by
  have hc : HasDerivAt (fun t => fun i : Fin (m + 1) => iteratedDeriv i u t)
      (fun i : Fin (m + 1) => iteratedDeriv (i + 1) u t) t :=
    hasDerivAt_pi.2 fun i => by rw [iteratedDeriv_succ]; exact (hd i).hasDerivAt
  exact (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hc
end GlobalTheory.ChernReg
