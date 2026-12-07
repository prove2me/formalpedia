-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_zpow_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:47.745005+00:00
-- url     : https://prove2.me/submissions/e81b17f2-9536-492f-b89a-d928cc35566c

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.DerivW
namespace GlobalTheory.CompanionTheory.DInt2.DerivW
theorem _root_.solution {f : M22 → ℂ} {f' : M22 →L[ℝ] ℂ} {x : M22}
    (hf : HasFDerivAt f f' x) (n : ℤ) (h0 : f x ≠ 0) :
    HasFDerivAt (fun y => f y ^ n) ((f x ^ n * ((n : ℂ) / f x)) • f') x := by
  have h1 := (hasDerivAt_zpow n (f x) (Or.inl h0)).comp_hasFDerivAt x hf
  have e : (n : ℂ) * f x ^ (n - 1) = f x ^ n * ((n : ℂ) / f x) := by
    rw [zpow_sub_one₀ h0]
    field_simp
  rw [e] at h1
  exact h1
end GlobalTheory.CompanionTheory.DInt2.DerivW
