-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.sFA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:38.975496+00:00
-- url     : https://prove2.me/submissions/439b2210-ea04-4765-971f-0729bd473d5c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
import Theorems.hex_7c.hex_95.Thm_GlobalTheory_CompanionTheory_RankinSelberg_vecMul_weyl_inv
import Theorems.hex_81.hex_aa.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
namespace GlobalTheory.CompanionTheory.RankinSelberg
theorem _root_.solution (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) :
    sFA Φ = rightTranslate (w0⁻¹ : GL (Fin 2) 𝔸[ℚ]) (adelicFourier2 ℚ Φ) := by
  funext r
  rw [rightTranslate_apply, vecMul_weyl_inv]
  rfl
end GlobalTheory.CompanionTheory.RankinSelberg
