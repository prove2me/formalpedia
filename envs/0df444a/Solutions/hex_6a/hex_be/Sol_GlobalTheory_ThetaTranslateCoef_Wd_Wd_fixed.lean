-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateCoef.Wd_Wd_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:06.978945+00:00
-- url     : https://prove2.me/submissions/c2599090-a0f7-41ab-b6cf-addf3d94b143

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZero
import Theorems.hex_f0.hex_c5.Thm_GlobalTheory_InertSign_Wd_Wd
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_InertSign_bc_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaTranslateCoef
namespace GlobalTheory.ThetaTranslateCoef
theorem _root_.solution (D : D7) (T : Tor D) {N N' : ℕ} (y z : VC D N N') (e : VC D N N' → ℂ)
    (he : Wd D T y e = e) : Wd D T y (Wd D T z e) = (bc D T y z / bc D T z y) • Wd D T z e := by
  have h1 := Wd_Wd D T z y e
  rw [he, add_comm] at h1
  rw [Wd_Wd]
  conv_rhs => rw [h1]
  rw [smul_smul, div_mul_cancel₀ _ (bc_ne_zero D T z y)]
end GlobalTheory.ThetaTranslateCoef
