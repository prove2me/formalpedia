-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.isRelStab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:51:30.898249+00:00
-- url     : https://prove2.me/submissions/96c7bed5-eeb2-4548-923c-e2e161680ea4

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Theorems.hex_a2.hex_4d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_inv
import Theorems.hex_fc.hex_c1.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mem_RStab_iff
import Theorems.hex_38.hex_2c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mul
import Theorems.hex_9f.hex_b5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_psi_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r) (hz : inWb k r L.z) (hz' : inWb k r L.z')
    (e1 : L₁.z = (τ : ℂ) • L.z) (e2 : L₁.z' = (τ : ℂ) • L.z') (e3 : L₁.c = (κ : ℂ) * L.c) (g : Mx k r) :
    IsRelStab L₁ (cj k r κ τ g) ↔ IsRelStab L g := by
  unfold IsRelStab
  rw [e1, e2, e3]
  constructor
  · intro h a ha
    have := h (cj k r κ τ a) ((cj_mem_RStab_iff hκ hτ g a).mpr ha)
    rwa [← cj_inv hκ hτ, ← cj_mul hκ hτ, ← cj_mul hκ hτ, psi_cj hκ hτ hz, psi_cj hκ hτ hz'] at this
  · intro h a₁ ha₁
    have ha : cjI k r κ τ a₁ ∈ RStab k r g := by
      rw [← cj_mem_RStab_iff hκ hτ g, cj_cjI hκ hτ]; exact ha₁
    have := h _ ha
    rw [← cj_cjI hκ hτ a₁, ← cj_inv hκ hτ, ← cj_mul hκ hτ, ← cj_mul hκ hτ, psi_cj hκ hτ hz, psi_cj hκ hτ hz']
    exact this
end Formalism.MainNotions.FrameBoundFromBesselTorus
