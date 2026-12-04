-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.whittaker_colGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:55:30.81254+00:00
-- url     : https://prove2.me/submissions/ce7dbc4e-8c58-47f4-a565-bea907c10de1

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Theorems.hex_53.hex_33.Thm_GroundTheory_Automorphic_MultiplicityOne_partialCoeff_colGL_mul
import Theorems.hex_6d.hex_e6.Thm_GroundTheory_Automorphic_FourierWhittaker_whittaker_eq_partialCoeff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) {j : ℕ} (hj : j < n) (y : Fin j → 𝔸[K]) (g : AdelicGLn.AdelicGL K n) :
    whittaker ϕ (colGL j y * g) =
      (GroundTheory.Global.adelicChar K (pair (lastVec j) y) : ℂ) * whittaker ϕ g := by
  rw [whittaker_eq_partialCoeff_zero hc, whittaker_eq_partialCoeff_zero hc]
  exact partialCoeff_colGL_mul hl _ 0 rfl j (Nat.zero_le j) hj y g
end GroundTheory.Automorphic.MultiplicityOne
