-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.La_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:17:15.870329+00:00
-- url     : https://prove2.me/submissions/119439be-ac99-48c7-8338-4f09c21ab150

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_29.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_finite_mat
import Theorems.hex_15.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_La_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits MeasureTheory
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
theorem _root_.solution {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (hA : admitted D N N' L L')
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hδ : δ ≠ 0) (r : ℝ) :
    {x | x ∈ La D (tor0 D cc δ) L L' ∧ ‖x‖ ≤ r}.Finite := by
  obtain ⟨M, hM, hle⟩ := La_upper D L L' hA cc δ
  have hu : (δ / M : ℂ) ≠ 0 := div_ne_zero hδ (by exact_mod_cast hM)
  refine ((finite_mat D N N' (r / ‖(δ / M : ℂ)‖)).image
    (Phi D (N := N) (N' := N') (δ / M))).subset ?_
  rintro x ⟨hx, hxr⟩
  obtain ⟨A, rfl⟩ := hle hx
  refine ⟨A, fun τ i j => ?_, rfl⟩
  have h2 : ‖Phi D (N := N) (N' := N') (δ / M) A τ i j‖ ≤ r :=
    ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_le_pi_norm _ τ))).trans hxr
  change ‖(δ / M : ℂ) * embT D τ (A i j : D.host.E)‖ ≤ r at h2
  rw [norm_mul] at h2
  rw [le_div_iff₀ (norm_pos_iff.2 hu), mul_comm]
  exact h2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
