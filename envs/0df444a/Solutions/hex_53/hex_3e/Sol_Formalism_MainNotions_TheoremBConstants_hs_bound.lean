-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.hs_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:01:03.199863+00:00
-- url     : https://prove2.me/submissions/f6e61e1b-a10c-4f4b-933b-c0853f00d3e3

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_fb.hex_4f.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution {ι : Type} (s : Finset ι) (a : ι → ℂ) (x : ι → (Wq →L[ℂ] Wp)) (M : ℝ)
    (hM : ∀ i ∈ s, hsNormSq (x i) ≤ M) : hsNormSq (∑ i ∈ s, a i • x i) ≤ (∑ i ∈ s, ‖a i‖) ^ 2 * M := by
  refine (hsNormSq_sum_le s a x).trans ?_
  have h1 : ∑ i ∈ s, ‖a i‖ * hsNormSq (x i) ≤ (∑ i ∈ s, ‖a i‖) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hM i hi) (norm_nonneg _)
  calc (∑ i ∈ s, ‖a i‖) * ∑ i ∈ s, ‖a i‖ * hsNormSq (x i) ≤ (∑ i ∈ s, ‖a i‖) * ((∑ i ∈ s, ‖a i‖) * M) :=
        mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun i _ => norm_nonneg (a i))
    _ = (∑ i ∈ s, ‖a i‖) ^ 2 * M := by ring
end Formalism.MainNotions.TheoremBConstants
