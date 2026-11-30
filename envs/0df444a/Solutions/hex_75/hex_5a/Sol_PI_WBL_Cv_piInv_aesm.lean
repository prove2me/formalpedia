-- Prove2me | solution 1 for PI.WBL.Cv.piInv_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:11.454387+00:00
-- url     : https://prove2.me/submissions/9d1bb307-a356-49d0-8598-73ee8ff5d2b8

import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Theorems.hex_7a.hex_ec.Thm_PI_WBL_Cv_uh_inv_eq
import Theorems.hex_32.hex_63.Thm_PI_WBL_Cv_isClosed_uw
import Theorems.hex_68.hex_1a.Thm_PI_WBL_Cv_uw_inv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.Cv
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] {π : Mx k r → (Wp →L[ℂ] Wp)} (hπc : ∀ x : Wp, ContinuousOn (fun g => π g x) (UWset k r z))
    {μW : Measure (Mt k r)} (hμ : μW {x | Matrix.of x ∉ UWset k r z} = 0) :
    AEStronglyMeasurable (fun x : Mt k r => π (Matrix.of x)⁻¹) μW := by
  have hc : Continuous (fun x : Mt k r => (Matrix.of x : Mx k r)) := continuous_id
  have hS : MeasurableSet {x : Mt k r | Matrix.of x ∈ UWset k r z} := (isClosed_uw z).measurableSet
  have hμS : μW.restrict {x : Mt k r | Matrix.of x ∈ UWset k r z} = μW :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  rw [← hμS]
  have hπ' : ContinuousOn π (UWset k r z) := continuousOn_clm_apply.mpr hπc
  have hcont : ContinuousOn (fun x : Mt k r => π (Hpk k r * (Matrix.of x)ᴴ * Hpk k r))
      {x : Mt k r | Matrix.of x ∈ UWset k r z} := by
    refine hπ'.comp (Continuous.continuousOn
      ((continuous_const.matrix_mul hc.matrix_conjTranspose).matrix_mul continuous_const)) ?_
    intro x hx
    have hx' : Matrix.of x ∈ UWset k r z := hx
    show Hpk k r * (Matrix.of x)ᴴ * Hpk k r ∈ UWset k r z
    rw [← uh_inv_eq hx'.1]
    exact uw_inv hx'
  refine (hcont.aestronglyMeasurable hS).congr ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hx' : Matrix.of x ∈ UWset k r z := hx
  show π (Hpk k r * (Matrix.of x)ᴴ * Hpk k r) = π (Matrix.of x)⁻¹
  rw [uh_inv_eq hx'.1]
end PI.WBL.Cv
