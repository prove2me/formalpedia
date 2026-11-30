-- Prove2me | solution 1 for PI.BICNZ.lim_pi_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:39.397438+00:00
-- url     : https://prove2.me/submissions/40ad060c-52d1-4781-bf4f-f90242024131

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_dc.hex_4d.Thm_Formalism_QuantumDeterminants_BesselUnitaryEquiv_rep_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}
namespace PI.BICNZ
theorem _root_.solution {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] {U : Set (Mat k r)}
    {π : Mat k r → (Wp →L[ℂ] Wp)} (hπ : IsCRepOn U π) (hu : ∀ h ∈ U, ∀ v, ‖π h v‖ = ‖v‖)
    {H : Mat k r} (hH : H ∈ U) (hHi : H⁻¹ ∈ U) (hHu : IsUnit H.det) (ξ : Wp) :
    ⟪π H⁻¹ ξ, ξ⟫_ℂ = ⟪ξ, π H ξ⟫_ℂ := by
  let I : Wp →ₗᵢ[ℂ] Wp := ⟨(π H).toLinearMap, hu H hH⟩
  have h1 : π H (π H⁻¹ ξ) = ξ := BesselUnitaryEquiv.rep_inv hπ hH hHi (Matrix.mul_nonsing_inv _ hHu) ξ
  have h2 := I.inner_map_map (π H⁻¹ ξ) ξ
  change ⟪π H (π H⁻¹ ξ), π H ξ⟫_ℂ = _ at h2
  rw [h1] at h2
  exact h2.symm
end PI.BICNZ
