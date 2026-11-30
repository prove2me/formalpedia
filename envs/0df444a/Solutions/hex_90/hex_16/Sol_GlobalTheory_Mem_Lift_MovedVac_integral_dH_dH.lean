-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.MovedVac.integral_dH_dH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:48.624116+00:00
-- url     : https://prove2.me/submissions/03e85e66-c17d-476d-9507-43a5a3e3672b

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtLineDH
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedVacuumDeriv
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_Mem_Lift_MovedVac_omL_self
import Theorems.hex_0f.hex_39.Thm_P2M_GlobalTheory_Mem_Lift_MovedVac_calc__f9f333282ade
import Theorems.hex_14.hex_1b.Thm_GlobalTheory_Mem_Lift_MovedVac_integrable_dH
import Theorems.hex_74.hex_24.Thm_GlobalTheory_Mem_Lift_MovedVac_integrable_dH_dH
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_Mem_Lift_dH_integral
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_Mem_Lift_dH_smul
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_RealWeil_Osc_good_proj
import Theorems.hex_67.hex_6c.Thm_GlobalTheory_RealWeil_Osc_sm_smul
import Theorems.hex_69.hex_9b.Thm_GlobalTheory_RealWeil_proj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.MovedVac
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B}
set_option linter.unusedSectionVars false
namespace GlobalTheory.Mem.Lift.MovedVac
theorem _root_.solution (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) {f : B} (hf : Sm ρ f) (p q : V) :
    ∫ u, gau u • dH ρ p (dH ρ q (ρ u f)) = dH ρ p (dH ρ q (proj h f)) := by
  have c1 := calc' hJ h hf
  have sP : Sm ρ (proj h f) := (Osc.good_proj hJ h f).sm hJ
  have e1 : dH ρ q (proj h f) = ∫ u, gau u • dH ρ q (ρ u f) := by
    have := dH_integral V B (omL J) ρ (omL_self hJ) h V volume (fun u => gau u • ρ u f)
      (fun u => Osc.sm_smul _ (c1.2.1 u)) (h.integrable f) sP q
      (by simp only [dH_smul _ _ (c1.2.1 _)]; exact integrable_dH hJ h hf q)
    simpa only [dH_smul _ _ (c1.2.1 _), proj_apply] using this
  have s2 : ∀ u, Sm ρ (dH ρ q (ρ u f)) := fun u => (calc' hJ h (c1.2.1 u)).1 q
  have := dH_integral V B (omL J) ρ (omL_self hJ) h V volume (fun u => gau u • dH ρ q (ρ u f))
      (fun u => Osc.sm_smul _ (s2 u)) (integrable_dH hJ h hf q) (e1 ▸ (calc' hJ h sP).1 q) p
      (by simp only [dH_smul _ _ (s2 _)]; exact integrable_dH_dH hJ h hf p q)
  rw [e1, this]
  simp only [dH_smul _ _ (s2 _)]
end GlobalTheory.Mem.Lift.MovedVac
