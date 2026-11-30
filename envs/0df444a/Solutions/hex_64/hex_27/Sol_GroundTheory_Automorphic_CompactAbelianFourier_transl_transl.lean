-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.transl_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:05.826474+00:00
-- url     : https://prove2.me/submissions/be46a425-51ff-4510-836f-c03deeca2433

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_aa.hex_3f.Thm_GroundTheory_Automorphic_CompactAbelianFourier_coeFn_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (h h' : C) (f : Lp ℂ 2 μ) :
    transl μ h (transl μ h' f) = transl μ h' (transl μ h f) := by
  have e1 : (transl μ h (transl μ h' f) : C → ℂ) =ᵐ[μ] fun x => f (h' * (h * x)) := by
    filter_upwards [coeFn_transl μ h (transl μ h' f),
      (measurePreserving_mul_left μ h).quasiMeasurePreserving.ae_eq_comp (coeFn_transl μ h' f)]
      with x h1 h2
    rw [h1]
    exact h2
  have e2 : (transl μ h' (transl μ h f) : C → ℂ) =ᵐ[μ] fun x => f (h * (h' * x)) := by
    filter_upwards [coeFn_transl μ h' (transl μ h f),
      (measurePreserving_mul_left μ h').quasiMeasurePreserving.ae_eq_comp (coeFn_transl μ h f)]
      with x h1 h2
    rw [h1]
    exact h2
  refine Lp.ext (e1.trans (e2.trans (Eventually.of_forall fun x => ?_)).symm)
  simp only [mul_left_comm h h']
end GroundTheory.Automorphic.CompactAbelianFourier
