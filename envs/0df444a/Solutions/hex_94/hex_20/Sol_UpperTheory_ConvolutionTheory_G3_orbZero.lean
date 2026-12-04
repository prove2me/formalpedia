-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.G3.orbZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:41.367365+00:00
-- url     : https://prove2.me/submissions/4d371c15-2b28-45e0-b1a5-19c6ba5bdbde

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
private theorem UpperTheory.ConvolutionTheory.G3.orbZero_avg {H : Type} [Group H] (u : H → ℂ) (hu : ∀ x, u x = 0) :
    GlobalTheory.BCT.avg u = 0 := by
  unfold GlobalTheory.BCT.avg
  rw [finsum_eq_zero_of_forall_eq_zero fun q => hu _, mul_zero]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace UpperTheory.ConvolutionTheory.G3
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.G3.OrbZero := by
  intro G _ _ θ K δ f hf
  unfold GlobalTheory.BCT.twOrb
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  rw [UpperTheory.ConvolutionTheory.G3.orbZero_avg _ fun k => hf _ ⟨_, rfl⟩, mul_zero]
end UpperTheory.ConvolutionTheory.G3
