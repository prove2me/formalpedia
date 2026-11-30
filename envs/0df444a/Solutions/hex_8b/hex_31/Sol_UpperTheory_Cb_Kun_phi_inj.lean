-- Prove2me | solution 1 for UpperTheory.Cb.Kun.phi_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:42.080503+00:00
-- url     : https://prove2.me/submissions/6785f11a-5288-4b4d-8d2b-59d304a9358c

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_a1.hex_e4.Thm_P2M_UpperTheory_Cb_Kun_Gr_ext__d07cda7f2ec2
import Theorems.hex_33.hex_4c.Thm_UpperTheory_Cb_Kun_phi_tmul
import Theorems.hex_c6.hex_c9.Thm_UpperTheory_Cb_Kun_rL_val
import Theorems.hex_9e.hex_c7.Thm_UpperTheory_Cb_Kun_sum_iL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (h : Disjoint₂ μ A B) : Function.Injective (phi μ A B) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have ev : ∀ I J, (TensorProduct.lift (μ.compl₁₂ (A I).subtype (B J).subtype)) ∘ₗ TensorProduct.map (rL A I) (rL B J) =
      LinearMap.proj (I, J) ∘ₗ phi μ A B := by
    intro I J
    refine TensorProduct.ext' fun a b => ?_
    simp [phi_tmul, boxC, rL_val]
  have step : ∀ I J, TensorProduct.map (rL A I) (rL B J) t = 0 := by
    intro I J
    apply h I J
    have := LinearMap.congr_fun (ev I J) t
    simp only [LinearMap.comp_apply, ht] at this
    simpa using this
  have tot : (∑ I, ∑ J, TensorProduct.map (iL A I) (iL B J) ∘ₗ TensorProduct.map (rL A I) (rL B J)) =
      (LinearMap.id : coch A ⊗[k] coch B →ₗ[k] coch A ⊗[k] coch B) := by
    refine TensorProduct.ext' fun a b => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_iL]
  have := LinearMap.congr_fun tot t
  rw [LinearMap.id_apply] at this
  rw [← this]
  simp [LinearMap.sum_apply, step]
end UpperTheory.Cb.Kun
