-- Prove2me | solution 1 for DixJac.not_jacobianConjectureProp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:31.624641+00:00
-- url     : https://prove2.me/submissions/9a44a568-a5c7-4757-abd4-9695c5817a0d

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
public import Theorems.hex_fa.hex_70.Thm_DixJac_det_jacobian_padG
public import Theorems.hex_f4.hex_fe.Thm_DixJac_aeval_padG
public import Theorems.hex_84.hex_e1.Thm_DixJac_RegularFunction_comp_aeval
public import Theorems.hex_c9.hex_0c.Thm_DixJac_aeval_cG_eq
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}
namespace DixJac
theorem _root_.solution (hn : 3 ≤ n) : ¬ JacobianConjectureProp K (Fin n) := by
  intro h
  obtain ⟨H, -, hGH⟩ := h (padG (K := K) hn) (by rw [det_jacobian_padG]; exact isUnit_one)
  have hleft : Function.LeftInverse (H.aeval (S₁ := K)) ((padG (K := K) hn).aeval) := fun a => by
    rw [← MvPolynomial.RegularFunction.comp_aeval, hGH]
    funext t
    simp [MvPolynomial.RegularFunction.aeval, MvPolynomial.RegularFunction.id]
  have heq : (padG (K := K) hn).aeval (padPoint hn (![1, 0, 1] : Fin 3 → K)) =
      (padG (K := K) hn).aeval (padPoint hn (![0, 3, -71] : Fin 3 → K)) := by
    funext i
    obtain ⟨u, rfl⟩ := (padEquiv hn).surjective i
    rw [aeval_padG, aeval_padG, aeval_cG_eq]
  have h1 := congrFun (hleft.injective heq) (padEquiv hn (Sum.inl 0))
  simp [padPoint] at h1
end DixJac
