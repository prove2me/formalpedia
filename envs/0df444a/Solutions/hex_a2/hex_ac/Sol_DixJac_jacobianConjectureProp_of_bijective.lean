-- Prove2me | solution 1 for DixJac.jacobianConjectureProp_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:34:38.19468+00:00
-- url     : https://prove2.me/submissions/476b507d-498a-4633-bfdb-5febf9df562a

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Theorems.hex_02.hex_d3.Thm_P2M_WeylAlgebra___injective_3b142988bf65
public import Theorems.hex_41.hex_d4.Thm_P2M_WeylAlgebra_bcw_comp___6de809fc362d
public import Theorems.hex_16.hex_9b.Thm_P2M_WeylAlgebra_eq___of_commute_92213b7844a8
public import Theorems.hex_7b.hex_4e.Thm_P2M_WeylAlgebra_x_commute___c3dacaa68655
public import Theorems.hex_b4.hex_83.Thm_WeylAlgebra_bcw_of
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
open MvPolynomial WeylAlgebra JacobianConjecture
open DixJac
variable {K : Type*} [Field K] [CharZero K]
namespace DixJac
theorem _root_.solution {σ : Type*} [Fintype σ] [DecidableEq σ]
    (h : ∀ φ : WeylAlgebra K σ →ₐ[K] WeylAlgebra K σ, Function.Bijective φ) :
    JacobianConjectureProp K σ := by
  intro F hJ
  have hφ := h (bcw hJ)
  set e := AlgEquiv.ofBijective (bcw hJ) hφ
  have he : ∀ z, bcw hJ (e.symm z) = z := fun z => e.apply_symm_apply z
  have hx : ∀ j, bcw hJ (x K j) = ι K σ (F j) := fun j => bcw_of hJ (Sum.inl j)
  -- `ψ (x i)` commutes with every position generator
  have hcomm : ∀ i j, Commute (e.symm (x K i)) (x K j) := by
    intro i j
    apply hφ.1
    rw [map_mul, map_mul, he, hx]
    exact (x_commute_ι i (F j)).eq
  set G : MvPolynomial.RegularFunction K σ σ := fun i => rep K σ (e.symm (x K i)) 1
  have hG : ∀ i, e.symm (x K i) = ι K σ (G i) := fun i => eq_ι_of_commute _ (hcomm i)
  -- `ψ` restricted to the positions is substitution of `G`
  have hψ : (e.symm : WeylAlgebra K σ →ₐ[K] WeylAlgebra K σ).comp (ι K σ) =
      (ι K σ).comp (bind₁ G) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, ι_X, bind₁_X_right, AlgEquiv.coe_toAlgHom]
    exact hG k
  refine ⟨G, ?_, ?_⟩
  · funext k
    apply ι_injective (R := K)
    have h1 := congrArg (fun f => f (F k)) hψ
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    have he' : e (x K k) = bcw hJ (x K k) := rfl
    rw [show MvPolynomial.RegularFunction.comp G F k = bind₁ G (F k) from rfl, ← h1, ← hx, ← he',
      e.symm_apply_apply, ← ι_X]
    rfl
  · funext i
    apply ι_injective (R := K)
    have h1 := congrArg (fun f => f (G i)) (bcw_comp_ι hJ)
    simp only [AlgHom.comp_apply] at h1
    rw [show MvPolynomial.RegularFunction.comp F G i = bind₁ F (G i) from rfl, ← h1, ← hG, he,
      ← ι_X]
    rfl
end DixJac
