-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.nonempty_tensorDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:31:43.717245+00:00
-- url     : https://prove2.me/submissions/9dea5d68-a328-4f40-b428-f19ebd11ac7a

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_c2.hex_d4.Thm_GroundTheory_Automorphic_RestrictedTensor_isAdmissible_comp
import Theorems.hex_5e.hex_f4.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_comp
import Theorems.hex_a6.hex_64.Thm_GroundTheory_Automorphic_AdelicGLn_finrank_fixedVectors_integralGL_le_one
import Theorems.hex_10.hex_f2.Thm_GroundTheory_Automorphic_RestrictedTensor_exists_equiv_restrictedTensorRep
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
attribute [instance] TensorDecomposition.instAddCommGroup TensorDecomposition.instModule
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution {ρ : Representation ℂ (FiniteAdelicGL K n) V}
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) : Nonempty (TensorDecomposition K n ρ) := by
  set e := finiteRestrictedEquiv K n
  have hρ' : IsAdmissible (ρ.comp e.symm.toMulEquiv.toMonoidHom) := isAdmissible_comp hρ e.symm
  have hirr' : Representation.IsIrreducible (ρ.comp e.symm.toMulEquiv.toMonoidHom) :=
    isIrreducible_comp hirr e.symm.surjective
  obtain ⟨W, i1, i2, π, ξ, hξ, hπ, hπirr, hξ0, ⟨Φ⟩⟩ :=
    RestrictedTensor.exists_equiv_restrictedTensorRep hρ' hirr'
      (Eventually.of_forall fun v W _ _ σ hσ hσirr =>
        finrank_fixedVectors_integralGL_le_one n hσ.1 hσirr)
  exact ⟨{
    W := W
    π := π
    ξ := ξ
    mem_fixedVectors := hξ
    ne_zero := hξ0
    isAdmissible := hπ
    isIrreducible := hπirr
    equiv := (equivCompOfRightInverse (f := e.symm.toMulEquiv.toMonoidHom)
      (g := e.toMulEquiv.toMonoidHom) (fun x => e.symm_apply_apply x)).trans
      (equivComp Φ e.toMulEquiv.toMonoidHom) }⟩
end GroundTheory.Automorphic.AdelicGLn
