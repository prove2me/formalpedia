-- Prove2me | solution 1 for Spinor.even_eq_algebraMap_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:38.01145+00:00
-- url     : https://prove2.me/submissions/dad1b3ca-78d9-460b-a8e2-44202036dbdf

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_2c.hex_5b.Thm_Spinor_hyperbolicClifford_eq_algebraMap_of_commute
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul


section
namespace Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
omit [Invertible (2 : K)] in
private theorem prodEquiv_comp_map_inl :
    (CliffordAlgebra.prodEquiv Q (-Q)).toAlgHom.comp
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl Q (-Q))) =
      GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd Q)
        (CliffordAlgebra.evenOdd (-Q)) := by
  apply CliffordAlgebra.hom_ext
  ext v
  simp [CliffordAlgebra.ofProd_ι_mk]
section AlgebraicallyClosed
variable [IsAlgClosed K]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end AlgebraicallyClosed
end Spinor
end

set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
namespace Spinor
theorem _root_.solution [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    {a : CliffordAlgebra Q} (ha : a ∈ CliffordAlgebra.even Q)
    (hcomm : ∀ b : CliffordAlgebra Q, Commute a b) :
    ∃ r : K, a = algebraMap K (CliffordAlgebra Q) r := by
  let inlQ : Q →qᵢ (Q.prod <| -Q) := QuadraticMap.Isometry.inl Q (-Q)
  let inrQ : (-Q) →qᵢ (Q.prod <| -Q) := QuadraticMap.Isometry.inr Q (-Q)
  let aLift : CliffordAlgebra (Q.prod <| -Q) := CliffordAlgebra.map inlQ a
  have hcommLift : ∀ b : CliffordAlgebra (Q.prod <| -Q), Commute aLift b := by
    intro b
    refine CliffordAlgebra.induction ?_ ?_ ?_ ?_ b
    · intro r
      change Commute aLift (algebraMap K (CliffordAlgebra (Q.prod <| -Q)) r)
      exact (Algebra.commutes (A := CliffordAlgebra (Q.prod <| -Q)) r (CliffordAlgebra.map inlQ a)).symm
    · rintro ⟨v, w⟩
      have hleft :
          Commute aLift (CliffordAlgebra.map inlQ (CliffordAlgebra.ι Q v)) := by
        change Commute (CliffordAlgebra.map inlQ a)
          (CliffordAlgebra.map inlQ (CliffordAlgebra.ι Q v))
        change (CliffordAlgebra.map inlQ a) * (CliffordAlgebra.map inlQ (CliffordAlgebra.ι Q v)) =
          (CliffordAlgebra.map inlQ (CliffordAlgebra.ι Q v)) * (CliffordAlgebra.map inlQ a)
        rw [← map_mul, ← map_mul, (hcomm (CliffordAlgebra.ι Q v)).eq]
      have hright :
          Commute aLift (CliffordAlgebra.map inrQ (CliffordAlgebra.ι (-Q) w)) := by
        simpa [aLift, inlQ, inrQ] using
          (CliffordAlgebra.commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_left
            (f₁ := inlQ) (f₂ := inrQ) (hf := QuadraticMap.IsOrtho.inl_inr)
            (m₁ := a) (m₂ := CliffordAlgebra.ι (-Q) w) ha
            (CliffordAlgebra.ι_mem_evenOdd_one (Q := -Q) w))
      have hsplit :
          CliffordAlgebra.ι (Q.prod <| -Q) (v, w) =
            CliffordAlgebra.map inlQ (CliffordAlgebra.ι Q v) +
              CliffordAlgebra.map inrQ (CliffordAlgebra.ι (-Q) w) := by
        rw [show (v, w) = (v, 0) + (0, w) by simp]
        rw [map_add, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
        rfl
      rw [hsplit]
      exact hleft.add_right hright
    · intro x y hx hy
      exact hx.mul_right hy
    · intro x y hx hy
      exact hx.add_right hy
  let P := prodNegPresentation (K := K) (V := V) Q hQ
  rcases hyperbolicClifford_eq_algebraMap_of_commute
      (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V))) (W := P.W) P.iso
      (a := aLift) hcommLift with ⟨r, hr⟩
  let scalarRight :
      CliffordAlgebra (-Q) →ₗ[K] K :=
    ((Algebra.linearMap K (CliffordAlgebra (-Q))).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (cliffordAlgebraMap_injective (Q := -Q)))).choose
  have hscalarRight :
      scalarRight.comp (Algebra.linearMap K (CliffordAlgebra (-Q))) = LinearMap.id :=
    ((Algebra.linearMap K (CliffordAlgebra (-Q))).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (cliffordAlgebraMap_injective (Q := -Q)))).choose_spec
  have hscalarRight_apply (r : K) :
      scalarRight (algebraMap K (CliffordAlgebra (-Q)) r) = r := by
    simpa using congrArg (fun f : K →ₗ[K] K => f r) hscalarRight
  have htensor :
      GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd Q)
          (CliffordAlgebra.evenOdd (-Q)) a =
        algebraMap K
          (CliffordAlgebra.evenOdd Q ᵍ⊗[K] CliffordAlgebra.evenOdd (-Q)) r := by
    calc
      GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd Q)
            (CliffordAlgebra.evenOdd (-Q)) a =
          CliffordAlgebra.prodEquiv Q (-Q) (CliffordAlgebra.map inlQ a) := by
            symm
            simpa [AlgHom.comp_apply] using
              congrArg
                (fun f :
                  CliffordAlgebra Q →ₐ[K]
                    CliffordAlgebra.evenOdd Q ᵍ⊗[K] CliffordAlgebra.evenOdd (-Q) => f a)
                (prodEquiv_comp_map_inl (Q := Q))
      _ = CliffordAlgebra.prodEquiv Q (-Q)
            (algebraMap K (CliffordAlgebra (Q.prod <| -Q)) r) := by
            simpa [aLift] using congrArg (CliffordAlgebra.prodEquiv Q (-Q)) hr
      _ = algebraMap K
            (CliffordAlgebra.evenOdd Q ᵍ⊗[K] CliffordAlgebra.evenOdd (-Q)) r := by
            simp
  refine ⟨r, ?_⟩
  have hmap :
      (TensorProduct.map LinearMap.id scalarRight)
          (GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd Q)
            (CliffordAlgebra.evenOdd (-Q)) a) =
        (TensorProduct.map LinearMap.id scalarRight)
          (algebraMap K
            (CliffordAlgebra.evenOdd Q ᵍ⊗[K] CliffordAlgebra.evenOdd (-Q)) r) := by
    simpa [GradedTensorProduct.algebraMap_def] using
      congrArg (TensorProduct.map LinearMap.id scalarRight) htensor
  have hmap' :
      a ⊗ₜ[K] scalarRight (1 : CliffordAlgebra (-Q)) =
        algebraMap K (CliffordAlgebra Q) r ⊗ₜ[K] scalarRight (1 : CliffordAlgebra (-Q)) := by
    have hL : (TensorProduct.map LinearMap.id scalarRight)
        (GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd Q) (CliffordAlgebra.evenOdd (-Q)) a) =
        a ⊗ₜ[K] scalarRight (1 : CliffordAlgebra (-Q)) :=
      TensorProduct.map_tmul LinearMap.id scalarRight a 1
    have hR : (TensorProduct.map LinearMap.id scalarRight)
        (algebraMap K (CliffordAlgebra.evenOdd Q ᵍ⊗[K] CliffordAlgebra.evenOdd (-Q)) r) =
        algebraMap K (CliffordAlgebra Q) r ⊗ₜ[K] scalarRight (1 : CliffordAlgebra (-Q)) := by
      rw [GradedTensorProduct.algebraMap_def]
      exact TensorProduct.map_tmul LinearMap.id scalarRight (algebraMap K (CliffordAlgebra Q) r) 1
    exact hL.symm.trans (hmap.trans hR)
  have hsmul :
      scalarRight (1 : CliffordAlgebra (-Q)) • a =
        scalarRight (1 : CliffordAlgebra (-Q)) • algebraMap K (CliffordAlgebra Q) r := by
    simpa [GradedTensorProduct.algebraMap_def, TensorProduct.map_tmul, TensorProduct.rid_tmul] using
      congrArg (TensorProduct.rid K (CliffordAlgebra Q)) hmap'
  have hscalarOne : scalarRight (1 : CliffordAlgebra (-Q)) = 1 := by
    simpa using hscalarRight_apply (r := 1)
  simpa [hscalarOne] using hsmul
end Spinor
