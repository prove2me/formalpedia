-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:27.668761+00:00
-- url     : https://prove2.me/submissions/867cb78a-c7e8-4aef-8aa1-adab9514f482

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Theorems.hex_dd.hex_53.Thm_P2M_Spinor_contractionAction___155983731a78
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_d0.hex_53.Thm_Spinor_dualProdLineScalingHom_surjective
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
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
import Theorems.hex_ab.hex_03.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_dualProdLine_closure_eq_squareScalingSubgroup
import Theorems.hex_0f.hex_05.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_subset_range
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
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
section OddSplitOneUp
variable [FiniteDimensional K M] [Invertible (2 : K)]
end OddSplitOneUp
section DualProdLine
variable [Invertible (2 : K)]
omit [Invertible (2 : K)] in
private theorem dualProdLineTopIsometry_apply_dual :
    dualProdLineTopIsometry (K := K) ((show Module.Dual K K from LinearMap.id), 0) =
      (dualProdLineTopCoord (K := K), 0) := by
  apply Prod.ext
  · change Submodule.topEquiv.dualMap (LinearMap.id : Module.Dual K K) =
      dualProdLineTopCoord (K := K)
    ext x
    simp [dualProdLineTopCoord, LinearEquiv.dualMap_apply]
  · rfl
omit [Invertible (2 : K)] in
private theorem dualProdLineTopIsometry_apply_primal :
    dualProdLineTopIsometry (K := K) (0, (1 : K)) =
      (0, dualProdLineTopPrimal (K := K)) := by
  apply Prod.ext
  · rfl
  · change Submodule.topEquiv.symm (1 : K) = dualProdLineTopPrimal (K := K)
    rfl
omit [Invertible (2 : K)] in
private theorem dualProdLineTopEvenUnit_ne :
    dualProdLineTopEvenUnit (K := K) ≠ 0 := by
  intro h
  have h' :
      ((dualProdLineTopEvenUnit (K := K) :
        evenExteriorSubmodule (K := K) (⊤ : Submodule K K)) :
        IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) = 0 :=
    congrArg Subtype.val h
  exact one_ne_zero h'
omit [Invertible (2 : K)] in
private theorem dualProdLineTopOddUnit_ne :
    dualProdLineTopOddUnit (K := K) ≠ 0 := by
  intro h
  have h' :
      ((dualProdLineTopOddUnit (K := K) :
        oddExteriorSubmodule (K := K) (⊤ : Submodule K K)) :
        IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) = 0 :=
    congrArg Subtype.val h
  have hw_ne : dualProdLineTopPrimal (K := K) ≠ 0 := by
    intro hw
    have hval : ((dualProdLineTopPrimal (K := K) : (⊤ : Submodule K K)) : K) = 0 :=
      congrArg Subtype.val hw
    exact one_ne_zero hval
  exact hw_ne
    ((ExteriorAlgebra.ι_eq_zero_iff (R := K) (x := dualProdLineTopPrimal (K := K))).mp h')
private theorem dualProdLineTopProjectorLeft_blocks :
    evenSplitCliffordActionProd (K := K) (W := (⊤ : Submodule K K))
      (dualProdLineTopProjectorLeft (K := K)) = (1, 0) := by
  have hEven :
      evenSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
        (dualProdLineTopProjectorLeft (K := K)) = 1 := by
    let u := evenSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
      (dualProdLineTopProjectorLeft (K := K))
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
      ((finrank_evenOddDualProdLineExterior (K := K)).1) u
    have hEval : u (dualProdLineTopEvenUnit (K := K)) = c • dualProdLineTopEvenUnit (K := K) := by
      rw [hc]
      simp
    have hone_eval :
        u (dualProdLineTopEvenUnit (K := K)) = dualProdLineTopEvenUnit (K := K) := by
      simpa [u] using (show
        evenSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
            (dualProdLineTopProjectorLeft (K := K)) (dualProdLineTopEvenUnit (K := K)) =
          dualProdLineTopEvenUnit (K := K) by
        ext
        simp [dualProdLineTopProjectorLeft, dualProdLineTopDualGenerator,
          dualProdLineTopPrimalGenerator, dualProdLineTopEvenUnit, dualProdLineTopPrimal,
          dualProdLineTopCoord, evenSplitCliffordAction, splitCliffordAction_apply_ι,
          splitGeneratorAction, wedgeAction_apply, contractionAction_ι])
    rw [hone_eval] at hEval
    have hc1 : c = 1 := by
      apply smul_left_injective K (dualProdLineTopEvenUnit_ne (K := K))
      simpa [one_smul] using hEval.symm
    rw [hc1, one_smul] at hc
    exact hc
  have hOdd :
      oddSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
        (dualProdLineTopProjectorLeft (K := K)) = 0 := by
    let u := oddSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
      (dualProdLineTopProjectorLeft (K := K))
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
      ((finrank_evenOddDualProdLineExterior (K := K)).2) u
    have hEval : u (dualProdLineTopOddUnit (K := K)) = c • dualProdLineTopOddUnit (K := K) := by
      rw [hc]
      simp
    have hodd_eval : u (dualProdLineTopOddUnit (K := K)) = 0 := by
      simpa [u] using (show
        oddSplitCliffordAction (K := K) (W := (⊤ : Submodule K K))
            (dualProdLineTopProjectorLeft (K := K)) (dualProdLineTopOddUnit (K := K)) = 0 by
        ext
        simp [dualProdLineTopProjectorLeft, dualProdLineTopDualGenerator,
          dualProdLineTopPrimalGenerator, dualProdLineTopOddUnit, dualProdLineTopPrimal,
          dualProdLineTopCoord, oddSplitCliffordAction, splitCliffordAction_apply_ι,
          splitGeneratorAction, wedgeAction_apply])
    rw [hodd_eval] at hEval
    have hc0 : c = 0 := by
      apply smul_left_injective K (dualProdLineTopOddUnit_ne (K := K))
      simpa using hEval.symm
    simpa [u, hc0] using hc
  ext <;> simp [evenSplitCliffordActionProd, hEven, hOdd]
private theorem dualProdLineEvenCliffordEquivProd_projectorLeft :
    dualProdLineEvenCliffordEquivProd (K := K) (dualProdLineAmbientProjectorLeft (K := K)) =
      (1, 0) := by
  let bTop := Module.finBasis K (⊤ : Submodule K K)
  letI : FiniteDimensional K (IsotropicExteriorModel (K := K) (⊤ : Submodule K K)) :=
    bTop.ExteriorAlgebra.finiteDimensional_of_finite
  unfold dualProdLineEvenCliffordEquivProd
  simp [dualProdLineEvenCliffordMap, dualProdLineAmbientProjectorLeft,
    dualProdLineAmbientDualGenerator, dualProdLineAmbientPrimalGenerator,
    dualProdLineTopIsometry_apply_dual, dualProdLineTopIsometry_apply_primal]
  change Prod.map
      ((⇑Matrix.uniqueAlgEquiv ∘ ⇑(Matrix.reindexAlgEquiv K K finOneEquiv)) ∘
        ⇑(LinearMap.toMatrixAlgEquiv
          (Module.finBasisOfFinrankEq K ↥(evenExteriorSubmodule (⊤ : Submodule K K))
            ((finrank_evenOddDualProdLineExterior (K := K)).1))))
      ((⇑Matrix.uniqueAlgEquiv ∘ ⇑(Matrix.reindexAlgEquiv K K finOneEquiv)) ∘
        ⇑(LinearMap.toMatrixAlgEquiv
          (Module.finBasisOfFinrankEq K ↥(oddExteriorSubmodule (⊤ : Submodule K K))
            ((finrank_evenOddDualProdLineExterior (K := K)).2))))
      ((evenSplitCliffordActionProd (K := K) (W := (⊤ : Submodule K K)))
        (dualProdLineTopProjectorLeft (K := K))) = (1, 0)
  rw [dualProdLineTopProjectorLeft_blocks]
  simp
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientProjector_sum :
    dualProdLineAmbientProjectorLeft (K := K) + dualProdLineAmbientProjectorRight (K := K) =
      (1 : CliffordAlgebra.even (QuadraticForm.dualProd K K)) := by
  apply Subtype.ext
  change dualProdLineAmbientDualGenerator (K := K) * dualProdLineAmbientPrimalGenerator (K := K) +
      dualProdLineAmbientPrimalGenerator (K := K) * dualProdLineAmbientDualGenerator (K := K) = 1
  unfold dualProdLineAmbientDualGenerator dualProdLineAmbientPrimalGenerator
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  simpa [dualProdLineAmbientDualGenerator, dualProdLineAmbientPrimalGenerator,
    QuadraticMap.polar, QuadraticForm.dualProd] using
      (show algebraMap K (CliffordAlgebra (QuadraticForm.dualProd K K)) (1 : K) = 1 by simp)
private theorem dualProdLineEvenCliffordEquivProd_projectorRight :
    dualProdLineEvenCliffordEquivProd (K := K) (dualProdLineAmbientProjectorRight (K := K)) =
      (0, 1) := by
  have hsum := congrArg (dualProdLineEvenCliffordEquivProd (K := K))
    (dualProdLineAmbientProjector_sum (K := K))
  have hfst := congrArg Prod.fst hsum
  have hsnd := congrArg Prod.snd hsum
  simp [dualProdLineEvenCliffordEquivProd_projectorLeft] at hfst hsnd
  exact Prod.ext hfst hsnd
private theorem dualProdLineEvenCliffordEquivProd_symm_eq
    (a b : K) :
    (dualProdLineEvenCliffordEquivProd (K := K)).symm (a, b) =
      a • dualProdLineAmbientProjectorLeft (K := K) +
        b • dualProdLineAmbientProjectorRight (K := K) := by
  apply (dualProdLineEvenCliffordEquivProd (K := K)).injective
  simp [dualProdLineEvenCliffordEquivProd_projectorLeft,
    dualProdLineEvenCliffordEquivProd_projectorRight, add_comm]
private theorem dualProdLineEvenCliffordEquivProd_decompose
    (x : CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
    x = (dualProdLineEvenCliffordEquivProd (K := K) x).1 •
          dualProdLineAmbientProjectorLeft (K := K) +
        (dualProdLineEvenCliffordEquivProd (K := K) x).2 •
          dualProdLineAmbientProjectorRight (K := K) := by
  simpa using
    (dualProdLineEvenCliffordEquivProd_symm_eq (K := K)
      (dualProdLineEvenCliffordEquivProd (K := K) x).1
      (dualProdLineEvenCliffordEquivProd (K := K) x).2)
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientPrimal_sq_zero :
    dualProdLineAmbientPrimalGenerator (K := K) * dualProdLineAmbientPrimalGenerator (K := K) = 0 := by
  rw [dualProdLineAmbientPrimalGenerator, CliffordAlgebra.ι_sq_scalar]
  simpa [QuadraticForm.dualProd] using
    (show algebraMap K (CliffordAlgebra (QuadraticForm.dualProd K K)) (0 : K) = 0 by simp)
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientPrimal_mul_dual :
    dualProdLineAmbientPrimalGenerator (K := K) * dualProdLineAmbientDualGenerator (K := K) =
      1 - dualProdLineAmbientDualGenerator (K := K) * dualProdLineAmbientPrimalGenerator (K := K) := by
  exact eq_sub_of_add_eq (by
    rw [add_comm]
    exact congrArg Subtype.val (dualProdLineAmbientProjector_sum (K := K)))
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientProjectorLeft_mul_primal_zero :
    (dualProdLineAmbientProjectorLeft (K := K) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) *
      dualProdLineAmbientPrimalGenerator (K := K) = 0 := by
  rw [dualProdLineAmbientProjectorLeft, mul_assoc, dualProdLineAmbientPrimal_sq_zero, mul_zero]
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientProjectorRight_mul_primal_eq_primal :
    (dualProdLineAmbientProjectorRight (K := K) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) *
      dualProdLineAmbientPrimalGenerator (K := K) =
      dualProdLineAmbientPrimalGenerator (K := K) := by
  calc
    (dualProdLineAmbientProjectorRight (K := K) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) *
        dualProdLineAmbientPrimalGenerator (K := K) =
      (dualProdLineAmbientPrimalGenerator (K := K) *
          dualProdLineAmbientDualGenerator (K := K)) *
        dualProdLineAmbientPrimalGenerator (K := K) := by
          rfl
    _ =
      (1 - dualProdLineAmbientDualGenerator (K := K) *
          dualProdLineAmbientPrimalGenerator (K := K)) *
        dualProdLineAmbientPrimalGenerator (K := K) := by
          rw [dualProdLineAmbientPrimal_mul_dual]
    _ = dualProdLineAmbientPrimalGenerator (K := K) := by
          rw [sub_mul, one_mul, mul_assoc, dualProdLineAmbientPrimal_sq_zero, mul_zero, sub_zero]
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientPrimal_mul_projectorRight_zero :
    dualProdLineAmbientPrimalGenerator (K := K) *
      (dualProdLineAmbientProjectorRight (K := K) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) = 0 := by
  rw [dualProdLineAmbientProjectorRight, ← mul_assoc,
    dualProdLineAmbientPrimal_sq_zero, zero_mul]
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientPrimal_mul_projectorLeft_eq_primal :
    dualProdLineAmbientPrimalGenerator (K := K) *
      (dualProdLineAmbientProjectorLeft (K := K) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) =
      dualProdLineAmbientPrimalGenerator (K := K) := by
  calc
    dualProdLineAmbientPrimalGenerator (K := K) *
        (dualProdLineAmbientProjectorLeft (K := K) :
          CliffordAlgebra (QuadraticForm.dualProd K K)) =
      dualProdLineAmbientPrimalGenerator (K := K) *
        (dualProdLineAmbientDualGenerator (K := K) *
          dualProdLineAmbientPrimalGenerator (K := K)) := by
          rfl
    _ =
      (dualProdLineAmbientPrimalGenerator (K := K) *
          dualProdLineAmbientDualGenerator (K := K)) *
        dualProdLineAmbientPrimalGenerator (K := K) := by
          rw [mul_assoc]
    _ =
      (1 - dualProdLineAmbientDualGenerator (K := K) *
          dualProdLineAmbientPrimalGenerator (K := K)) *
        dualProdLineAmbientPrimalGenerator (K := K) := by
          rw [dualProdLineAmbientPrimal_mul_dual]
    _ = dualProdLineAmbientPrimalGenerator (K := K) := by
          rw [sub_mul, one_mul, mul_assoc, dualProdLineAmbientPrimal_sq_zero, mul_zero, sub_zero]
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientProjectorLeft_star :
    star ((dualProdLineAmbientProjectorLeft (K := K) :
      CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) =
      dualProdLineAmbientProjectorRight (K := K) := by
  simp [dualProdLineAmbientProjectorLeft, dualProdLineAmbientProjectorRight,
    dualProdLineAmbientDualGenerator, dualProdLineAmbientPrimalGenerator,
    CliffordAlgebra.star_ι]
omit [Invertible (2 : K)] in
private theorem dualProdLineAmbientProjectorRight_star :
    star ((dualProdLineAmbientProjectorRight (K := K) :
      CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
        CliffordAlgebra (QuadraticForm.dualProd K K)) =
      dualProdLineAmbientProjectorLeft (K := K) := by
  simp [dualProdLineAmbientProjectorLeft, dualProdLineAmbientProjectorRight,
    dualProdLineAmbientDualGenerator, dualProdLineAmbientPrimalGenerator,
    CliffordAlgebra.star_ι]
omit [Invertible (2 : K)] in
private theorem dualProdLineStar_mem_even
    {x : CliffordAlgebra (QuadraticForm.dualProd K K)}
    (hx : x ∈ CliffordAlgebra.evenOdd (QuadraticForm.dualProd K K) 0) :
    star x ∈ CliffordAlgebra.evenOdd (QuadraticForm.dualProd K K) 0 := by
  simpa [star_def] using
    ((CliffordAlgebra.reverse_mem_evenOdd_iff (Q := QuadraticForm.dualProd K K)).2
      ((CliffordAlgebra.involute_mem_evenOdd_iff (Q := QuadraticForm.dualProd K K)).2 hx))
end DualProdLine
end Spinor
end

set_option autoImplicit false
open Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K)) =
      dualProdLineSquareScalingSubgroup (K := K) := by
  have hsubset :
      MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K)) ≤
        dualProdLineSquareScalingSubgroup (K := K) := by
    rintro g ⟨x, rfl⟩
    let xe : CliffordAlgebra.even (QuadraticForm.dualProd K K) :=
      ⟨(x : CliffordAlgebra (QuadraticForm.dualProd K K)), spinGroup.mem_even x.prop⟩
    let a := (dualProdLineEvenCliffordEquivProd (K := K) xe).1
    let b := (dualProdLineEvenCliffordEquivProd (K := K) xe).2
    let starxe : CliffordAlgebra.even (QuadraticForm.dualProd K K) :=
      ⟨star ((xe : CliffordAlgebra (QuadraticForm.dualProd K K))),
        dualProdLineStar_mem_even (K := K) xe.2⟩
    have hstar_eq :
        starxe = (dualProdLineEvenCliffordEquivProd (K := K)).symm (b, a) := by
      apply Subtype.ext
      rw [dualProdLineEvenCliffordEquivProd_symm_eq]
      have hxe_val' := congrArg star
        (congrArg Subtype.val (dualProdLineEvenCliffordEquivProd_decompose (K := K) xe))
      calc
        star (xe : CliffordAlgebra (QuadraticForm.dualProd K K)) =
            star
              (a • ((dualProdLineAmbientProjectorLeft (K := K) :
                CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                  CliffordAlgebra (QuadraticForm.dualProd K K)) +
                b • ((dualProdLineAmbientProjectorRight (K := K) :
                  CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                    CliffordAlgebra (QuadraticForm.dualProd K K))) := hxe_val'
        _ =
            ((a • dualProdLineAmbientProjectorRight (K := K) +
              b • dualProdLineAmbientProjectorLeft (K := K) :
                CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
              CliffordAlgebra (QuadraticForm.dualProd K K)) := by
              simp [dualProdLineAmbientProjectorLeft_star,
                dualProdLineAmbientProjectorRight_star]
        _ =
            (b • ((dualProdLineAmbientProjectorLeft (K := K) :
              CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                CliffordAlgebra (QuadraticForm.dualProd K K)) +
            a • ((dualProdLineAmbientProjectorRight (K := K) :
              CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                CliffordAlgebra (QuadraticForm.dualProd K K))) := by
              simp [add_comm]
    have hstar :
        dualProdLineEvenCliffordEquivProd (K := K) starxe = (b, a) := by
      rw [hstar_eq]
      simp
    have hunit :
        (b, a) * (a, b) = (1 : K × K) := by
      have hxeq : starxe * xe = (1 : CliffordAlgebra.even (QuadraticForm.dualProd K K)) := by
        apply Subtype.ext
        simpa [xe, starxe] using spinGroup.coe_star_mul_self (Q := QuadraticForm.dualProd K K) x
      calc
        (b, a) * (a, b) =
            dualProdLineEvenCliffordEquivProd (K := K) (starxe * xe) := by
              rw [map_mul, hstar]
        _ = 1 := by simpa [hxeq]
    have hab : a * b = 1 := by
      exact congrArg Prod.snd hunit
    have hb_ne : b ≠ 0 := by
      intro hb
      have : (0 : K) = 1 := by simpa [hb] using hab
      exact zero_ne_one this
    have hxe_val :
        (xe : CliffordAlgebra (QuadraticForm.dualProd K K)) =
          a • ((dualProdLineAmbientProjectorLeft (K := K) :
            CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
              CliffordAlgebra (QuadraticForm.dualProd K K)) +
          b • ((dualProdLineAmbientProjectorRight (K := K) :
            CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
              CliffordAlgebra (QuadraticForm.dualProd K K)) := by
      exact congrArg Subtype.val (dualProdLineEvenCliffordEquivProd_decompose (K := K) xe)
    have hxq :
        (xe : CliffordAlgebra (QuadraticForm.dualProd K K)) *
            dualProdLineAmbientPrimalGenerator (K := K) =
          b • dualProdLineAmbientPrimalGenerator (K := K) := by
      rw [hxe_val, add_mul, smul_mul_assoc, smul_mul_assoc,
        dualProdLineAmbientProjectorLeft_mul_primal_zero,
        dualProdLineAmbientProjectorRight_mul_primal_eq_primal]
      simp
    have hstarxe_symm :
        starxe = (dualProdLineEvenCliffordEquivProd (K := K)).symm (b, a) := by
      exact hstar_eq
    have hstarxe_val :
        (starxe : CliffordAlgebra (QuadraticForm.dualProd K K)) =
          b • ((dualProdLineAmbientProjectorLeft (K := K) :
            CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
              CliffordAlgebra (QuadraticForm.dualProd K K)) +
          a • ((dualProdLineAmbientProjectorRight (K := K) :
            CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
              CliffordAlgebra (QuadraticForm.dualProd K K)) := by
      have hstarxe_even :
          starxe =
            b • dualProdLineAmbientProjectorLeft (K := K) +
            a • dualProdLineAmbientProjectorRight (K := K) := by
        rw [hstarxe_symm, dualProdLineEvenCliffordEquivProd_symm_eq]
      exact congrArg Subtype.val hstarxe_even
    have hqstar :
        dualProdLineAmbientPrimalGenerator (K := K) *
            star (xe : CliffordAlgebra (QuadraticForm.dualProd K K)) =
          b • dualProdLineAmbientPrimalGenerator (K := K) := by
      calc
        dualProdLineAmbientPrimalGenerator (K := K) *
            star (xe : CliffordAlgebra (QuadraticForm.dualProd K K)) =
          dualProdLineAmbientPrimalGenerator (K := K) *
            (starxe : CliffordAlgebra (QuadraticForm.dualProd K K)) := by
              rfl
        _ = dualProdLineAmbientPrimalGenerator (K := K) *
              (b • ((dualProdLineAmbientProjectorLeft (K := K) :
                CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                  CliffordAlgebra (QuadraticForm.dualProd K K)) +
                a • ((dualProdLineAmbientProjectorRight (K := K) :
                  CliffordAlgebra.even (QuadraticForm.dualProd K K)) :
                    CliffordAlgebra (QuadraticForm.dualProd K K))) := by
                rw [hstarxe_val]
        _ = b • dualProdLineAmbientPrimalGenerator (K := K) := by
              rw [mul_add, mul_smul_comm, mul_smul_comm,
                dualProdLineAmbientPrimal_mul_projectorLeft_eq_primal,
                dualProdLineAmbientPrimal_mul_projectorRight_zero]
              simp
    have hprimal :
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K) x).1
            (0, (1 : K)) =
          (0, b ^ 2) := by
      have hxq' :
          (x : CliffordAlgebra (QuadraticForm.dualProd K K)) *
              dualProdLineAmbientPrimalGenerator (K := K) =
            b • dualProdLineAmbientPrimalGenerator (K := K) := by
        simpa [xe] using hxq
      have hqstar' :
          dualProdLineAmbientPrimalGenerator (K := K) * star x =
            b • dualProdLineAmbientPrimalGenerator (K := K) := by
        simpa [xe] using hqstar
      apply cliffordIota_injective (Q := QuadraticForm.dualProd K K)
      rw [coe_spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K),
        spinIsometryRepresentation_apply, spinIsometryEquiv_apply, spinLinearRepresentation_apply,
        spinLinearEquiv_ι]
      calc
        ConjAct.toConjAct (spinGroup.toUnits x) • dualProdLineAmbientPrimalGenerator (K := K) =
            (x : CliffordAlgebra (QuadraticForm.dualProd K K)) *
              dualProdLineAmbientPrimalGenerator (K := K) * star x := by
                simp [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, spinGroup.star_eq_inv,
                  mul_assoc]
        _ = (b • dualProdLineAmbientPrimalGenerator (K := K)) * star x := by
              rw [hxq']
        _ = b • (dualProdLineAmbientPrimalGenerator (K := K) * star x) := by
              rw [smul_mul_assoc]
        _ = b • (b • dualProdLineAmbientPrimalGenerator (K := K)) := by
              rw [hqstar']
        _ = (b ^ 2) • dualProdLineAmbientPrimalGenerator (K := K) := by
              simp [pow_two, smul_smul]
        _ = CliffordAlgebra.ι (QuadraticForm.dualProd K K) (0, b ^ 2) := by
              symm
              rw [dualProdLineAmbientPrimalGenerator, ← map_smul]
              congr
              · apply LinearMap.ext
                intro y
                simp [pow_two]
              · simp [pow_two]
    let g := spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K) x
    obtain ⟨t, ht⟩ := dualProdLineScalingHom_surjective (K := K) g
    let u : Kˣ := Units.mk0 b hb_ne
    have ht_val : (t : K) = (u ^ 2 : Kˣ) := by
      have h_eval := congrArg (fun h : (QuadraticForm.dualProd K K).specialOrthogonalGroup =>
          Prod.snd (h.1 (0, (1 : K)))) ht
      have hprimal_g : g.1 (0, (1 : K)) = (0, b ^ 2) := by
        simpa [g] using hprimal
      have h_eval' :
          Prod.snd ((dualProdLineScalingHom (K := K) t).1 (0, (1 : K))) = b ^ 2 := by
        simpa [hprimal_g] using h_eval
      change Prod.snd ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
        (LinearEquiv.smulOfUnit t)).1 (0, (1 : K))) = b ^ 2 at h_eval'
      rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit
        (K := K) (a := t) (d := (0 : Module.Dual K K)) (u := (1 : K))] at h_eval'
      simpa [u, pow_two] using h_eval'
    have ht_eq : t = u ^ 2 := Units.ext ht_val
    exact ⟨u, by
      simpa [dualProdLineSquareScalingSubgroup, MonoidHom.comp_apply, ht_eq] using ht⟩
  refine le_antisymm hsubset ?_
  rw [← spinSpecialOrthogonalPairGeneratorSet_dualProdLine_closure_eq_squareScalingSubgroup (K := K)]
  rw [Subgroup.closure_le]
  exact spinSpecialOrthogonalPairGeneratorSet_subset_range (Q := QuadraticForm.dualProd K K)
end Spinor
