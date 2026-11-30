-- Prove2me | solution 1 for Auto.prismSumLeSumPrismL1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:01.145998+00:00
-- url     : https://prove2.me/submissions/1f2c0b90-6c73-4a75-994c-be3e63103fc4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_64.hex_2e.Thm_Auto_aux_mKernelMultiplierIndexPartialSum_memW0
public import Theorems.hex_51.hex_2e.Thm_Auto_aux_prismForm_sub
public import Theorems.hex_d5.hex_cb.Thm_Auto_aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le
public import Theorems.hex_9c.hex_d0.Thm_Auto_aux_le_iSup_of_tendsto_error
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_28.hex_18.Thm_Auto_mToK_eLpNorm_one_le
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_bb.hex_fa.Thm_Auto_prismBLInequality


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (M : Auto.MKernel γ.k)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hM : MemW0 M) (hMι : ∀ ι, MemW0 (Mι ι))
    (hconverges : Tendsto (fun N : ℕ =>
      eLpNorm (mKernelMultiplierIndexPartialSum γ Mι N - M) 1 volume)
      atTop (nhds 0))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ)
    (hF : F ∈ Auto.normalizedFunctionTuples n) :
    ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n M
        (fun i => F i)‖ₑ ≤
      ⨆ N : ℕ, prismMultiplierIndexPartialAbsoluteSum γ Mι F N := by
  classical
  apply aux_le_iSup_of_tendsto_error hconverges
  intro N
  let P := mKernelMultiplierIndexPartialSum γ Mι N
  have hP : MemW0 P := aux_mKernelMultiplierIndexPartialSum_memW0 γ Mι hMι N
  have hdiff : MemW0 (P - M) :=
    Auto.aux_memW0_sub hP hM
  have hform_sub :
      Auto.prismForm n γ.k γ.one_le_k γ.k_le_n P
          (fun i => F i) -
        Auto.prismForm n γ.k γ.one_le_k γ.k_le_n M
          (fun i => F i) =
        Auto.prismForm n γ.k γ.one_le_k γ.k_le_n (P - M)
          (fun i => F i) := by
    exact aux_prismForm_sub γ.one_le_k γ.k_le_n P M hP hM F
  have herror :
      ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n (P - M)
          (fun i => F i)‖ₑ ≤ eLpNorm (P - M) 1 volume := by
    change ‖Auto.prismBrascampLiebForm n γ.k γ.one_le_k γ.k_le_n
        (Auto.mToK γ.k γ.one_le_k (P - M))
          (fun i x => F i x)‖ₑ ≤ _
    exact
      (Auto.prismBLInequality n γ.k γ.one_le_k γ.k_le_n
        (Auto.mToK γ.k γ.one_le_k (P - M))
        (Auto.mToK_memW0 n γ.k γ.one_le_k γ.k_le_n
          (P - M) hdiff) F hF).trans
      (Auto.mToK_eLpNorm_one_le n γ.k γ.one_le_k γ.k_le_n
        (P - M) hdiff)
  have hpartial :
      ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n P
          (fun i => F i)‖ₑ ≤ prismMultiplierIndexPartialAbsoluteSum γ Mι F N := by
    dsimp [P]
    exact aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le γ Mι hMι F N
  calc
    ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n M
        (fun i => F i)‖ₑ =
        ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n P
            (fun i => F i) -
          Auto.prismForm n γ.k γ.one_le_k γ.k_le_n (P - M)
            (fun i => F i)‖ₑ := by
          rw [← hform_sub]
          congr 1
          ring
    _ ≤ ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n P
            (fun i => F i)‖ₑ +
          ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n (P - M)
            (fun i => F i)‖ₑ := enorm_sub_le
    _ ≤ prismMultiplierIndexPartialAbsoluteSum γ Mι F N +
          eLpNorm (P - M) 1 volume := add_le_add hpartial herror
    _ ≤ (⨆ N : ℕ, prismMultiplierIndexPartialAbsoluteSum γ Mι F N) +
          eLpNorm (mKernelMultiplierIndexPartialSum γ Mι N - M) 1 volume := by
      dsimp [P]
      gcongr
      exact le_iSup (fun N : ℕ => prismMultiplierIndexPartialAbsoluteSum γ Mι F N) N
end Auto
