-- Prove2me | solution 1 for Auto.aux_prismForm_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:54.444726+00:00
-- url     : https://prove2.me/submissions/178471ca-e1d8-467c-9f90-a2f6ba0e402e

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c9.hex_89.Thm_Auto_aux_mToK_sub
public import Theorems.hex_f4.hex_d4.Thm_Auto_aux_prismBrascampLiebForm_sub
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M₁ M₂ : Auto.MKernel k)
    (hM₁ : MemW0 M₁) (hM₂ : MemW0 M₂)
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) :
    Auto.prismForm n k hk hkn M₁ (fun i => F i) -
      Auto.prismForm n k hk hkn M₂ (fun i => F i) =
      Auto.prismForm n k hk hkn (fun y => M₁ y - M₂ y)
        (fun i => F i) := by
  unfold Auto.prismForm
  rw [aux_mToK_sub hk M₁ M₂ hM₁ hM₂]
  exact Auto.aux_prismBrascampLiebForm_sub n k hk hkn
    (Auto.mToK k hk M₁)
    (Auto.mToK k hk M₂)
    (Auto.mToK_memW0 n k hk hkn M₁ hM₁)
    (Auto.mToK_memW0 n k hk hkn M₂ hM₂) F
end Auto
