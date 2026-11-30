-- Prove2me | solution 1 for SNumbers.L1Linf.sum_norm_sq_T1_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:42:33.490028+00:00
-- url     : https://prove2.me/submissions/a6846d26-2ae7-49a7-9a54-b4b268d2bd71

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Definitions.hex_5e.hex_1b.Def_BasicResults_LittleGrothendieck
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Definitions.hex_7a.hex_16.Def_SNumbers_Examples_IdentityL1Linfty
public import Theorems.hex_a9.hex_48.Thm_SNumbers_L1Linf_sum_norm_sq_row_le_norm_sq
public import Theorems.hex_33.hex_1a.Thm_SNumbers_L1Linf_norm_T1_apply_sq
public import Theorems.hex_00.hex_d7.Thm_SVD_sum_norm_sq_apply_le_of_rows


set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]
variable (A : L2 𝕜 →L[𝕜] L1 𝕜) (B : Linf 𝕜 →L[𝕜] L2 𝕜)
namespace SNumbers.L1Linf
theorem _root_.solution {u : ℕ → L2 𝕜} (hu : SVD.OrthonormalOrZero 𝕜 u) (s : Finset ℕ) :
    ∑ k ∈ s, ‖T1 A (u k)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
  SVD.sum_norm_sq_apply_le_of_rows (norm_T1_apply_sq A)
    (sum_norm_sq_row_le_norm_sq A) hu s
end SNumbers.L1Linf
