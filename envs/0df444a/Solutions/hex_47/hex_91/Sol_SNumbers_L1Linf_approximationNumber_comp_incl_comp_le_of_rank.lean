-- Prove2me | solution 1 for SNumbers.L1Linf.approximationNumber_comp_incl_comp_le_of_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:47:22.685799+00:00
-- url     : https://prove2.me/submissions/0d65dc3c-569b-433f-9d94-9be67e7b5fe8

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
public import Theorems.hex_4c.hex_d2.Thm_SNumbers_L1Linf_sum_norm_sq_T1_le
public import Theorems.hex_2f.hex_73.Thm_SNumbers_L1Linf_sum_norm_sq_adjoint_T2_le
public import Theorems.hex_b6.hex_ce.Thm_SNumbers_L1Linf_isCompactOperator_comp_incl_comp
public import Theorems.hex_29.hex_e6.Thm_SNumbers_L1Linf_comp_incl_comp_eq
public import Theorems.hex_a1.hex_70.Thm_SVD_mul_approximationNumber_le_of_factorization


set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]
variable (A : L2 𝕜 →L[𝕜] L1 𝕜) (B : Linf 𝕜 →L[𝕜] L2 𝕜)
namespace SNumbers.L1Linf
theorem _root_.solution {m : ℕ}
    (hrank : A.rank ≤ (m : Cardinal)) (n : ℕ) :
    approximationNumber (B.comp ((incl : L1 𝕜 →L[𝕜] Linf 𝕜).comp A)) n
      ≤ ‖A‖ * ‖B‖ / (n + 1) := by
  have key := SVD.mul_approximationNumber_le_of_factorization
    (isCompactOperator_comp_incl_comp A B hrank) (comp_incl_comp_eq A B)
    (fun u hu s => sum_norm_sq_T1_le A hu s)
    (fun v hv s => sum_norm_sq_adjoint_T2_le B hv s)
    (norm_nonneg A) (norm_nonneg B) n
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  linarith [key]
end SNumbers.L1Linf
