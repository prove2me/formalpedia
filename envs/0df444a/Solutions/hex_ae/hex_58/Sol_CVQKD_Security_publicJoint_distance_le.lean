-- Prove2me | solution 1 for CVQKD.Security.publicJoint_distance_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:40.007575+00:00
-- url     : https://prove2.me/submissions/b1729429-44ab-4fab-adbd-2e449299e37a

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_02.hex_d4.Thm_CVQKD_Security_joint_distance_le
import Theorems.hex_87.hex_6f.Thm_CVQKD_Security_pairHash_positive
import Theorems.hex_d3.hex_33.Thm_CVQKD_Security_publicJoint_distance_formula

noncomputable section

section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [DecidableEq Z] in
/-- Actual Bob marginal after hashing both actual raw strings. -/
private theorem bobMarginal_pairHash (h : Z → K) (ρ : Z × Z → HermitianTC E) :
    bobMarginal (pairHash h ρ) = pushforward h (bobMarginal ρ) := by
  funext b
  calc
    _ = ∑ zz, if h zz.2 = b then ρ zz else 0 := by
      change (∑ a, ∑ zz, if (h zz.1, h zz.2) = (a,b) then ρ zz else 0) = _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro zz _
      simp only [Prod.mk.injEq]
      by_cases hb : h zz.2 = b <;> simp [hb]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      change (∑ z, ∑ a, if h z = b then ρ (a,z) else 0) =
        ∑ z, if h z = b then ∑ a, ρ (a,z) else 0
      apply Finset.sum_congr rfl
      intro z _
      by_cases hb : h z = b <;> simp [hb]
end CVQKD.Security
end

/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [DecidableEq Z]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (hρ : ∀ zz, Positive (ρ zz)) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      publicMismatchMass p h ρ + secrecyDefect p h (bobMarginal ρ) := by
  rw [publicJoint_distance_formula p hp]
  calc
    _ ≤ ∑ f, p f * (mismatchMass (pairHash (h f) ρ) +
        keyDefect (bobMarginal (pairHash (h f) ρ))) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
        (joint_distance_le _ (pairHash_positive (h f) ρ hρ)) (hp.1 f))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, bobMarginal_pairHash,
        publicMismatchMass, secrecyDefect]
