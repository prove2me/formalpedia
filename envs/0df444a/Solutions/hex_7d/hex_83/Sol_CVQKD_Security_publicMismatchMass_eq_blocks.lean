-- Prove2me | solution 1 for CVQKD.Security.publicMismatchMass_eq_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:24.465823+00:00
-- url     : https://prove2.me/submissions/61cb44c7-a18d-4529-9fbb-cef0304726ad

import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section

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

theorem solution (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) :
    publicMismatchMass p h ρ =
      ∑ f, ∑ b, ∑ a, if a = b then 0 else realTrace (publicJointBlocks p h ρ (f,(a,b))) := by
  simp only [publicMismatchMass, mismatchMass, publicJointBlocks, map_smul,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp
