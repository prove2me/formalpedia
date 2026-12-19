-- Prove2me | solution 1 for CVQKD.Security.pairHash_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:05.495711+00:00
-- url     : https://prove2.me/submissions/aee058ec-e45e-4608-a5aa-dd0e49c1b91d

import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_4e.hex_7b.Thm_CVQKD_Parallel_Extraction_pushforward_positive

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
omit [Fintype K] [DecidableEq Z]

theorem solution (h : Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) (ab : K × K) : Positive (pairHash h ρ ab) :=
  pushforward_positive _ _ hρ ab
