-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatClosed.tf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:17:13.767702+00:00
-- url     : https://prove2.me/submissions/0581cdc9-5ad4-4ecf-971b-2b83ead99e5d

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLTorsionFreeStatement
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_dd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationLAdicClosed
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_T_lattice_filtration_l_torsion_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatClosed
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l M}
namespace GlobalTheory.CompanionTheory.LatClosed
theorem _root_.solution {m : ℕ} (h : Lat.Hyp f ξ l m) (hc : Lat.DPClosed (Lat.ι f ξ l M) (Lat.γB f ξ)) (r n : ℕ)
    (a : Lat.A f ξ l M) (H : (l : Lat.A f ξ l M) ^ n * a ∈ pdP (Lat.γ f ξ l M hc) r) :
    a ∈ pdP (Lat.γ f ξ l M hc) r := by
  induction n with
  | zero => simpa using H
  | succ n ih =>
    rw [pow_succ', mul_assoc] at H
    exact ih (GlobalTheory.T.lattice_filtration_l_torsion_free f ξ l M m h hc r _ H)
end GlobalTheory.CompanionTheory.LatClosed
