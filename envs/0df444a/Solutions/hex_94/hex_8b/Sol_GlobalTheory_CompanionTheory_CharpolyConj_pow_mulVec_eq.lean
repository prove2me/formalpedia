-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CharpolyConj.pow_mulVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:09.544682+00:00
-- url     : https://prove2.me/submissions/3565010f-cad6-411e-bc9c-4e3079a0b57c

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_03.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparable
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.LeviDesc.Krylov
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharpolyConj
namespace GlobalTheory.CompanionTheory.CharpolyConj
theorem _root_.solution {F : Type} [CommRing F] [Nontrivial F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) :
    Matrix.mulVec (y ^ r) e = ∑ l : Fin r, (-y.charpoly.coeff l) • Matrix.mulVec (y ^ (l : ℕ)) e := by
  have hch : Polynomial.aeval y y.charpoly = 0 := Matrix.aeval_self_charpoly y
  have hdeg : y.charpoly.natDegree = r := by simpa using Matrix.charpoly_natDegree_eq_dim y
  have hmon : y.charpoly.coeff r = 1 := by
    have := y.charpoly_monic.coeff_natDegree
    rwa [hdeg] at this
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmon, one_smul] at hch
  have hy : y ^ r = -∑ l ∈ Finset.range r, y.charpoly.coeff l • y ^ l := eq_neg_of_add_eq_zero_right hch
  rw [hy, Finset.sum_range (fun l => y.charpoly.coeff l • y ^ l), Matrix.neg_mulVec, Matrix.sum_mulVec,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mulVec, neg_smul]
end GlobalTheory.CompanionTheory.CharpolyConj
