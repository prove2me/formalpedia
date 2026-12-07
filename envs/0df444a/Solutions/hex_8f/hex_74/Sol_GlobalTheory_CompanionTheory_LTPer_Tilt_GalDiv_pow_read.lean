-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.GalDiv.pow_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:58.213823+00:00
-- url     : https://prove2.me/submissions/655d5186-188f-4d8c-a094-a735c65503db

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Definitions.hex_bd.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTeichmullerSequenceCompatibility
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt GlobalTheory.CompanionTheory.LTPer.Tilt.GalDiv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LTPer.Tilt.GalDiv
theorem _root_.solution (N : ℕ) (a y : Tl l) (b : ℕ → Tl l) (D : ℕ) :
    (a - ∑ i ∈ Finset.range D, b i * y ^ i) ^ l ^ N =
      a ^ l ^ N - ∑ i ∈ Finset.range D, b i ^ l ^ N * (y ^ l ^ N) ^ i := by
  rw [sub_pow_char_pow, sum_pow_char_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i]
end GlobalTheory.CompanionTheory.LTPer.Tilt.GalDiv
