-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.ltIter_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:20.13894+00:00
-- url     : https://prove2.me/submissions/618f143e-47fa-4fc8-bc1f-6262caaabdaa

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_ltIter_succ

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution (hϖ : ϖ ∈ S) (q n : ℕ) {x : B} (hx : x ∈ S) : ltIter ϖ q n x ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [ltIter_succ]
    exact S.add_mem (S.mul_mem hϖ ih) (S.pow_mem ih q)
end GlobalTheory.CompanionTheory.LTPer.LogGal
