-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:02.109206+00:00
-- url     : https://prove2.me/submissions/5c98f719-71d1-4907-abdf-9d817200e08a

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear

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
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution {J : Ideal B} {P x y w s u : B} {c m n e d : ℕ} (hϖ : ϖ ∈ S)
    (hP : ϖ ^ n * P = 1) (hs : s ∈ S) (hu : u ∈ S) (hw : w ∈ S)
    (he : c + 2 * e = n + m + d)
    (hx : x - y ^ 2 * w - ϖ ^ (m + n) * s ∈ J) (hy : y - ϖ ^ e * u ∈ J) :
    Near S ϖ J m (ϖ ^ c * P * x) := by
  refine ⟨ϖ ^ c * s + ϖ ^ d * u ^ 2 * w, S.add_mem (S.mul_mem (S.pow_mem hϖ c) hs)
    (S.mul_mem (S.mul_mem (S.pow_mem hϖ d) (S.pow_mem hu 2)) hw), ?_⟩
  have hcomb : ϖ ^ c * ϖ ^ (2 * e) = ϖ ^ n * ϖ ^ m * ϖ ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, he]
  have e1 : ϖ ^ c * P * x - ϖ ^ m * (ϖ ^ c * s + ϖ ^ d * u ^ 2 * w) =
      ϖ ^ c * P * (x - y ^ 2 * w - ϖ ^ (m + n) * s) +
        ϖ ^ c * P * (y + ϖ ^ e * u) * w * (y - ϖ ^ e * u) := by
    linear_combination (ϖ ^ (c + m) * s + ϖ ^ (m + d) * u ^ 2 * w) * hP + (P * w * u ^ 2) * hcomb
  rw [e1]
  exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ hy)
end GlobalTheory.CompanionTheory.LTPer.LogGal
