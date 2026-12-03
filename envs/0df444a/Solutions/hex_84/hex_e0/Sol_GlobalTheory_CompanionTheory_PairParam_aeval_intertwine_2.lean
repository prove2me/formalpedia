-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PairParam.aeval_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:06:05.683094+00:00
-- url     : https://prove2.me/submissions/23a362a9-398f-4fd8-bfab-40fbac60994e

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_a1.hex_5c.Thm_UpperTheory_Reformulated_B_AevalIntertwining_aeval_intertwine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (φ : M →ₗ[K] N)
    (f : Module.End K M) (f' : Module.End K N) (h : ∀ x, φ (f x) = f' (φ x)) (p : K[X]) (x : M) :
    φ (aeval f p x) = aeval f' p (φ x) :=
  _root_.UpperTheory.Reformulated.B.AevalIntertwining.aeval_intertwine φ f f' h p x
end GlobalTheory.CompanionTheory.PairParam
