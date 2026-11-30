-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbcKillN.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:13:16.533146+00:00
-- url     : https://prove2.me/submissions/1368a7c9-bb53-417c-85dc-603cd0c671a7

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_6f.hex_41.Thm_UpperTheory_Reformulated_B_Qf33_uniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {R : Type} [CommRing R] {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.LbcKillN
theorem _root_.solution {e : (Σ a, m a) ≃ n} :
    ∀ a ∈ unipRadLower R e, ∀ a' ∈ unipRadLower R e, ∀ b ∈ (leviEmb R e).range,
      ∀ b' ∈ (leviEmb R e).range, ∀ c ∈ unipRad R e, ∀ c' ∈ unipRad R e,
      a * b * c = a' * b' * c' → a = a' ∧ b = b' ∧ c = c' :=
  _root_.UpperTheory.Reformulated.B.Qf33.uniq
end GlobalTheory.CompanionTheory.LbcKillN
