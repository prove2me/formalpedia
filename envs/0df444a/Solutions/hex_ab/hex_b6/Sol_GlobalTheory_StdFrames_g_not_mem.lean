-- Prove2me | solution 1 for GlobalTheory.StdFrames.g_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:22:34.06026+00:00
-- url     : https://prove2.me/submissions/2e59af6c-855a-4f16-808f-6b36f82af6ee

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_33.hex_0b.Thm_GlobalTheory_StdFrames_not_mem_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution {Q : Finset (Pl D.host.E)} (h : Formalism.IndefR.Lev.IsTwistPlaces D.host.g Q) {P : Pl D.host.E}
    (hP : P ∈ Q) : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
  obtain ⟨⟨q, hq, hc, -, hne⟩, -⟩ := h P hP
  have h1 : (q : 𝓞 D.host.E) ∈ P.asIdeal := by
    have := Ideal.absNorm_mem P.asIdeal
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply, show Nat.card (𝓞 D.host.E ⧸ P.asIdeal) = q from hc] at this
  exact not_mem_of_coprime (Nat.Coprime.mul_right ((Nat.coprime_primes hq (D.host.g_prime 0)).2 (hne 0))
    ((Nat.coprime_primes hq (D.host.g_prime 1)).2 (hne 1))) h1
end GlobalTheory.StdFrames
