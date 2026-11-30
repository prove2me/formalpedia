-- Prove2me | solution 1 for GlobalTheory.LocalH1Finiteness.finite_H1fV_matRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:34.51975+00:00
-- url     : https://prove2.me/submissions/cf08b8e1-333c-4d0a-b463-0d359799f82c

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_50.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensional
import Theorems.hex_37.hex_ae.Thm_GlobalTheory_LocalH1Finiteness_finite_continuous_cocycles_matRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open GlobalTheory GlobalTheory.LocalH1Finiteness
namespace GlobalTheory.LocalH1Finiteness
theorem _root_.solution : Formalism.GaloisCohomology.LocalFinitenessK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (K LL : FinExt l) (k : ℕ) (M : ↥(GK K) →* Matrix (Fin k) (Fin k) ↥LL.1),
    Continuous (fun g => M g) → (∀ g a b, ‖((M g a b : ↥LL.1) : Om l)‖ ≤ 1) →
    Module.Finite ↥LL.1 (FiniteCohomology (P.PD K) (matRep M)) := by
  intro hK l _ P K LL k M hM hi
  have h1 := finite_continuous_cocycles_matRep hK K LL M hM hi
  have h2 : Module.Finite ↥LL.1 (finiteCocycles (P.PD K) (matRep M)) :=
    Module.Finite.of_injective (Submodule.inclusion (fun _ hx => hx.1 :
      finiteCocycles (P.PD K) (matRep M) ≤ continuousCocycles (matRep M))) (Submodule.inclusion_injective _)
  exact Module.Finite.quotient _ _
end GlobalTheory.LocalH1Finiteness
