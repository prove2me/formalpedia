-- Prove2me | solution 1 for GlobalTheory.cupL_anticomm_cobL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:41.886829+00:00
-- url     : https://prove2.me/submissions/fc5b96c7-637b-4cc9-95d7-6f154c517e80

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupOneCocyclesAnticommUpToCoboundary
import Theorems.hex_1b.hex_56.Thm_GlobalTheory_cupAnti_cob_of_flip
import Theorems.hex_24.hex_12.Thm_GlobalTheory_cupAnti_cob_of_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 (P.PD K) A.ρ A'.ρ m → ∀ a ∈ continuousCocycles A.ρ, ∀ b ∈ continuousCocycles A'.ρ, (CobL (P.PD K) (cupL A'.ρ m a b) ↔ CobL (P.PD K) (cupL A.ρ m.flip b a)) ∧ (a ∈ B1 A.ρ ∨ b ∈ B1 A'.ρ → CobL (P.PD K) (cupL A'.ρ m a b)) := by
  intro l _ P K LL _ _ _ O _ _ hO A A' m hm a ha b hb
  haveI : IsTopologicalRing LL := hO.2.2.2.1
  have hc : Continuous fun p : A.V × A'.V => m p.1 p.2 :=
    IsModuleTopology.continuous_bilinear_of_finite_left m
  have hc' : Continuous fun p : A'.V × A.V => m.flip p.1 p.2 :=
    IsModuleTopology.continuous_bilinear_of_finite_left m.flip
  have hχ := hm.1
  have hχ' : ∀ g x y, m.flip (A'.ρ g x) (A.ρ g y) =
      ((cycLL (P.PD K) LL g : LLˣ) : LL) * m.flip x y := fun g x y => hχ g y x
  refine ⟨⟨fun h => cupAnti_cob_of_flip _ A'.ρ A.ρ m.flip hc' hχ' hb ha h,
    fun h => cupAnti_cob_of_flip _ A.ρ A'.ρ m hc hχ ha hb h⟩, ?_⟩
  rintro (h | h)
  · exact cupAnti_cob_of_left _ A.ρ A'.ρ m hc hχ h hb
  · exact cupAnti_cob_of_flip _ A.ρ A'.ρ m hc hχ ha hb
      (cupAnti_cob_of_left _ A'.ρ A.ρ m.flip hc' hχ' h ha)
end GlobalTheory
