-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_exists_homog__564954837950
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:10:57.880299+00:00
-- url     : https://prove2.me/submissions/de27c486-be2c-4823-9d7a-b1c0e60cbc70

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_df.hex_25.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779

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
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) (a : A) :
    ∃ (N : ℕ) (G : MvPolynomial (Fin m) R), G.IsHomogeneous N ∧ eval₂Hom c t G = a := by
  obtain ⟨g, rfl⟩ := hs a
  obtain ⟨G, h1, h2, -⟩ := exists_homog (c := c) hk g le_rfl
  exact ⟨_, G, h1, h2⟩
end ChowFormHeightComparison₂.CF.A
