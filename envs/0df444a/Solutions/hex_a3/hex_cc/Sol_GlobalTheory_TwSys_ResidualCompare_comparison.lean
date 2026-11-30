-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:15.571918+00:00
-- url     : https://prove2.me/submissions/b3b34fa5-6a9b-48ea-bb4d-02d2f4277a91

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_10.hex_fa.Thm_GlobalTheory_TwSys_ResidualCompare_atLevel_iff
import Theorems.hex_11.hex_c0.Thm_GlobalTheory_TwSys_ResidualCompare_residual_bound_iff_free_level
import Theorems.hex_b8.hex_47.Thm_GlobalTheory_TwSys_ResidualCompare_residualBoundOn_iff_sharp
import Theorems.hex_21.hex_fb.Thm_GlobalTheory_TwSys_ResidualCompare_residual_bound_of_bound_on_sets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution :
    (∀ (i : X.Tw) (T : Set (X.Sig i)) (R n M : ℕ), 1 ≤ M → (AtLevel₁ bkP i T R n M ↔ AtLevel₂ bkP i T R n M)) ∧
    (ResidualBoundOddPrimes bkP ↔ ∀ (i : X.Tw) (T : Set (X.Sig i)), nu X i = 0 → (∀ s ∈ T, GalHyp bkP i s) →
      ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₂ bkP i T R n M) ∧
    (∀ (i : X.Tw) (T : Set (X.Sig i)), ResidualBoundOn bkP i T ↔ (nu X i = 0 → (∀ s ∈ T, GalHyp bkP i s) →
      ∃ R : ℕ, ∀ M : ℕ, 4 * D.R.r * R + 1 < X.l i ^ M → AtLevel₁ bkP i T R (4 * D.R.r * R) M)) ∧
    ((∀ (i : X.Tw) (T : Set (X.Sig i)), ResidualBoundOn bkP i T) → ResidualBoundOddPrimes bkP) :=
  ⟨fun i T R n _ hM => atLevel_iff bkP i T R n hM, residual_bound_iff_free_level bkP, residualBoundOn_iff_sharp bkP,
    residual_bound_of_bound_on_sets bkP⟩
end GlobalTheory.TwSys.ResidualCompare
