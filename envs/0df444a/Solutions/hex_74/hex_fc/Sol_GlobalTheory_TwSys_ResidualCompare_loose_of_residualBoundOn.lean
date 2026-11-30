-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.loose_of_residualBoundOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:55.375691+00:00
-- url     : https://prove2.me/submissions/54e8c77a-426f-4d79-9303-642fdcea90db

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_b8.hex_47.Thm_GlobalTheory_TwSys_ResidualCompare_residualBoundOn_iff_sharp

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
theorem _root_.solution {i : X.Tw} {T : Set (X.Sig i)} (h : ResidualBoundOn bkP i T) (hl : nu X i = 0)
    (hT : ∀ s ∈ T, GalHyp bkP i s) : ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₁ bkP i T R n M := by
  obtain ⟨R, hR⟩ := (residualBoundOn_iff_sharp bkP i T).1 h hl hT
  refine ⟨R, 4 * D.R.r * R, 4 * D.R.r * R + 1, fun M hM => hR M ?_⟩
  exact lt_of_le_of_lt hM (Nat.lt_pow_self (X.lPrime i).out.one_lt)
end GlobalTheory.TwSys.ResidualCompare
