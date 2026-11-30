-- Prove2me | solution 1 for GlobalTheory.exists_free_away_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:04.29328+00:00
-- url     : https://prove2.me/submissions/c497950e-3f0b-4f45-b15e-9a53696e1196

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
import Theorems.hex_fa.hex_73.Thm_GlobalTheory_GenericFreeness_HasBasisAway_quotient
import Theorems.hex_e0.hex_1a.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_away
import Theorems.hex_58.hex_c3.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_quotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
namespace GlobalTheory
theorem _root_.solution (A₀ : Type*) [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] (A : Type*) [CommRing A] [Algebra A₀ A] [Algebra.FiniteType A₀ A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A₀ M] [Module A M] [IsScalarTower R A₀ M]
    [IsScalarTower A₀ A M] [Module.Finite A M] (N : Submodule A₀ M) (hN : N.FG) :
    ∃ a : R, a ≠ 0 ∧ ∀ b, a ∣ b →
      Module.Free (Localization.Away b) (LocalizedModule.Away b (M ⧸ N.restrictScalars R)) := by
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_quotient R A₀ A N hN
  exact ⟨a, ha0, fun b hb => (ha.quotient.of_dvd hb).free_away⟩
end GlobalTheory
