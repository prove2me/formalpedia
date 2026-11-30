-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:09.981498+00:00
-- url     : https://prove2.me/submissions/e71c2c41-7908-43eb-a677-1a2350d2a285

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_7d.hex_bf.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_alg_sub
import Theorems.hex_55.hex_ff.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_semilinearMatrixLattice_gamma
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (hX : X ∣ B.γ X) (n : ℕ) {r : ℕ} {Gi Q : Matrix (Fin r) (Fin r) (PowerSeries O)}
    (hGi : Gi = 1 - (X : PowerSeries O) • Q) : (semilinearMatrixLattice B n Gi).P9 := by
  intro i y _
  have ht : ∀ m, ∃ t, B.γ (y m) - y m = X * t := fun m => X_dvd_alg_sub B.γ hX (y m)
  choose t ht using ht
  refine mem_sm.2 ⟨t - Q.mulVec (fun m => B.γ (y m)), Submodule.mem_top, ?_⟩
  rw [semilinearMatrixLattice_gamma, hGi, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_sub]
  have : (X : PowerSeries O) • t = (fun m => B.γ (y m)) - y := by
    funext m
    simp [ht m]
  rw [this]
  abel
end Formalism.ExponentWindows.E.XDivisibilityOfActions
