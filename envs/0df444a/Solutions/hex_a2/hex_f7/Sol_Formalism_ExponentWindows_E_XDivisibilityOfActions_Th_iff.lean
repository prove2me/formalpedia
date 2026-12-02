-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.Th_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:36:41.716149+00:00
-- url     : https://prove2.me/submissions/5ed3229b-1719-4760-8a9e-c07ddfa8f3cc

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_11.hex_62.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_unit_prod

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (hU : S.UnitsAt) {s : ℕ} (hs : s < ell) (g : ℕ) (e : S.Lv) :
    B.Th ell g • e ∈ S.Nl s ↔ B.p s ^ g • e ∈ S.Nl s := by
  classical
  have hsplit : B.Th ell g = (∏ s' ∈ (Finset.range ell).erase s, B.p s' ^ g) * B.p s ^ g := by
    simp only [Base.Th]
    rw [Finset.prod_erase_mul _ _ (Finset.mem_range.2 hs)]
  rw [hsplit, mul_smul]
  constructor
  · intro h
    refine unit_prod S hU hs g _ (fun s' hs' => ?_) h
    exact ⟨Finset.mem_range.1 (Finset.mem_of_mem_erase hs'), Finset.ne_of_mem_erase hs'⟩
  · intro h
    exact Submodule.smul_mem _ _ h
end Formalism.ExponentWindows.E.XDivisibilityOfActions
