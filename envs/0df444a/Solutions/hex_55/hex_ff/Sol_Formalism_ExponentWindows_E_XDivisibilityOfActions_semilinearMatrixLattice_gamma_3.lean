-- Prove2me | solution 3 for Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_gamma
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:12:08.257099+00:00
-- url     : https://prove2.me/submissions/ffcb1642-46ed-4d89-95ac-37ca5f047eea

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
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
theorem solution (n : ℕ) {r : ℕ} (Gi : Matrix (Fin r) (Fin r) (PowerSeries O)) (i : ZMod n)
    (y : Fin r → PowerSeries O) : (semilinearMatrixLattice B n Gi).γ i y = Gi.mulVec fun m => B.γ (y m) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold semilinearMatrixLattice; try unfold Gi.mulVec; first | rfl | omega | ring | norm_num | simp_all | grind)
