-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation.leftTr_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:09.498538+00:00
-- url     : https://prove2.me/submissions/9d709e2e-306f-4905-98fa-fb31ef163b64

import Mathlib
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
open Polynomial
variable (O : Type) [CommRing O] (F : Type) [Field F] [Algebra O F]
variable (R : Type) [CommRing R]
variable {O F}
variable (O F)
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
theorem _root_.solution (r n : ℕ) (u : Matrix (Fin r) (Fin n) F) (g : GL (Fin r) F) :
    leftTr O F R r n u (QuotientGroup.mk g) =
      phi0 O F R r n (((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * u) := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
