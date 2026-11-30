-- Prove2me | solution 1 for GlobalTheory.T.finite_units_mod_squares_of_unramifiedQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:43.173653+00:00
-- url     : https://prove2.me/submissions/e0b811d1-527b-4c8a-baee-e0786c3a4bcc

import Mathlib
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadratic
import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadraticStatement
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_UnitLemma_UQ_finite_units_mod_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : UQ) (L : Type) [Field L] [Algebra K.E L] [FiniteDimensional K.E L], Finite (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) := by
  first | exact @GlobalTheory.UnitLemma.UQ.finite_units_mod_sq | exact GlobalTheory.UnitLemma.UQ.finite_units_mod_sq | (intros; apply GlobalTheory.UnitLemma.UQ.finite_units_mod_sq <;> assumption)
end _root_.GlobalTheory.T
