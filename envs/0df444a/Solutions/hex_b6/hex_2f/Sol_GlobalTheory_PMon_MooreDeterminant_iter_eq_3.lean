-- Prove2me | solution 3 for GlobalTheory.PMon.MooreDeterminant.iter_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:19:29.756549+00:00
-- url     : https://prove2.me/submissions/b929ec53-f89d-40da-ac18-5c896ed97cbc

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrisPlusFrobEigenvectorRatioPadicStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_5c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.MooreDeterminant
variable {B Q : Type} [CommRing B] [IsDomain B] [Field Q] [Algebra Q B]
theorem solution (φ : B →+* B) (m : ℕ) : ⇑(φ ^ m) = (⇑φ)^[m] := by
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
