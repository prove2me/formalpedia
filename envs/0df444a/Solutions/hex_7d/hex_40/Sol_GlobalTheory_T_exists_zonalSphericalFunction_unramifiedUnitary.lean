-- Prove2me | solution 1 for GlobalTheory.T.exists_zonalSphericalFunction_unramifiedUnitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:08.058202+00:00
-- url     : https://prove2.me/submissions/8cd8eca0-fd8e-4849-8fe6-59eb52c2d55e

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_9a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitaryStatement
import Theorems.hex_52.hex_ec.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZonalExists_exists_isZonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ), IsUnramInv ϖ σ q → ∀ α : Fin (n / 2) → ℂˣ, ∃ w : GU σ n → ℂ, GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.IsZonal ϖ q α w := by
  first | exact @GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.exists_isZonal | exact GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.exists_isZonal | (intros; apply GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.exists_isZonal <;> assumption)
