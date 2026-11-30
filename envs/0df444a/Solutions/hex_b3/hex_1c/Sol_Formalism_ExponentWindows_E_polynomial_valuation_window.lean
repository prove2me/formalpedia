-- Prove2me | solution 1 for Formalism.ExponentWindows.E.polynomial_valuation_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:30.848107+00:00
-- url     : https://prove2.me/submissions/c473ae2e-45cf-4eb4-b459-b4348a58f3bd

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_58.hex_bb.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_ppval_of_le
import Theorems.hex_f3.hex_9b.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_kapExpWin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PPvalWin := by
  intro O _ u ℓ E kap JS JS' hp hV K K' a y a' y' R R' hW hW' hk hk'
  have h1 : (kapExp ℓ E JS : ℝ) ≤ kap := (kapExpWin ℓ E JS K a y R hp hW).trans hk
  have h2 : (kapExp ℓ E JS' : ℝ) ≤ kap := (kapExpWin ℓ E JS' K' a' y' R' hp hW').trans hk'
  have h1' : kapExp ℓ E JS ≤ kap := by exact_mod_cast h1
  have h2' : kapExp ℓ E JS' ≤ kap := by exact_mod_cast h2
  exact ppval_of_le u ℓ E kap JS JS' hp hV (by omega)
end Formalism.ExponentWindows.E
