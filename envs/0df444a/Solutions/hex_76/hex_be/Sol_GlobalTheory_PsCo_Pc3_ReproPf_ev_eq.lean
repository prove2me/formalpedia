-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.ReproPf.ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:18.381341+00:00
-- url     : https://prove2.me/submissions/6280dadb-918d-4bcf-9d79-e0ad9f1d7dc2

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.PsCo.Pc3.ReproPf
theorem _root_.solution (k : KG ε) (P : Poly n) : ev (toMK k) P = eval (pt ε k) P := rfl
end GlobalTheory.PsCo.Pc3.ReproPf
