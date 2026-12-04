-- Prove2me | solution 1 for GlobalTheory.BorelChar.ext_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:38:19.594389+00:00
-- url     : https://prove2.me/submissions/dbb39489-3072-4502-a7fd-d3f909b218c2

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_2c.hex_ff.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawaB
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_3a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelMultiplicativeEqProdDiagonalValuations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
local notation "⟪" b "⟫" => (((b : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
namespace GlobalTheory.BorelChar
theorem _root_.solution {g h : GU σ n} (e : ⟪g⟫ = ⟪h⟫) : g = h := Subtype.ext (Units.ext e)
end GlobalTheory.BorelChar
