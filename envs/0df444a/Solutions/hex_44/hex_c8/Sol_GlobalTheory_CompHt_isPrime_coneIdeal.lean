-- Prove2me | solution 1 for GlobalTheory.CompHt.isPrime_coneIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:38.89395+00:00
-- url     : https://prove2.me/submissions/83e32a39-ce06-4464-9730-53d17437585a

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal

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
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution (y : Fin N → Ω) : (coneIdeal K y).IsPrime := RingHom.ker_isPrime _
end GlobalTheory.CompHt
