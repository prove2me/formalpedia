-- Prove2me | solution 1 for Formalism.L2.Col.arithmetic_exponent_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:51.556577+00:00
-- url     : https://prove2.me/submissions/8e1eb80a-7d74-4e8f-879b-92c4abcf9192

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a c e v : ℕ} (hv : v + 1 < c) : e ≤ a + (c - (v + 1)) * e := by
  have : 1 * e ≤ (c - (v + 1)) * e := Nat.mul_le_mul_right e (by omega)
  omega
end Formalism.L2.Col
