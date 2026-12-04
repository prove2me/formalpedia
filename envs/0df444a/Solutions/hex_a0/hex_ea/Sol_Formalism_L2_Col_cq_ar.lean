-- Prove2me | solution 1 for Formalism.L2.Col.cq_ar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:44.474152+00:00
-- url     : https://prove2.me/submissions/c2ff41d6-e92a-4cbd-b3ee-83c8804937f2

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
theorem _root_.solution {a c e i v : ℕ} (hv : v < i) (hi : i < c) : a + (c - (i + 1)) * e + e ≤ a + (c - (v + 1)) * e := by
  have h1 : (c - (i + 1)) * e + e = (c - i) * e := by
    rw [show c - i = (c - (i + 1)) + 1 by omega, Nat.succ_mul]
  have h2 : (c - i) * e ≤ (c - (v + 1)) * e := Nat.mul_le_mul_right e (by omega)
  omega
end Formalism.L2.Col
