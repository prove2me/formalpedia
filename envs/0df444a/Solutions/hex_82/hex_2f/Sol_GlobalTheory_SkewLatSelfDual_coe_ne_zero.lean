-- Prove2me | solution 1 for GlobalTheory.SkewLatSelfDual.coe_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:38:25.46477+00:00
-- url     : https://prove2.me/submissions/4c05c176-59b9-4598-aecd-377e35423cff

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
open GlobalTheory GlobalTheory.SkewLatSelfDual
open GlobalTheory.FunObj.SqNum
variable {D : D7}
namespace GlobalTheory.SkewLatSelfDual
theorem _root_.solution {𝔞 : Ideal (𝓞 D.host.E)} (h : 𝔞 ≠ ⊥) : ((𝔞 : Ideal (𝓞 D.host.E)) : FI D) ≠ 0 := by
  rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
end GlobalTheory.SkewLatSelfDual
