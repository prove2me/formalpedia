-- Prove2me | solution 1 for GlobalTheory.EtC.Tens.upper_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:11.215921+00:00
-- url     : https://prove2.me/submissions/a6467c11-9f7e-499b-9d4f-afbb27bd69ab

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC
namespace Tens
theorem _root_.solution {I J : Cx R} {U : Scheme.{0}} {w : ℤ} (n : ℤ) (x : Tens I J U w) (p) :
    Tens.upper n x p = if n ≤ p.1.2 then x p else 0 := DFinsupp.filter_apply _ _ _
end Tens
end GlobalTheory.EtC
