-- Prove2me | solution 1 for GlobalTheory.EtC.Sx.sub_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:16:40.714324+00:00
-- url     : https://prove2.me/submissions/dc1da71b-86df-4d44-8af2-853f39c149d8

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceSimplicesOverSubCompositeStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductAssocOfPairingAssoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
namespace Sx
theorem _root_.solution {E : Spc} {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) {j j' l : ℕ} (hj : j = j') (h : j + l ≤ N)
    (h' : j' + l ≤ N) : x.sub j l h = x.sub j' l h' := by
  subst hj
  rfl
end Sx
end GlobalTheory.EtC
