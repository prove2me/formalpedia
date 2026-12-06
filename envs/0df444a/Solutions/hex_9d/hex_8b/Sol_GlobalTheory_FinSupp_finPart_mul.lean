-- Prove2me | solution 1 for GlobalTheory.FinSupp.finPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:15.770491+00:00
-- url     : https://prove2.me/submissions/caa0a28a-d11d-471d-8c96-9a82b88fb62b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDiv
import Definitions.hex_3e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLatticeStatement
import Definitions.hex_0a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeighStatement
import Definitions.hex_b0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorStandardCharTrivialStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinSupp
namespace GlobalTheory.FinSupp
theorem _root_.solution {F : Type} [Field F] [NumberField F] (x y : AF F) :
    GlobalTheory.FinSupp.finPart F x * y = GlobalTheory.FinSupp.finPart F (x * y) :=
  Prod.ext (zero_mul _) rfl
end GlobalTheory.FinSupp
