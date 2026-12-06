-- Prove2me | solution 1 for GlobalTheory.ThetaCplV.mul_finIdem_mem_intFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:40:31.897281+00:00
-- url     : https://prove2.me/submissions/eb71dc63-44bb-435a-9987-13660b645562

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThetaCplV
theorem _root_.solution {a : AF F} (ha : a ∈ intFinPart F) :
    finIdem F * a ∈ GlobalTheory.AdelicPointsUnimod.intFin F := by
  refine ⟨?_, ?_⟩
  · show (0 : Ainf F) * a.1 = 0
    rw [zero_mul]
  · show (1 : Af F) * a.2 ∈ Formalism.UG.intAd F
    rw [one_mul]
    exact ha
end GlobalTheory.ThetaCplV
