-- Prove2me | solution 1 for GlobalTheory.ConeSmallLawC.absE_cpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:14:23.945637+00:00
-- url     : https://prove2.me/submissions/9d0862f6-06e3-4f19-8f60-fd12c54ff5c7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_10.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaar
import Definitions.hex_ea.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHaarStabilizerIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallLawC
open GlobalTheory.ConeSmallLaw
namespace GlobalTheory.ConeSmallLawC
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x y : (AE F E)ˣ) (z : ℂ) :
    ((absE F E (x * y) : ℝ) : ℂ) ^ z = ((absE F E x : ℝ) : ℂ) ^ z * ((absE F E y : ℝ) : ℂ) ^ z := by
  rw [map_mul, NNReal.coe_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (absE F E x).2 (absE F E y).2 z
end GlobalTheory.ConeSmallLawC
