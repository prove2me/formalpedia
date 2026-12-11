-- Prove2me | solution 1 for GlobalTheory.FockTopA.coeff_pderiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:46.171805+00:00
-- url     : https://prove2.me/submissions/8fbfe768-fa14-48c0-9647-0c52789d533a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
import Definitions.hex_69.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalZetaIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge GlobalTheory.FockBottom
open GlobalTheory GlobalTheory.FockTopA
open MvPolynomial
namespace GlobalTheory.FockTopA
theorem _root_.solution {σ : Type} (s : σ) (γ : σ →₀ ℕ) (f : MvPolynomial σ ℂ) :
    coeff γ (pderiv s f) = ((γ s : ℂ) + 1) * coeff (γ + Finsupp.single s 1) f := by
  rw [coeff_pderiv, mul_comm]
end GlobalTheory.FockTopA
