-- Prove2me | solution 1 for GlobalTheory.FockInclHarm.pderiv_polIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:53:48.459921+00:00
-- url     : https://prove2.me/submissions/8eb66fa0-bd3c-4298-baa6-b0d347284094

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_da.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLe
import Theorems.hex_ea.hex_4b.Thm_GlobalTheory_FockInclHarm_incl_injective
import Theorems.hex_d0.hex_9d.Thm_GlobalTheory_AdLat_UnitRoot_incl_injective
import Theorems.hex_41.hex_9a.Thm_GlobalTheory_SmoothDescent_incl_injective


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
noncomputable section
open GlobalTheory GlobalTheory.FockInclHarm
open MvPolynomial
variable {P Q R S : ℕ}
namespace GlobalTheory.FockInclHarm
theorem _root_.solution (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (a : Ix P Q) (c : Ix R S) (g : Pol P Q R S) :
    pderiv ((a, skipIx r₀ s₀ c) : Ln P Q (R + 1) (S + 1)) (polIncl P Q r₀ s₀ g) =
      polIncl P Q r₀ s₀ (pderiv ((a, c) : Ln P Q R S) g) :=
  pderiv_rename (incl_injective r₀ s₀) (a, c) g
end GlobalTheory.FockInclHarm
