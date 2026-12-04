-- Prove2me | solution 1 for P2M_GlobalTheory_PairWeightArith_aM_cast__e6555e342003
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:39.713489+00:00
-- url     : https://prove2.me/submissions/784c504d-4478-4fd6-bea0-d67a412b3f61

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_c7.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_InfinityTypes
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Theorems.hex_99.hex_8c.Thm_GlobalTheory_PairWeightArith_aM_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.DivisionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes Formalism.L2.NTheta
open GlobalTheory GlobalTheory.PairWeightArith
variable (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau)
namespace GlobalTheory.PairWeightArith
theorem _root_.solution {a : ℕ} (ha : a < qS D i τ) : (aM D i τ a : ℚ) = -dRowQ D i τ (qS D i τ - 1 - a) := by
  rw [← aM_cast D i τ (by omega)]
  congr 2
  omega
end GlobalTheory.PairWeightArith
