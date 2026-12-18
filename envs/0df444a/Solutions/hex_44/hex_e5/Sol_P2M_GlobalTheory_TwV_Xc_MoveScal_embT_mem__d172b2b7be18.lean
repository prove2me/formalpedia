-- Prove2me | solution 1 for P2M_GlobalTheory_TwV_Xc_MoveScal_embT_mem__d172b2b7be18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:55:28.068897+00:00
-- url     : https://prove2.me/submissions/122abd3c-5a30-4f88-a576-352535808be2

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_55.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeMovedLatticeTupleStatement
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharDeterminantIdealUnitarySmulSelfDual
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueArithmeticElementAtSiteStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SystemWeightsEqShiftedCharacterExponentsStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleMoveScalarPowerOfP
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.MoveScal
namespace GlobalTheory.TwV.Xc.MoveScal
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (x : D.host.E) : TaylorLogMetric.embT D τ x ∈ TaylorLogMetric.Qbar := by
  rw [mem_algebraicClosure_iff']
  exact (Algebra.IsIntegral.isIntegral x).map (TaylorLogMetric.embT D τ).toRatAlgHom
end GlobalTheory.TwV.Xc.MoveScal
