-- Prove2me | solution 1 for GlobalTheory.T.decomposition_unitary_mul_star_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:36:16.399745+00:00
-- url     : https://prove2.me/submissions/f4268de9-2552-4595-b628-88f6897a8f8c

import Mathlib
import Definitions.hex_ca.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOne
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOneStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_8e.Thm_GlobalTheory_TwV_DelB_Dec_eM_mul_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ∀ (d : Dec J std) j La, d.eM j La * star (d.eM j La) = 1) := by
  first | exact @GlobalTheory.TwV.DelB.Dec.eM_mul_star | exact GlobalTheory.TwV.DelB.Dec.eM_mul_star | (intros; apply GlobalTheory.TwV.DelB.Dec.eM_mul_star <;> assumption)
end _root_.GlobalTheory.T
