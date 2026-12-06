-- Prove2me | solution 1 for GlobalTheory.AdelicCoord.finPart_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:34.957558+00:00
-- url     : https://prove2.me/submissions/135cdfe5-f005-4264-aa4a-4590538a3cbc

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_AdelicCoord_secF_finPart
import Theorems.hex_be.hex_24.Thm_GlobalTheory_AdelicCoord_finPart_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoord
variable (D : D7)
namespace GlobalTheory.AdelicCoord
theorem _root_.solution (z : AE D) : finPart D z = 0 ↔ pairA D.host.F 0 1 • z = 0 := by
  constructor
  · intro h; rw [← secF_finPart, h, (secF D).map_zero]
  · intro h; rw [← finPart_smul, h, (finPart D).map_zero]
end GlobalTheory.AdelicCoord
