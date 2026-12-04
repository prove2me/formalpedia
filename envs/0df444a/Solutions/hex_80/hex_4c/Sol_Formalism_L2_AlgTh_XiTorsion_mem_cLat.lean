-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiTorsion.mem_cLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:30.840922+00:00
-- url     : https://prove2.me/submissions/d9cd987c-f5af-4c7a-8cef-448c7978e1d7

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiTorsion
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.AlgTh.XiTorsion
theorem _root_.solution {c : ℂ} {Λ : AddSubgroup V} {a : V} (h : a ∈ cLat c Λ) : ∃ l ∈ Λ, a = c • l := by
  unfold cLat imgLat at h
  obtain ⟨l, hl, rfl⟩ := AddSubgroup.mem_map.mp h
  exact ⟨l, hl, rfl⟩
end Formalism.L2.AlgTh.XiTorsion
