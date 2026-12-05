-- Prove2me | solution 1 for GlobalTheory.EPartChart.tmul_vec_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:52:49.669558+00:00
-- url     : https://prove2.me/submissions/4401ee3b-1e70-4bd1-a517-8442fd5e75d2

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_e5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentPartCompletedLatticeLocalChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.EPartChart
open IsDedekindDomain Formalism.L2.NTheta
theorem solution {D : D7} {n : ℕ} (b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) (a : D.host.E) (c : Fin n → D.host.E) :
    (fun i => b ⊗ₜ[D.host.F] (a • c) i) = finPart D (incA D a) • (fun i => b ⊗ₜ[D.host.F] c i) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  change _ = ((1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) ⊗ₜ[D.host.F] a) * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
