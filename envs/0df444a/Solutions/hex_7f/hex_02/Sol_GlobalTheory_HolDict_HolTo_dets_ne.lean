-- Prove2me | solution 1 for GlobalTheory.HolDict.HolTo.dets_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:45:54.182308+00:00
-- url     : https://prove2.me/submissions/09bd0f8d-494d-4f0b-9bbf-0d10cb82f804

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
import Theorems.hex_f2.hex_59.Thm_GlobalTheory_HolDict_HolTo_det_diag_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HolDict.HolTo
theorem _root_.solution {H x : Mt n} {q : ℕ} (h : OrthFr H q x) : H.det ≠ 0 ∧ x.det ≠ 0 := by
  have h2 := congrArg Matrix.det h.2
  rw [Matrix.det_mul, Matrix.det_mul] at h2
  have h3 : (xᴴ).det * H.det * x.det ≠ 0 := h2 ▸ det_diag_ne q
  exact ⟨fun h0 => h3 (by rw [h0]; ring), fun h0 => h3 (by rw [h0]; ring)⟩
end GlobalTheory.HolDict.HolTo
