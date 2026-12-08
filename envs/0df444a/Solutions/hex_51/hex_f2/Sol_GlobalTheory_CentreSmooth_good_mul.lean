-- Prove2me | solution 1 for GlobalTheory.CentreSmooth.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:10:44.209516+00:00
-- url     : https://prove2.me/submissions/f2c7d327-c89f-4550-9428-b830e58b4d16

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]
namespace GlobalTheory.CentreSmooth
theorem _root_.solution {D D' : Module.End ℂ (Cv E a)} (h : Good ν D) (h' : Good ν D') : Good ν (D * D') := by
  intro G hG
  obtain ⟨j2, i2⟩ := h' G hG
  obtain ⟨j1, i1⟩ := h _ j2
  refine ⟨j1, fun α hα hI => ?_⟩
  have e2 := i2 α hα hI
  have hI' : (fun x => ∫ y, α y * (D' (G y)).1 x ∂ν) ∈ Cv E a := e2 ▸ (D' ⟨_, hI⟩).2
  have e3 : D' ⟨_, hI⟩ = ⟨_, hI'⟩ := Subtype.ext e2
  change (D (D' ⟨_, hI⟩)).1 = _
  rw [e3]
  exact i1 α hα hI'
end GlobalTheory.CentreSmooth
