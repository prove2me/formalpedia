-- Prove2me | solution 1 for GlobalTheory.CentreSmooth.cap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:58:21.223071+00:00
-- url     : https://prove2.me/submissions/e3618d12-77b1-4642-89f9-fa7f31a7b7e7

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
import Theorems.hex_87.hex_25.Thm_GlobalTheory_CentreSmooth_Eop_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet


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
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) : cap (a := a) τ u ∈ Algebra.adjoin ℂ (Set.range (lie E a)) := by
  let A := Algebra.adjoin ℂ (Set.range (lie E a))
  let X : Fin a → Fin a → A := fun i j => ⟨Eop τ i j, Eop_mem τ i j⟩
  have e := map_qdet A.val X (u + ((a : ℂ) - 1) / 2)
  rw [cap, show (fun i j => A.val (X i j)) = Eop τ from rfl] at *
  rw [← e]
  exact (Formalism.REAL.qdet X _).2
end GlobalTheory.CentreSmooth
