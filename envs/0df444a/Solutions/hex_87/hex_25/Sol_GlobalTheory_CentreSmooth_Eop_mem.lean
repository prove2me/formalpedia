-- Prove2me | solution 1 for GlobalTheory.CentreSmooth.Eop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:33.50941+00:00
-- url     : https://prove2.me/submissions/cf8b54ea-c2f4-467d-90e6-e221df4773ac

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply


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
theorem _root_.solution (τ : E →+* ℂ) (i j : Fin a) : Eop (a := a) τ i j ∈ Algebra.adjoin ℂ (Set.range (lie E a)) := by
  unfold Eop
  refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ ?_ (Subalgebra.smul_mem _ ?_ _)) _ <;>
    · rw [lieS_apply]; exact Algebra.subset_adjoin ⟨_, rfl⟩
end GlobalTheory.CentreSmooth
