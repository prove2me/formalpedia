-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.analyticAt_comp_projJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:46.395604+00:00
-- url     : https://prove2.me/submissions/5ff6411a-6848-4a0f-9fd5-e563df4acc6c

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_a2.hex_79.Thm_GlobalTheory_Dec_PsiAn_projJ_comm
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_Dec_PsiAn_projJ_of_comm
import Theorems.hex_58.hex_f8.Thm_GlobalTheory_Dec_PsiAn_differentiable_projJ
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}
namespace GlobalTheory.Dec.PsiAn
theorem _root_.solution {ε : Fin n → Bool} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun y : Fin n → Fin n → ℂ => f (Matrix.of y)) {y | Matrix.of y ∈ KC ε})
    {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ KC ε) : AnalyticAt ℂ (fun y => f (projJ ε y)) k := by
  set s : Set (Matrix (Fin n) (Fin n) ℂ) := {y | IsUnit (projJ ε y)} with hsdef
  have hs : IsOpen s := Units.isOpen.preimage (differentiable_projJ ε).continuous
  have hks : k ∈ s := by
    show IsUnit (projJ ε k)
    rw [projJ_of_comm hk.2]
    exact hk.1
  refine GlobalTheory.SCV.analyticAt_of_differentiableOn (s := s) ?_ (hs.mem_nhds hks)
  intro y hy
  have hmaps : Set.MapsTo (fun x => (ofL n).symm (projJ ε x)) s {y | Matrix.of y ∈ KC ε} :=
    fun x hx => (show IsUnit (projJ ε x) ∧ projJ ε x * Jm ε = Jm ε * projJ ε x from ⟨hx, projJ_comm ε x⟩)
  have h1 : DifferentiableWithinAt ℂ (fun x => (ofL n).symm (projJ ε x)) s y :=
    (((ofL n).symm.differentiable.comp (differentiable_projJ ε)) y).differentiableWithinAt
  exact (hf _ (hmaps hy)).comp y h1 hmaps
end GlobalTheory.Dec.PsiAn
