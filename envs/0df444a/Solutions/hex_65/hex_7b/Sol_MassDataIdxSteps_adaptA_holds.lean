-- Prove2me | solution 1 for MassDataIdxSteps.adaptA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:06.48575+00:00
-- url     : https://prove2.me/submissions/839c8a6c-973d-4367-8c9a-5884d1487863

import Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Theorems.hex_17.hex_a7.Thm_MassDataIdxSteps_adapt_of_eps
import Theorems.hex_fd.hex_3d.Thm_MassDataIdxSteps_exists_GL_latBasis_of_isSplitEquiv
import Theorems.hex_5b.hex_52.Thm_MassDataIdxSteps_exists_split_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution : ∃ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ ∧
    ∃ Q : GL (IdxD D) (FpX X p), LatBasis X p θ (reindex₂ X p Q) ∧ AdaptA X p θ Q := by
  obtain ⟨θ, hθ, hε⟩ := exists_split_eps X p
  obtain ⟨Q, hQ⟩ := exists_GL_latBasis_of_isSplitEquiv X p θ hθ
  obtain ⟨Q', h1, h2⟩ := adapt_of_eps X p θ Q hθ hε hQ
  exact ⟨θ, hθ, Q', h1, h2⟩
end MassDataIdxSteps
