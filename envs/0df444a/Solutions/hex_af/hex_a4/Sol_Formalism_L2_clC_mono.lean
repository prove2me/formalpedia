-- Prove2me | solution 1 for Formalism.L2.clC_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:42.966155+00:00
-- url     : https://prove2.me/submissions/563c7ac8-820d-44bf-9937-219ff6348dc8

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (l : ℕ) [Fact l.Prime] {F F' : IntermediateField ℚ_[l] (PadicAlgCl l)} (h : F ≤ F') :
    clC l F ≤ clC l F' := by
  intro x hx
  refine ⟨?_, hx.2⟩
  have hm : F.toSubalgebra.toSubring.map (algebraMap (PadicAlgCl l) ℂ_[l]) ≤
      F'.toSubalgebra.toSubring.map (algebraMap (PadicAlgCl l) ℂ_[l]) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, h hy, rfl⟩
  exact Subring.topologicalClosure_minimal _ (hm.trans (Subring.le_topologicalClosure _))
    (Subring.isClosed_topologicalClosure _) hx.1
end Formalism.L2
