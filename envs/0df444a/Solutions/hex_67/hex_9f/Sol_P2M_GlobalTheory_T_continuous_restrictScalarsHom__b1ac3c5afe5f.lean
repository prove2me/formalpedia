-- Prove2me | solution 1 for P2M_GlobalTheory_T_continuous_restrictScalarsHom__b1ac3c5afe5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:38.558258+00:00
-- url     : https://prove2.me/submissions/a36b71c8-7346-4f51-a5df-63e15615b7bb

import Mathlib
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrull
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrullStatement
import Theorems.hex_b9.hex_c9.Thm_GlobalTheory_restrictScalarsHom_continuous_krull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (K : IntermediateField E Ω), Continuous (AlgEquiv.restrictScalarsHom E : G K Ω →* G E Ω) := by
  first | exact @GlobalTheory.restrictScalarsHom_continuous_krull | exact GlobalTheory.restrictScalarsHom_continuous_krull | (intros; apply GlobalTheory.restrictScalarsHom_continuous_krull <;> assumption)
end _root_.GlobalTheory.T
