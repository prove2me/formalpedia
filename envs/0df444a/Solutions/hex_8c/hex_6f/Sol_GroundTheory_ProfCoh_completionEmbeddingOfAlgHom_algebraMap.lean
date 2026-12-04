-- Prove2me | solution 1 for GroundTheory.ProfCoh.completionEmbeddingOfAlgHom_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:37.224015+00:00
-- url     : https://prove2.me/submissions/49300dd6-b227-4c0e-abed-992e1668e16a

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Theorems.hex_c7.hex_a0.Thm_GroundTheory_ProfCoh_tensorLiftOfAlgHom_algebraMap
import Theorems.hex_0d.hex_cf.Thm_GroundTheory_ProfCoh_tensorLiftOfAlgHom_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : L) :
    completionEmbeddingOfAlgHom j (algebraMap L ((placeOfAlgHom j).1.adicCompletion L) x) = j x := by
  rw [← tensorLiftOfAlgHom_algebraMap j x, tensorLiftOfAlgHom_eq]
  rfl
end GroundTheory.ProfCoh
