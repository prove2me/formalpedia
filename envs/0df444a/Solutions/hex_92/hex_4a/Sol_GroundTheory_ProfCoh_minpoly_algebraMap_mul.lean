-- Prove2me | solution 1 for GroundTheory.ProfCoh.minpoly_algebraMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:44.718184+00:00
-- url     : https://prove2.me/submissions/f7a8592f-dd0b-4a01-80ff-34ba716e6e18

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne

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
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
attribute [local instance] nontriviallyNormedFieldAdicCompletion
namespace GroundTheory.ProfCoh
theorem _root_.solution {c : v.adicCompletion K.1} (hc : c ≠ 0)
    (α : AlgebraicClosure (v.adicCompletion K.1)) :
    minpoly (v.adicCompletion K.1) (algebraMap _ _ c * α) =
      scaleRoots (minpoly (v.adicCompletion K.1) α) c := by
  have hint : ∀ x : AlgebraicClosure (v.adicCompletion K.1), IsIntegral (v.adicCompletion K.1) x :=
    fun x ↦ Algebra.IsIntegral.isIntegral x
  have hdvd : ∀ (d : v.adicCompletion K.1) (x : AlgebraicClosure (v.adicCompletion K.1)),
      minpoly (v.adicCompletion K.1) (algebraMap _ _ d * x) ∣
        scaleRoots (minpoly (v.adicCompletion K.1) x) d :=
    fun d x ↦ minpoly.dvd _ _ (scaleRoots_aeval_eq_zero (minpoly.aeval _ x))
  have hmon : ∀ (d : v.adicCompletion K.1) (x : AlgebraicClosure (v.adicCompletion K.1)),
      (scaleRoots (minpoly (v.adicCompletion K.1) x) d).Monic :=
    fun d x ↦ (monic_scaleRoots_iff d).2 (minpoly.monic (hint x))
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hint _)) (hmon c α) (hdvd c α) ?_).symm
  rw [natDegree_scaleRoots]
  have h2 := natDegree_le_of_dvd (hdvd c⁻¹ (algebraMap _ _ c * α)) (hmon _ _).ne_zero
  rwa [natDegree_scaleRoots, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h2
end GroundTheory.ProfCoh
