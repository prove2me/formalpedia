-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_zero_of_mem_be64c4e24d3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:16:07.367089+00:00
-- url     : https://prove2.me/submissions/ff18cadc-7c30-454c-ac66-0e559a886426

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_2a.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
import Theorems.hex_99.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution {f : MRing ι} (hf : f ∈ idealOver y ℤ) : aeval y f = 0 := by
  have h : idealOver y ℤ ≤ RingHom.ker (aeval y : MRing ι →ₐ[ℤ] Ω) := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, map_int, aeval_eq_eval_mConeMap, RingHom.mem_ker.mp hg, map_zero]
  exact RingHom.mem_ker.mp (h hf)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
