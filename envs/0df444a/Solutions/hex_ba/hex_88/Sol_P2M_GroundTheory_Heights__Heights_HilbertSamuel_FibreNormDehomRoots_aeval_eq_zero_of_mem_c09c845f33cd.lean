-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_eq_zero_of_mem_c09c845f33cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:55.835774+00:00
-- url     : https://prove2.me/submissions/74d550ec-c616-44c4-ad88-3a8e9e4fe38a

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
import Theorems.hex_14.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_eval_mConeMap_6692ec566943
import Theorems.hex_0d.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_eval_mConeMap_98a0bb99d678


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
theorem _root_.solution {y : (Σ k, ι k) → Ω} {f : MRing ι} (hf : f ∈ mCoordIdeal y) (t : K → Ω) :
    aeval (fun p => y p * t p.1) f = 0 := by
  rw [← eval_mConeMap, RingHom.mem_ker.1 hf, map_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
