-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.continuous_unipAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:59:37.138482+00:00
-- url     : https://prove2.me/submissions/302b70b9-9f30-4af7-b42c-90ccdd43a02f

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Theorems.hex_55.hex_88.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_adeleSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution : Continuous (unipAt (K := K) n r v) :=
  (continuous_unipOne (K := K) (n := n) r).comp (continuous_pi fun p => (continuous_adeleSingle v).comp
    (continuous_apply p))
end GroundTheory.Automorphic.CuspidalProjection
