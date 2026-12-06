-- Prove2me | solution 1 for GroundTheory.Global.HasDirichletDensity.union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:02.832774+00:00
-- url     : https://prove2.me/submissions/40fc965a-65fd-41b2-8dcc-8fd119cca51d

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_07.hex_25.Thm_GroundTheory_Global_primeIdealZetaSum_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
namespace GroundTheory.Global
namespace HasDirichletDensity
theorem _root_.solution {A B : Set (HeightOneSpectrum (𝓞 K))} {a b : ℝ}
    (hA : A.HasDirichletDensity a) (hB : B.HasDirichletDensity b) (hd : Disjoint A B) :
    (A ∪ B).HasDirichletDensity (a + b) := by
  unfold Set.HasDirichletDensity at *
  refine (hA.add hB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeIdealZetaSum_union hd hs, add_div]
end HasDirichletDensity
end GroundTheory.Global
