-- Prove2me | solution 1 for GroundTheory.ProfCoh.idelesLimitCohomologyEquiv_levelInfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:30:25.408262+00:00
-- url     : https://prove2.me/submissions/372c696e-d66d-4f15-8035-cd5fa54512a6

import Mathlib
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Places
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
import Definitions.hex_c9.hex_70.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits
import Theorems.hex_f8.hex_cf.Thm_GroundTheory_ProfCoh_limitCohomologyEquiv_levelInfl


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
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global FiniteSubfield
  IdeleLimit DirectSum
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
variable {K}
namespace GroundTheory.ProfCoh
theorem _root_.solution (ι : LocalEmbeddings K) {n : ℕ} (hn : 1 ≤ n) (p : GLevel K)
    (y : cohomology (ideleRep K.1 p.1.1) n) (v : Place K.1) :
    idelesLimitCohomologyEquiv ι hn ((levelInfl K p.1 n).hom y) v =
      ι.localInflHom n v p (ι.places.shapiro n v p ((cohomologyMap (placeProj v) n).hom y)) :=
  limitCohomologyEquiv_levelInfl _ _ hn p y v
end GroundTheory.ProfCoh
