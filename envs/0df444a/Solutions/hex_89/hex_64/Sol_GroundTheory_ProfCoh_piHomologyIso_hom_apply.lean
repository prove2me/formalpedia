-- Prove2me | solution 1 for GroundTheory.ProfCoh.piHomologyIso_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:38:46.894738+00:00
-- url     : https://prove2.me/submissions/4b8f6359-3769-40c7-9de5-0641f9325578

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom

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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (h : (piComplex K).homology n) (v : ι) :
    (piHomologyIso K n).hom.hom h v = (HomologicalComplex.homologyMap (piProj K v) n).hom h :=
  rfl
end GroundTheory.ProfCoh
