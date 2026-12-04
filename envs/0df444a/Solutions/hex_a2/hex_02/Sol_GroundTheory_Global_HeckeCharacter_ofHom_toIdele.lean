-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.ofHom_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:46.536692+00:00
-- url     : https://prove2.me/submissions/1223d6f8-4c60-4384-b295-f2d009052f30

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable {G : Type*} [Group G]
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (q : IdeleGroup K →* G) (hq : IsOpen (q.ker : Set (IdeleGroup K)))
    (hK : (IdeleGroup.diagonal K).range ≤ q.ker) (ψ : G →* Circle) (x : IdeleGroup K) :
    (ofHom q hq hK ψ).toIdele x = ψ (q x) :=
  rfl
end GroundTheory.Global.HeckeCharacter
