-- Prove2me | solution 1 for Formalism.L2.Geo.IsoSp.rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:41:29.548048+00:00
-- url     : https://prove2.me/submissions/11ba6388-5bd8-4307-9779-1c4e2dc9c190

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace Formalism.L2.Geo
namespace IsoSp
theorem _root_.solution {S S' : letI := D.host.cmStar; HSpace D.host.E} (h : IsoSp S S') :
    (letI := D.host.cmStar; S.rank) = (letI := D.host.cmStar; S'.rank) := by
  obtain ⟨ι, -, -⟩ := h
  letI := D.host.cmStar
  rw [← S.rank_eq, ← S'.rank_eq]
  exact ι.finrank_eq
end IsoSp
end Formalism.L2.Geo
