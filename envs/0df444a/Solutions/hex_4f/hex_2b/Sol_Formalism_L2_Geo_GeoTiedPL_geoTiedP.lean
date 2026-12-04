-- Prove2me | solution 1 for Formalism.L2.Geo.GeoTiedPL.geoTiedP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:17.454299+00:00
-- url     : https://prove2.me/submissions/5a78bf44-ff85-4631-a4ff-0981692c44fe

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
namespace GeoTiedPL
theorem _root_.solution {X : DivX D} {inK : X.Lev → ℕ → Prop} (h : GeoTiedPL X inK) : GeoTiedP X inK := by
  obtain ⟨F, ePl, eC, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨F, ePl, eC, h1, h2, h3, h4, h5⟩
end GeoTiedPL
end Formalism.L2.Geo
