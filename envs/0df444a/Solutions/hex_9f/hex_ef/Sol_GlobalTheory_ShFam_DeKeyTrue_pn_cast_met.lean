-- Prove2me | solution 1 for GlobalTheory.ShFam.DeKeyTrue.pn_cast_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:49:27.489887+00:00
-- url     : https://prove2.me/submissions/298f20ae-43ac-4629-9d2d-09a20a4063c0

import Mathlib
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLUBRangeOfMatch
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphismOrthogonalPointStatement
import Definitions.hex_fe.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelationStatement
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPnHodgeLwEq
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_ShFam_LocTie_pts
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue GlobalTheory.Toroidal
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue
namespace GlobalTheory.ShFam.DeKeyTrue
theorem _root_.solution {D : D7} {Y : GlobalTheory.ProjVar.Var D.what₂.LL} {σ : D.what₂.LL →+* ℂ} {Δ Δ' : Y.Dv} (e : Δ = Δ')
    (m : (cxSt D.what₂.LL).Met Y σ Δ) (f : (cxSt D.what₂.LL).FnC Y σ) (p : Y.pts σ) :
    (geoTrue D.what₂.LL).pn Y σ Δ' (e ▸ m) f p = (cxSt D.what₂.LL).pn Y σ Δ m f p := by
  subst e; rfl
end GlobalTheory.ShFam.DeKeyTrue
