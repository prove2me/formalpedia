-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.Lat.bcLat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:52:42.363244+00:00
-- url     : https://prove2.me/submissions/48b6b7a2-ff48-4d09-b1e3-60ad4e89c8e9

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.Lat
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L Rl : Type} [Field K] [Field L] [AddCommGroup Rl] [Module K Rl]
variable (φ : K →+* L)
namespace GlobalTheory.CompanionTheory.Ar.Rec.Lat
theorem _root_.solution (C : Submodule K Rl) {M M' : Set Rl} (h : M ⊆ M') : bcLat φ C M ≤ bcLat φ C M' :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)
end GlobalTheory.CompanionTheory.Ar.Rec.Lat
