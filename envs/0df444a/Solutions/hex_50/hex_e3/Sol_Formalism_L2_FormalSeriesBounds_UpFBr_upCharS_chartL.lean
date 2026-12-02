-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.upCharS_chartL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:23.489927+00:00
-- url     : https://prove2.me/submissions/dd5478c2-50a5-4e25-88ca-6cbce0ab4d21

import Definitions.hex_5f.hex_46.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSfI
import Definitions.hex_e2.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlP
import Definitions.hex_3d.hex_f7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrFin
import Theorems.hex_a8.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_Pl_place_doubling_condition
import Theorems.hex_76.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_upCharS_at_chartL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {C3 : IntChart T io y}
variable {C : Type} [Field C] [CharZero C] {V : VF C} {ie : T.Fr →+* C}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution (hL : UpFLaw V.l T.V (𝓞 E) (chD C3.ch) C3.FT C3.actT)
    (hie : EmbOK T V ie) (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E))))
    {k : ℕ} {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ie k Y)
    {Orb : Type} {d : ℕ} [NeZero d] {lab : LabS E C Orb d} (ha : LabSArith V io ie lab) (hg : LabSGeo C3 ie Y lab)
    (hr : lab.RankOK Dw) (o : Orb) (Hc : ∀ g, (Y.rawSelf (selfOfLab ha hg o)).CartHyp V g) :
    UPCharSelfSt Y (selfOfLab ha hg o) Hc :=
  upCharS_at_chartL Pl.place_doubling_condition hL hie hd hY ha hg hr o Hc
end Formalism.L2.FormalSeriesBounds.UpFBr
