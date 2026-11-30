-- Prove2me | solution 1 for Formalism.L2.Pj.srel_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:36:21.89753+00:00
-- url     : https://prove2.me/submissions/360dc145-15c5-4cba-9dc9-71787ee870e4

import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Theorems.hex_10.hex_fd.Thm_Formalism_L2_Pj_srel_iff
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] {y y' : FrPt Xo c S} (hx : y'.x = y.x) {a b : S}
    (ha : SRel a y y') (hb : SRel b y y') : a = b := by
  obtain ⟨pa, pa1, pa2, pa3⟩ := ha
  obtain ⟨pb, pb1, pb2, pb3⟩ := hb
  have ea := (srel_iff hx y.s y'.s pa pa1 pa2 a).1 pa3
  have eb := (srel_iff hx y.s y'.s pb pb1 pb2 b).1 pb3
  obtain ⟨a', -, hu⟩ := y.gen (hx ▸ y'.s)
  exact (hu a ea).trans (hu b eb).symm
end Formalism.L2.Pj
