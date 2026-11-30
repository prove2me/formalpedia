-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:14.718987+00:00
-- url     : https://prove2.me/submissions/3dc64dce-0074-46d8-b797-b7225ae9c015

import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_75.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsOfValILeOne
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Theorems.hex_6d.hex_cd.Thm_Formalism_L2_Pj_algPtLa_of
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_Pj_intFrNe_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open scoped WithZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (hN : XoNumPt Xo c) (hL : LocFld) (hE : IntFrExt Xo c) : IntFrNe Xo c (algCls Xo c) :=
  intFrNe_of (algPtLa_of hN hL) hE
end Formalism.L2.Pj
