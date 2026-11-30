-- Prove2me | solution 1 for Formalism.L2.Pj.intFrNe_of_numPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:38:16.16528+00:00
-- url     : https://prove2.me/submissions/827c25e4-1dc0-4293-9b54-467319417b31

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Theorems.hex_a6.hex_6b.Thm_Formalism_L2_Pj_locFld
import Theorems.hex_ba.hex_e0.Thm_P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866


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
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (hN : XoNumPt Xo c) (hE : IntFrExt Xo c) : IntFrNe Xo c (algCls Xo c) :=
  intFrNe_of' hN locFld hE
end Formalism.L2.Pj
