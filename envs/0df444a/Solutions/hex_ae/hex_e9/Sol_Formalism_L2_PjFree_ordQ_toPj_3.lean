-- Prove2me | solution 3 for Formalism.L2.PjFree.ordQ_toPj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:09:57.895973+00:00
-- url     : https://prove2.me/submissions/e38f56dd-d0c7-4ad4-b999-2a260eed50ad

import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_2d.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllFree
import Definitions.hex_36.hex_02.Def_Formalism_LocalToGlobal_ProjectiveLattices_UniqFree
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatIndep
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_9c.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridgeU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PjFree
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
theorem solution (q : PjFree.QPt Xo c) (f : Rul Xo c) :
    Formalism.L2.Pj.ordQ Xo c q.toPj f = PjFree.ordQ Xo c q f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.L2.Pj.ordQ; try unfold q.toPj; try unfold PjFree.ordQ; first | rfl | ring | abel | norm_num | simp_all | grind)
