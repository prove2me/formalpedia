-- Prove2me | solution 1 for GlobalTheory.T.transportedLattices_two_classes_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:23.098482+00:00
-- url     : https://prove2.me/submissions/3fdef501-3e4d-4c05-82c5-fc505a696fbf

import Mathlib
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticesTwoClassesAdmissible
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticesTwoClassesAdmissibleStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_b1.hex_67.Thm_GlobalTheory_TwV_adm_seam_lat_rd_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Dx cX} (t : KerEntTied ex) u μ i j c c', TaylorLogMetric.admitted D _ _ (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N j c')) := by
  first | exact @GlobalTheory.TwV.adm_seam_lat_rd_pair | exact GlobalTheory.TwV.adm_seam_lat_rd_pair | (intros; apply GlobalTheory.TwV.adm_seam_lat_rd_pair <;> assumption)
end _root_.GlobalTheory.T
