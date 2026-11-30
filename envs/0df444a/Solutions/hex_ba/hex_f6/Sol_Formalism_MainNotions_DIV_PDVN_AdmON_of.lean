-- Prove2me | solution 1 for Formalism.MainNotions.DIV.PDVN_AdmON_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:17.059065+00:00
-- url     : https://prove2.me/submissions/76aa6122-f138-47fe-9292-e60b165387ea

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_bd.hex_c5.Thm_Formalism_MainNotions_DIV_PDVN_AdmRun_of
import Theorems.hex_ec.hex_0d.Thm_Formalism_MainNotions_DIV_proposition_A_type_primes_admissible
import Theorems.hex_4d.hex_5e.Thm_Formalism_MainNotions_DIV_off_type_lattices_admissible_of
import Theorems.hex_65.hex_b6.Thm_Formalism_MainNotions_DIV_orbit_content_admissible_of
import Theorems.hex_fd.hex_cb.Thm_Formalism_MainNotions_DIV_CutDivD_l2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {CH : NChoice D} {Xd : DivX D}
namespace Formalism.MainNotions.DIV
theorem _root_.solution (L : SizeData₂ D) (O : PDVN.ONObj D CH Xd) (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd C6 Cd Cs CA : ℝ)
    (h : ONIn L O H C2 A2 CR CT CRd C6 CA) (lv : ONLv L O C6 Cd Cs) :
    PDVN.AdmON L O H C2 A2 CR CT CRd C6 Cd Cs CA := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, bW, b3⟩, ⟨pA, g10⟩, ⟨gA, gL'⟩, ⟨c1, c2⟩⟩ := h
  obtain ⟨l2, l4, l6, l7, l8⟩ := lv
  exact ⟨l2, PDVN_AdmRun_of O.X L H C2 A2 CR CT CRd a1 a2 g10.2 a3, PDVN_AdmRun_of O.X' L H C2 A2 CR CT CRd b1 b2 bW b3,
    proposition_A_type_primes_admissible L O CA pA, l4, off_type_lattices_admissible_of O gA gL', orbit_content_admissible_of O C6 c1 c2, l6, l7, l8, fun _ w _ _ => gA.2.1 w⟩
end Formalism.MainNotions.DIV
