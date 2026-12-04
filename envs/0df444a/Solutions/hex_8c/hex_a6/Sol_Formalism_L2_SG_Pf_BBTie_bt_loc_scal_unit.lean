-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_loc_scal_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:46:58.055446+00:00
-- url     : https://prove2.me/submissions/60102627-2603-4490-ad51-8b6935f387a9

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_60.hex_c8.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_unit
import Theorems.hex_fa.hex_f7.Thm_Formalism_L2_SG_Pf_BBTie_bt_isUnit_sq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (p : PlF D) (a : Fin (D.R.rS + 1)) :
    IsUnit ((Z.M p).L.cj (sgnP D p a * frFac Z.δ p a) * (sgnP' D p a * frFac Z.δ p a)) := by
  have h1 : IsUnit (sgnP D p a * frFac Z.δ p a) := (bt_isUnit_sq (localSign_sq p a)).mul (bt_frFac_unit Z p a)
  have h2 : IsUnit (sgnP' D p a * frFac Z.δ p a) := (bt_isUnit_sq (sgnP'_sq p a)).mul (bt_frFac_unit Z p a)
  exact (h1.map (Z.M p).L.cj).mul h2
end Formalism.L2.SG.Pf.BBTie
