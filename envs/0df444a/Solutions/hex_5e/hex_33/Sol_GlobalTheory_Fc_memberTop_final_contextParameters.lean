-- Prove2me | solution 1 for GlobalTheory.Fc.memberTop_final_contextParameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:08.199901+00:00
-- url     : https://prove2.me/submissions/62193dfb-6f07-42bb-a15b-c06c89948b9c

import Mathlib
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Definitions.hex_71.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPassesStatement
import Definitions.hex_b8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayeredDataOfGoodScaleContextsStatement
import Definitions.hex_e6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberTopFinalContextParameters
import Theorems.hex_d3.hex_2b.Thm_GlobalTheory_Mem_VolMass_volumes_eq_masses_of_unfold
import Theorems.hex_75.hex_8a.Thm_GlobalTheory_T_existsLayeredData_of_goodScaleContexts
import Theorems.hex_9f.hex_bd.Thm_GlobalTheory_T_layeredAutomorphicData_exists_of_twoPasses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution :
    StandardLattice.SiegelMassRatioCM → (∀ D : D7, StandardLattice.VolTie D → StandardLattice.VolumeRatio₂ D) →
    ∀ (KP : GroupRetwisting.BaseP) (Q Q' : V4.Slot) (QO : Par → ∀ D : D7, Obj D → Prop),
      GroupRetwisting.BaseCond KP → GroupRetwisting.FirstG KP Q → GroupRetwisting.ExportF KP Q → GroupRetwisting.SecondG KP Q Q' →
      (EvP fun κ K => ∀ β : BPt K, β.Is Q' → QO κ β.D β.O) →
      RecExP (fun κ => DQ.withQD (fun D O => κ.Pos → QO κ D O)) :=
  fun hAll hU KP Q Q' QO hB hF hE hS hEv =>
    GlobalTheory.T.existsLayeredData_of_goodScaleContexts hAll Q' QO
      (GlobalTheory.T.layeredAutomorphicData_exists_of_twoPasses (GlobalTheory.Mem.VolMass.volumes_eq_masses_of_unfold hU) KP Q Q' hB hF hE hS)
      hEv
end GlobalTheory.Fc
