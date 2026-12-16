-- Prove2me | solution 1 for GlobalTheory.LastSeeSawDatum.vac_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:02.508481+00:00
-- url     : https://prove2.me/submissions/a3c9c5af-5e01-4d22-8010-85f47a8f23c1

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_d2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuumStatement
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceAlongLineDatumOverVacuumSplitPlaceStatement
import Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumExistsAtLevelPrimePlace
import Theorems.hex_fd.hex_37.Thm_P2M_GlobalTheory_LastSeeSawDatum_heisO_zero__491bb02cdccb
import Theorems.hex_44.hex_d1.Thm_P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_zero__f446f064859a
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_97.hex_12.Thm_P2M_GlobalTheory_BoxSlice_heisO_zero__c7fd117db7b0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory GlobalTheory.LastSeeSawDatum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S T : HSp D} {LS : Lat S} {LT : Lat T} {P : Pl D → Prop}
namespace GlobalTheory.LastSeeSawDatum
theorem _root_.solution : Vac ψ S T LS LT P 0 :=
  ⟨isThetaFunO_zero' S T, fun u _ => heisO_zero' _, fun e _ u _ _ => heisO_zero' _⟩
end GlobalTheory.LastSeeSawDatum
