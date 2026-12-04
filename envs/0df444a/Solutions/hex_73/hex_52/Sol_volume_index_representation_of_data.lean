-- Prove2me | solution 1 for volume_index_representation_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:43.450436+00:00
-- url     : https://prove2.me/submissions/69edebbb-92eb-4b04-a049-4cc3176daf4c

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_60.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_VolumeIndexRepresentationNonzero
import Definitions.hex_9f.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_StabAutConjHolds
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_8b.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_UnipotentConjIndexHolds
import Definitions.hex_89.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_VolumeIndexRepresentationOfData
import Theorems.hex_bc.hex_2d.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_stabAutConj_holds
import Theorems.hex_99.hex_63.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_unipotent_conj_index_holds
import Theorems.hex_a0.hex_8e.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_volume_index_representation_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.Pf.RelativeIndexFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) (F0 : Formalism.MainNotions.S.FlagG (Formalism.MainNotions.S.VS D) D.R.rS ((Formalism.MainNotions.S.Lat.Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (Formalism.MainNotions.S.VS D).V)) (hS : Formalism.L2.SG.TermDef.TermStable D u u') (hE : Formalism.L2.SG.TermDef.TermEqIff D u u') (hF : Formalism.L2.SG.TermDef.TermFun D u u') (hP : Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u')) (hsig : (Formalism.MainNotions.S.VS D).SigOK) (hrows : Formalism.MainNotions.S.IsRowReps D F0 what₂)
    (hFin : VolIdxFinP D u u' F0 what₂) :
    Formalism.L2.SG.Pf.RelativeIndexFlags.VolumeIndexRepresentationNonzero D u u' F0 what₂ :=
  volume_index_representation_of_finite D u u' F0 what₂ (stabAutConj_holds D u u' F0 what₂ hE hrows) hFin
    (unipotent_conj_index_holds (D.R.rS + 1) D.host.E)
