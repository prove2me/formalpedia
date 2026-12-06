-- Prove2me | solution 2 for Formalism.L2.SG.Pf.AllRowsClosed.isAdmIdem_cyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:50.578408+00:00
-- url     : https://prove2.me/submissions/421860a8-a864-48e0-94d0-80152a09f4ae

import Mathlib
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_60.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFwdPf
import Definitions.hex_7d.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsClosed
import Theorems.hex_54.hex_b2.Thm_Formalism_L2_SG_Pf_AllRowsClosed_etUnip_holds
import Theorems.hex_7d.hex_53.Thm_Formalism_L2_SG_Pf_AllRowsClosed_etAlg_holds
import Theorems.hex_6e.hex_df.Thm_Formalism_L2_SG_AllRowsOf_isAdmIdem_eT_cyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsClosed
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsClosed
theorem _root_.solution (k : Fin 2) (S : Set (Tup D k)) :
    X.B.I.IsAdmIdem X.B.μf X.B.g (D.host.g (1 - k)) (eT X (cyl D k S)) := isAdmIdem_eT_cyl (X := X) k S (etAlg_holds X (cyl D k S)) (etUnip_holds X k S)
end Formalism.L2.SG.Pf.AllRowsClosed
