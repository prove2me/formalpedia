-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.perp_iff_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:02:02.1078+00:00
-- url     : https://prove2.me/submissions/4b775977-83c1-4a60-93a8-f84d380d169e

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_mem_orth_iff_td
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {y : (VS D).V} : y ∈ perpS (VS D) F0'.X ↔ y ∈ orth (VS D) (Xsp (lf D F0')) := by
  rw [Formalism.L2.SG.Pf.mem_orth_iff_td]; rfl
end Formalism.L2.SG.Pf.FibreCounting
