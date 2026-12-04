-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.frFac_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:42:42.255289+00:00
-- url     : https://prove2.me/submissions/391f4a36-0c3b-4f30-bbfd-a311aa191f2d

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Theorems.hex_25.hex_27.Thm_Formalism_L2_SG_Pf_StabShape_unitAt_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
namespace Formalism.L2.SG.Pf.StabShape
theorem _root_.solution {p : PlF D} (hA : Agree δ M p) (i : Fin (D.R.rS + 1)) : IsUnit (frFac δ p i) := by
  unfold frFac
  rw [isUnit_ringInverse]
  refine IsUnit.pow _ (IsUnit.mul ?_ ?_)
  · exact (isUnit_iff_ne_zero.2 hA.2.1).map _
  · exact (isUnit_iff_ne_zero.2 (unitAt_ne p)).map _
end Formalism.L2.SG.Pf.StabShape
