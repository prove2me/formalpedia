-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.split_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:15.127412+00:00
-- url     : https://prove2.me/submissions/3bf25dad-13b3-4a73-ba7c-5c1380412f92

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Theorems.hex_49.hex_53.Thm_Formalism_L2_SG_Pf_StabShape_frFac_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
variable (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.StabShape
theorem _root_.solution {p : PlF D} (hA : Agree δ M p) (g : Loc.SplitG (M p).L) (i : Fin (D.R.rS + 1)) :
    (g.e (frFac δ p i)).1 ≠ 0 ∧ (g.e (frFac δ p i)).2 ≠ 0 := by
  have hu := (frFac_unit δ M hA i).map g.e
  rw [Prod.isUnit_iff] at hu
  exact ⟨hu.1.ne_zero, hu.2.ne_zero⟩
end Formalism.L2.SG.Pf.StabShape
