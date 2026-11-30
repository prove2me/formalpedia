-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.v_aD_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:48:06.18331+00:00
-- url     : https://prove2.me/submissions/e00e13b9-b68f-47ba-85bb-d9da4bba6282

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_Doubling_leviMat_map
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.val_aOf



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
open MeasureTheory Formalism.UG GlobalTheory.Doubling GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
theorem _root_.solution {σ : L →+* L} {n : ℕ} (p : PD σ n) (hp : (p : GD σ n) ∈ KD σ n) : Valued.v (aD σ n p : L) ≤ 1 := by
  obtain ⟨-, x, hx⟩ := hp
  have e : ((GD σ n).subtype p).1 = x.1.map (intL L).subtype := by
    rw [show (GD σ n).subtype p = _ from hx.symm]; rfl
  rw [val_aOf, e, leviMat_map]
  exact (congrArg Valued.v ((intL L).subtype.map_det _).symm).le.trans (leviMat finSumFinEquiv x.1).det.2
end GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
