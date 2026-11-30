-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tf_ev_CL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:36:33.003652+00:00
-- url     : https://prove2.me/submissions/f63b5576-f90c-490e-a96a-285cf99963f2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_14.hex_84.Thm_Formalism_MainNotions_BridgeLemma_eps_lt
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_fa.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_ev_rpow
import Theorems.hex_41.hex_80.Thm_Formalism_MainNotions_BridgeLemma_m_ge
import Theorems.hex_38.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_lt_of
import Theorems.hex_b6.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_sc_L
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C : ℝ) : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
    C * (Fm.L x i).sc.L ≤ ((Fm.D x i).R.m : ℝ) - 1 := by
  have he := eps_pos Fm
  have hl := eps_lt Fm
  obtain ⟨a, ha1, ha⟩ := ev_rpow (show (0 : ℝ) < 1 / 4 - eps by linarith) (|C| + 1)
  refine ⟨a, fun x hx hx1 i => ?_⟩
  have h1 : 1 < x := one_lt_of Fm hx1
  have h0 : 0 < x := by linarith
  rw [sc_L Fm hx1]
  have hm := m_ge Fm hx1 i
  have hL : 1 ≤ x ^ eps := Real.one_le_rpow h1.le he.le
  have hs : x ^ ((1 : ℝ) / 4) = x ^ eps * x ^ ((1 : ℝ) / 4 - eps) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have h2 := ha x hx
  have h3 : C ≤ |C| := le_abs_self C
  have h4 : x ^ eps * (|C| + 1) ≤ x ^ ((1 : ℝ) / 4) := by rw [hs]; gcongr
  nlinarith [abs_nonneg C]
end Formalism.MainNotions.BridgeLemma
