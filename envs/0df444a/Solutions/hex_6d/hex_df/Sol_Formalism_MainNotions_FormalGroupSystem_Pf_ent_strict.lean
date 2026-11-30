-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ent_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:53:29.071143+00:00
-- url     : https://prove2.me/submissions/1e7688ab-1e6d-4724-becb-3a2e0e3c9f9c

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Theorems.hex_a3.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PlaceB_mono
import Theorems.hex_d8.hex_a0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_EntB_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hE : EntCondition X Y) (j : ℕ) (hj : j < X.mm) (i0 : X.Pl → ℕ) (gP : X.Pl → ℝ)
    (hP : ∀ v, PlaceB X Y j v (i0 v) (gP v)) (g' : ℝ) (hg : g' < ∑ v, gP v) : EntB X Y j i0 g' := by
  classical
  have hD : 0 < ∑ v, gP v - g' := sub_pos.mpr hg
  have hc : (0 : ℝ) < Fintype.card X.Pl + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (∑ v, gP v - g') / (Fintype.card X.Pl + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hD hc
  have hεc : (Fintype.card X.Pl : ℝ) * ε < ∑ v, gP v - g' := by
    have h1 : ε * (Fintype.card X.Pl + 1) = ∑ v, gP v - g' := by
      rw [hε]; exact div_mul_cancel₀ _ hc.ne'
    nlinarith
  have hq : ∀ v, ∃ q : ℚ, gP v - ε < q ∧ (q : ℝ) < gP v := fun v => exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  have hsum : g' ≤ ∑ v, (q v : ℝ) := by
    have h1 : ∑ v, (gP v - ε) ≤ ∑ v, (q v : ℝ) := Finset.sum_le_sum fun v _ => (hq1 v).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linarith
  exact EntB.mono hsum (hE j hj i0 q fun v => PlaceB.mono (hq2 v).le (hP v))
end Formalism.MainNotions.FormalGroupSystem.Pf
