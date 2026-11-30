-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.three_le_Tu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:09.320226+00:00
-- url     : https://prove2.me/submissions/0219e561-d39a-4faa-9118-25bdbd4019da

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (h : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word) : 3 ≤ Tu D u := by
  obtain ⟨hH, hD, _⟩ := h
  have hg1 : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 0 : ℝ) := hH.2.2.2.2.2.2.2.2.2.2.2.1
  have hg2 : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g 1 : ℝ) := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmod := (hD.2.2.2.2.2.2.2.2.1 u).2
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hb : (1 : ℝ) < large₂.sc.b := by
    unfold Scale.b Scale.L
    exact Real.one_lt_exp_iff.2 (Real.rpow_pos_of_pos (lt_trans one_pos large₂.sc.one_lt_alt) _)
  have hkb : (1 : ℝ) < ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    apply one_lt_pow₀ _ (by norm_num)
    nlinarith
  have h0 : 2 ≤ D.host.g 0 := by
    have : (1 : ℝ) < (D.host.g 0 : ℝ) := lt_of_lt_of_le hkb hg1
    exact_mod_cast this
  have h1 : 2 ≤ D.host.g 1 := by
    have : (1 : ℝ) < (D.host.g 1 : ℝ) := lt_of_lt_of_le hkb hg2
    exact_mod_cast this
  have hM : 16 ≤ (D.host.g 0 * D.host.g 1) ^ 2 := by
    have : 4 ≤ D.host.g 0 * D.host.g 1 := by nlinarith
    nlinarith
  have hp := (D.mem u).A.T_prime.two_le
  unfold Tu
  by_contra hlt
  have h2 : (D.mem u).A.T = 2 := by omega
  rw [h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega
end Formalism.MainNotions.BridgeLemma
