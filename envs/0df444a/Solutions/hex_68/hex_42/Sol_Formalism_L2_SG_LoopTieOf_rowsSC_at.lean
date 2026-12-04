-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.rowsSC_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:58.238325+00:00
-- url     : https://prove2.me/submissions/b2b9262f-e7b3-415e-906c-d0b3210dc3c4

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_ff.hex_85.Thm_Formalism_L2_SG_LoopTieOf_classS_le
import Theorems.hex_b9.hex_88.Thm_Formalism_L2_SG_LoopTieOf_gam_mul_le
import Theorems.hex_6d.hex_83.Thm_Formalism_L2_SG_LoopTieOf_ddC_eq
import Theorems.hex_d2.hex_c9.Thm_Formalism_L2_SG_LoopTieOf_window
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow
import Theorems.hex_6a.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_Dstar_pos
import Theorems.hex_c3.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_d_GamP_eq
import Theorems.hex_0c.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_d_m_eq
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
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y) (hG : GamPin Y)
    {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1) (hFo : UnitaryVolumeMass.FormAt D u)
    (hCT : Formalism.L2.SG.RowsConc.ConcTie X Y) {C' Cl Cg cb Cw cT CT C0 A : ℝ}
    (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cw cT CT C0 A) (C : ℝ)
    (hn : Formalism.MainNotions.BridgeLemma.RowsND T L C) (hd : Formalism.MainNotions.BridgeLemma.RowsDeg T L C) (s : ℕ) (h2 : 2 ≤ s) (hk : s ≤ D.R.k)
    (hnd0 : 0 ≤ LatticeSumBounds.ndRow C D.R.k (2 * D.R.rS + 2) D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
      (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C))
    (hdg0 : 0 ≤ LatticeSumBounds.degRow C D.R.k (2 * D.R.rS + 2) D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
      (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C)) :
    LoopsCut.ClassLe (Y.tO u u') (LoopsCut.bigS (Y.tO u u') s)
      (max 1 C0 * LoopsCut.rowS C D.R.k D.R.rS D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
        (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C) * Formalism.L2.SG.RowsConc.ddC X Y u u') := by
  have hwin := window hH
  have hw := hwin.2
  have hH' := hH
  unfold Cnt.Hyp Cnt.Hyp0 at hH'
  obtain ⟨⟨-, hD, -⟩, -⟩ := hH'
  unfold StandingNumericalData at hD
  have hwu := (hD.2.2.2.2.2.2.2.2.2.1 u).1
  rw [Formalism.MainNotions.BridgeLemma.d_GamP_eq (D := D) (large₂ := large₂) u] at hwu
  have hDs : 0 < D.what₂.Dstar := Formalism.MainNotions.BridgeLemma.Dstar_pos D
  have hGs : 0 < GamS D large₂ := Real.exp_pos _
  have hC0p : 0 < C0 := by linarith [hwin.1]
  have hdu0 : 0 ≤ (D.duS u : ℝ) := le_trans (div_pos (mul_pos (zpow_pos hGs _) hDs) hC0p).le hwu
  have hR : 0 ≤ Formalism.MainNotions.BridgeLemma.rDD D u' := by
    by_contra hneg
    push_neg at hneg
    have : C0 * Formalism.MainNotions.BridgeLemma.rDD D u' * GamS D large₂ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC0p hneg) (pow_pos hGs 2)
    linarith
  have hgg : gg D = (X.B.g : ℝ) := by
    rw [X.g_eq]
    push_cast
    rfl
  have hcl := gam_mul_le hG L hFo (classS_le T hJ hW hC L C hn hd s h2 hk)
  rw [Formalism.MainNotions.BridgeLemma.d_m_eq (D := D), hgg] at hcl
  unfold LoopsCut.ClassLe
  rw [ddC_eq hCT]
  unfold LoopsCut.rowS
  set N := LatticeSumBounds.ndRow C D.R.k (2 * D.R.rS + 2) D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
    (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C) with hN
  set E := LatticeSumBounds.degRow C D.R.k (2 * D.R.rS + 2) D.R.f s large₂.sc.b (X.B.g : ℝ) D.host.v (GamS D large₂)
    (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C) with hE
  have hM1 : 1 ≤ max 1 C0 := le_max_left _ _
  have hMC : C0 ≤ max 1 C0 := le_max_right _ _
  have e1 : (D.duS u : ℝ) * N * Formalism.MainNotions.BridgeLemma.rDD D u' ≤
      max 1 C0 * ((D.duS u : ℝ) * N * Formalism.MainNotions.BridgeLemma.rDD D u') :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg hdu0 hnd0) hR) hM1
  have e2 : (D.duS u : ℝ) * E ≤ (max 1 C0 * Formalism.MainNotions.BridgeLemma.rDD D u' * GamS D large₂ ^ 2) * ((D.duS u : ℝ) * E) :=
    le_mul_of_one_le_left (mul_nonneg hdu0 hdg0)
      (le_trans hw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hR) (sq_nonneg _)))
  have e3 : max 1 C0 * (N + GamS D large₂ ^ 2 * E) * ((D.duS u : ℝ) * Formalism.MainNotions.BridgeLemma.rDD D u') =
      max 1 C0 * ((D.duS u : ℝ) * N * Formalism.MainNotions.BridgeLemma.rDD D u') +
        (max 1 C0 * Formalism.MainNotions.BridgeLemma.rDD D u' * GamS D large₂ ^ 2) * ((D.duS u : ℝ) * E) := by ring
  have e4 : (D.duS u : ℝ) * (N * Formalism.MainNotions.BridgeLemma.rDD D u' + E) =
      (D.duS u : ℝ) * N * Formalism.MainNotions.BridgeLemma.rDD D u' + (D.duS u : ℝ) * E := by ring
  rw [e3]
  linarith
end Formalism.L2.SG.LoopTieOf
