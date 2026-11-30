-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.tuGe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:46.020137+00:00
-- url     : https://prove2.me/submissions/c8b711ea-0d4f-436c-91b4-f41a89b5edbf

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3a.hex_12.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_logXu
import Theorems.hex_bd.hex_c4.Thm_Formalism_MainNotions_GlobalTheoryTheory_lowB_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (L : SizeData₂ D) (C0 C Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ)
    (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (hB : StandardLattice.DataB D L.sc C0 Δ w)
    (hDu : StandardLattice.FactDuStar D) (hDs : StandardLattice.FactDstar D)
    (hΓ : ∀ u, Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 1)
    (hm : max C 0 * (L.sc.L + 1) + 2 ≤ 31 / 2 * D.R.m * L.sc.L) : L.TuGe := by
  intro u
  have hXpos : 0 < (D.mem u).A.Xu :=
    Real.rpow_pos_of_pos (div_pos (D.mem u).A.Dstar_pos (by exact_mod_cast (D.mem u).A.duStar_pos)) _
  have hexp : Real.exp (StandardLattice.logXuD D u) = (D.mem u).A.Xu := by
    rw [← jnt_logXu D hDu hDs u, Real.exp_log hXpos]
  have hTs : (D.mem u).A.Tstar =
      (D.mem u).A.Xu * (D.mem u).A.GamP ^ (-(2 : ℝ) / ((D.R.f : ℝ) * D.R.k)) := rfl
  obtain ⟨hw1, hw2⟩ := D.T_win u
  obtain ⟨-, -, hlow⟩ := h5c Δ w hB (D.mem u).A.GamP (D.mem u).A.one_lt_gammaP.le u
    (by rw [hexp]; exact hw1)
    (by rw [hexp]; calc _ ≤ _ := hw2
          _ = _ := by rw [hTs]; ring)
  have h1 := lowB_ge D L.sc C0 C Δ w hB
  have h2 : 2 * Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 2 := by
    have := hΓ u
    rw [mul_div_assoc]
    linarith
  have hT : 0 < ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.pos
  have h3 : L.sc.L * ((D.R.m : ℝ) / 2) ≤ Real.log ((D.mem u).A.T : ℝ) := by linarith
  rw [show L.sc.b = Real.exp L.sc.L from rfl, ← Real.exp_mul]
  exact (Real.le_log_iff_exp_le hT).mp h3
end Formalism.MainNotions.GlobalTheoryTheory
