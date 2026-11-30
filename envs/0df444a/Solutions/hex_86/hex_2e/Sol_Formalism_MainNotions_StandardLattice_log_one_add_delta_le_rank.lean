-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.log_one_add_delta_le_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:01.818382+00:00
-- url     : https://prove2.me/submissions/12d8e1d4-bbfc-4f29-96b6-62e136388822

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : DataB D sc C0 Δ w)
    (ρ : D.what₂.Tau) : Real.log (1 + Δ) ≤ D.R.k := by
  obtain ⟨-, -, -, h4, -, -, h7, -, -, -, -, -, h13, h14, h15, -⟩ := hB
  have hk := D.R.k_ge
  have hm := D.R.two_le_m
  have hx := sc.one_lt_alt
  have hL : 0 < sc.L := by unfold Scale.L; exact Real.rpow_pos_of_pos (by linarith) _
  have chain : ∀ j, j < D.R.m → bN D ρ 0 ≤ bN D ρ j := by
    intro j
    induction j with
    | zero => intro _; exact le_refl _
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := (h13 ρ j (by omega)).2.1
      have := h14 ρ j hj
      linarith
  have hb : bN D ρ 0 ≤ 2 * sc.b := by
    have := chain (D.R.m - 1) (by omega)
    have := (h13 ρ (D.R.m - 1) (by omega)).2.1
    have := (h15 ρ).2
    linarith
  have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk
  have hbpos : 0 < sc.b := Real.exp_pos _
  have h1 : (D.R.k : ℝ) * (4 * Δ) ≤ 2 * sc.b := by
    refine le_trans (h15 ρ).1 (le_trans ?_ hb)
    have hb0 : 0 ≤ bN D ρ 0 := by
      by_contra hn
      have : bN D ρ 0 / sc.x < 0 := div_neg_of_neg_of_pos (not_le.1 hn) (by linarith)
      have h2 := (h15 ρ).1
      have : 0 ≤ (D.R.k : ℝ) * (4 * Δ) := by positivity
      linarith
    exact div_le_self hb0 hx.le
  have h2 : Δ ≤ sc.b := by nlinarith
  have hb1 : 1 ≤ sc.b := Real.one_le_exp hL.le
  have h3 : Real.log (1 + Δ) ≤ Real.log (2 * sc.b) := Real.log_le_log (by linarith) (by linarith)
  have h5 : Real.log (2 * sc.b) = Real.log 2 + sc.L := by
    rw [Real.log_mul (by norm_num) hbpos.ne']; unfold Scale.b; rw [Real.log_exp]
  have h6 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hmR : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hm
  have hm2 : (4 : ℝ) ≤ (D.R.m : ℝ) ^ 2 := by nlinarith
  have h8 : 4 * sc.L ≤ (D.R.m : ℝ) ^ 2 * sc.L := mul_le_mul_of_nonneg_right hm2 hL.le
  linarith
end Formalism.MainNotions.StandardLattice
