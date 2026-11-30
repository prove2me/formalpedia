-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_upper_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:43.652452+00:00
-- url     : https://prove2.me/submissions/bba82715-9bc7-4dde-94cc-3e07cad3cf11

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_27.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_upper_real_bound
import Theorems.hex_06.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_forty_epsilon_le_delta
import Theorems.hex_9e.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_be18
import Theorems.hex_57.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Laeps
import Theorems.hex_7b.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_twoP
import Theorems.hex_5e.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_Pcap
import Theorems.hex_17.hex_e4.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_de0
import Theorems.hex_1e.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps0
import Theorems.hex_00.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQeps
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (hdig : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b) (i : Fin (segS X.TT j))
    (hi : (X.seg C0 CE1 CE2 j).sigma ≤ (i : ℕ)) :
    (cap X.p (X.seg C0 CE1 CE2 j) b i : ℝ) +
        (X.seg C0 CE1 CE2 j).La * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) / ((X.m : ℝ) + 1) ≤
      (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * (1 - X.de C0 Cde / 4) := by
  have H := segHyp_of St j
  have hb := St.bpos
  obtain ⟨hP0, hpd0, hQj, hQ, hPQ⟩ := St.levels j i
  have hcb := coarse_bounds (X.bT (segPos X.TT j i)) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (b.rz i)
    (fun c => (hdig.1 i c).1) (hdig.2.1 i).1 (hdig.2.1 i).2
  have hcap := H.Pcap b i
  have hPe : (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i) =
      ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hPe] at hcap
  have hpd : (0 : ℝ) < (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).d i) := hpd0
  have hns : ¬ (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).d i) < ((X.seg C0 CE1 CE2 j).a : ℝ) / X.b' := fun hh =>
    absurd ((H.sig i).2 hh) (not_lt.2 hi)
  have hge := not_lt.1 hns
  have hab0 : 0 ≤ ((X.seg C0 CE1 CE2 j).a : ℝ) / X.b' := div_nonneg (Nat.cast_nonneg _) hb.le
  have hband := H.band _ (H.dodd i)
  have hde0 := H.de0
  have hgt : ((X.seg C0 CE1 CE2 j).a : ℝ) / X.b' * (1 + 2 * X.de C0 Cde) <
      (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).d i) := by
    by_contra hcon
    refine hband ⟨?_, not_lt.1 hcon⟩
    have : ((X.seg C0 CE1 CE2 j).a : ℝ) / X.b' * (1 - 2 * X.de C0 Cde) ≤ ((X.seg C0 CE1 CE2 j).a : ℝ) / X.b' * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hab0
    linarith
  have htb : ((X.seg C0 CE1 CE2 j).a : ℝ) / (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).d i) * (1 + 2 * X.de C0 Cde) < X.b' := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpd]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb] at hgt
    linarith
  have hbT : X.b' * (1 - _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) ≤ (X.bT (segPos X.TT j i) : ℝ) := (H.bT i).1
  have hkP : ((X.m : ℝ) + 1) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ eps X C0 * X.b' := by
    have h5 := St.kQeps le_rfl
    have : ((X.m : ℝ) + 1) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ X.k * X.Q :=
      mul_le_mul_of_nonneg_left (hPQ.trans hQ) (by positivity)
    linarith
  have hcap' := hcap.trans (add_le_add_right St.twoP _)
  exact upper_real_bound hb hP0 St.eps0 St.forty_epsilon_le_delta hde0 St.de6 htb hcap' hbT St.be18 hkP hcb.2 St.Laeps
end Formalism.MainNotions.ColumnSystems.Pf
