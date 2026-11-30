-- Prove2me | solution 1 for Formalism.MainNotions.N.combined_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:04.541761+00:00
-- url     : https://prove2.me/submissions/8eb488ce-8f33-4a87-86ed-743542441d66

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_70.hex_d6.Thm_Formalism_MainNotions_N_exponential_tail_fourth
import Theorems.hex_d1.hex_c7.Thm_Formalism_MainNotions_N_exponential_tail_third
import Theorems.hex_db.hex_85.Thm_Formalism_MainNotions_N_exponential_tail_second
import Theorems.hex_88.hex_fa.Thm_Formalism_MainNotions_N_exponential_tail_first
import Theorems.hex_02.hex_4e.Thm_Formalism_MainNotions_N_sizes_basic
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hs : SizesAt L) (c o : ℝ) (hc : 0 < c) (ho : |o| ≤ 1 / 16)
    (hx2 : 2 ≤ L.sc.x) :
    0 ≤ Formalism.MainNotions.ArithmeticCylinders.br2 D c o ∧ Formalism.MainNotions.ArithmeticCylinders.br2 D c o ≤
      128 * L.sc.x ^ 29 * Real.exp (-(4 * L.sc.x ^ L.sc.eps)) +
      4 * L.sc.x ^ 6 * Real.exp (-(1 * L.sc.x ^ (L.sc.ez / 5 - L.sc.ez / 100))) +
      2 * L.sc.x ^ 5 * Real.exp (-(Real.log (16 / 15) * L.sc.x ^ (1 : ℝ))) +
      1 * L.sc.x ^ 0 * Real.exp (-(c / 3 * L.sc.x ^ (1 : ℝ))) := by
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hx0 : 0 < L.sc.x := by linarith
  obtain ⟨hf_lo, hf_hi, hm_hi, hr_hi, hr2, hk1⟩ := sizes_basic L hs.1 hs.2.2.1 hx1
  have hQD : SizeQD L := hs.2.2.2.2.2.2.1
  have hG : SizeG L := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxf : L.sc.x ≤ (D.R.f : ℝ) := by nlinarith
  have t4 := exponential_tail_fourth L.sc.x c D.R.f D.R.r hx2 hc hf_lo hr_hi hr2
  have t3 := exponential_tail_third L.sc.x o D.R.r D.R.f hx0 ho hxf hr_hi
  have t2 := exponential_tail_second L.sc.x (L.sc.x ^ (L.sc.ez / 5 - L.sc.ez / 100)) D.R.f D.R.m D.host.q D.host.d hx0
    (Real.rpow_pos_of_pos hx0 _) (Nat.cast_nonneg _) hf_hi hm_hi hQD.2.1 hQD.2.2.2.1
  have t1 : ∀ i : Fin 2, _ := fun i => exponential_tail_first L.sc.x L.sc.eps D.R.f D.R.r D.R.k (D.host.g i) hx1
    L.sc.eps_pos L.sc.eps_lt (Nat.cast_nonneg _) hk1 hf_hi hr_hi (hG i i).1 (hG i i).2.2
  have hb0 : 0 ≤ 7 / 8 + o := by have := (abs_le.1 ho).1; linarith
  constructor
  · unfold Formalism.MainNotions.ArithmeticCylinders.br2
    have h1 : 0 ≤ ∑ i : Fin 2, (D.R.f : ℝ) * (D.R.r : ℝ) ^ 5 * Real.log (D.host.g i) *
        (D.host.g i : ℝ) ^ (-(1 / 2 : ℝ)) := by
      apply Finset.sum_nonneg
      intro i _
      have hlg0 : 0 ≤ Real.log (D.host.g i) := Real.log_natCast_nonneg _
      have hgp0 : 0 ≤ (D.host.g i : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    have h2 : 0 ≤ (D.R.f : ℝ) * D.R.m / ((min D.host.q D.host.d : ℕ) : ℝ) := by positivity
    have h3 : 0 ≤ (D.R.r : ℝ) * (7 / 8 + o) ^ D.R.f := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 _)
    have h4 := (Real.exp_pos (-(c * D.R.f / Real.log D.R.r))).le
    linarith
  · unfold Formalism.MainNotions.ArithmeticCylinders.br2
    rw [Fin.sum_univ_two]
    have a0 := t1 0
    have a1 := t1 1
    linarith
end Formalism.MainNotions.N
