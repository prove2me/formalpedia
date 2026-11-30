-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.lead_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:13:58.633279+00:00
-- url     : https://prove2.me/submissions/88640735-d7cb-4363-aff6-4ccbbacfdf87

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_15.hex_5a.Thm_P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
import Theorems.hex_a2.hex_3b.Thm_GlobalTheory_LoopC_GramSize_frameExp_le
import Theorems.hex_7b.hex_0b.Thm_GlobalTheory_LoopC_GramSize_one_le_locSize
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution (D : D7) (b C : ℝ) (hb : 1 ≤ b) (hC : 0 ≤ C) (hrd : D.host.rdE ≤ b) (Z : GramM D)
    (τ : D.what₂.Tau) (l : ℕ) (hl : l ≤ D.R.rS + 1) :
    ‖embS D τ (leadMinorE Z l)‖ ≤ b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D b C Z τ := by
  obtain ⟨-, -, -, hm, hrd1, -, -, -, -, -⟩ := GlobalTheory.real_places_facts D
  have hb0 : 0 < b := by linarith
  have hloc := one_le_locSize D b C Z τ
  have hB1 : 1 ≤ b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) :=
    Real.one_le_rpow hb (mul_nonneg (by linarith) (sq_nonneg _))
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · have h1 : leadMinorE Z 0 = 1 := by
      unfold leadMinorE
      rw [dif_pos (Nat.zero_le _)]
      exact Matrix.det_isEmpty
    rw [h1, map_one, norm_one]
    nlinarith
  · have hmem : l ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.mpr ⟨hl0, hl⟩
    have hP0 : 0 < b ^ (C * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos hb0 _
    have hfac : max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) ≤ locSize D b C Z τ := by
      unfold locSize
      rw [← Finset.mul_prod_erase _ _ hmem]
      have hrest : 1 ≤ ∏ x ∈ (Finset.Icc 1 (D.R.rS + 1)).erase l,
          max 1 (absDl D Z x τ / b ^ (C * (D.R.m : ℝ) ^ 2)) :=
        GlobalTheory.LoopC.GramSize.one_le_prod'' _ _ (fun _ _ => le_max_left _ _)
      have hm1 := le_max_left 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2))
      nlinarith
    have hA : absDl D Z l τ ≤ b ^ (C * (D.R.m : ℝ) ^ 2) * locSize D b C Z τ := by
      have h1 := (div_le_iff₀ hP0).mp (le_max_right 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)))
      nlinarith
    have hx : ‖embS D τ (leadMinorE Z l)‖ =
        absDl D Z l τ * D.host.rdE ^ (2 * (frameExp D.R.rS l : ℝ)) := by
      unfold absDl absReal
      rw [mul_assoc, ← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero, mul_one]
    have hs : D.host.rdE ^ (2 * (frameExp D.R.rS l : ℝ)) ≤ b ^ ((D.R.m : ℝ) ^ 2) := by
      calc D.host.rdE ^ (2 * (frameExp D.R.rS l : ℝ)) ≤ b ^ (2 * (frameExp D.R.rS l : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hrd (by positivity)
        _ ≤ b ^ ((D.R.m : ℝ) ^ 2) := by
            apply Real.rpow_le_rpow_of_exponent_le hb
            have hfe := frameExp_le D.R.rS l hl
            rw [hm]
            exact_mod_cast hfe
    rw [hx]
    calc absDl D Z l τ * D.host.rdE ^ (2 * (frameExp D.R.rS l : ℝ))
        ≤ (b ^ (C * (D.R.m : ℝ) ^ 2) * locSize D b C Z τ) * b ^ ((D.R.m : ℝ) ^ 2) :=
          mul_le_mul hA hs (Real.rpow_nonneg (by linarith) _) (mul_nonneg hP0.le (by linarith))
      _ = b ^ ((C + 1) * (D.R.m : ℝ) ^ 2) * locSize D b C Z τ := by
          rw [add_mul, one_mul, Real.rpow_add hb0]
          ring
end GlobalTheory.LoopC.GramSize
