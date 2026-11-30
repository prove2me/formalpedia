-- Prove2me | solution 1 for Formalism.MainNotions.J.supBound_of_size_packet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:37.826438+00:00
-- url     : https://prove2.me/submissions/47723776-6991-4111-a5e2-186bfa6e96da

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_a8.hex_86.Thm_Formalism_MainNotions_J_scale_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
private theorem meanE_le_lemma (D : D7) (g : (D.what₂.LL →+* ℂ) → ℝ) (c : ℝ) (h : ∀ s, g s ≤ c) :
    DV.meanE D g ≤ c := by
  have hcard : (Finset.univ : Finset (D.what₂.LL →+* ℂ)).card = Module.finrank ℚ D.what₂.LL := by
    rw [Finset.card_univ]
    convert NumberField.Embeddings.card D.what₂.LL ℂ
  have hpos : (0 : ℝ) < (Module.finrank ℚ D.what₂.LL : ℝ) := by
    exact_mod_cast Module.finrank_pos
  unfold DV.meanE
  rw [div_le_iff₀ hpos]
  calc ∑ σ, g σ ≤ ∑ _σ : D.what₂.LL →+* ℂ, c := Finset.sum_le_sum (fun σ _ => h σ)
    _ = (Module.finrank ℚ D.what₂.LL : ℝ) * c := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = c * (Module.finrank ℚ D.what₂.LL : ℝ) := mul_comm _ _
end Formalism.MainNotions.J
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cs : ℝ)
    (h : flipTwoThree.ThetaSupremumBound D) (hT : SupTie D X Lc) (hS : SupSize D large₂ Cs) (hv : 0 ≤ D.host.v) (hCs : 0 ≤ Cs) :
    placeRankTwoOne.ThetaSupBound D large₂ X Lc Cs := by
  intro u i L L' hi
  obtain ⟨T, Th, hTh, heq⟩ := hT u i L L' hi
  rw [heq]
  have hL : 0 < large₂.sc.L := (scale_pos large₂.sc).2.1
  have hS' := hS i hi
  have hNle : ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) ≤ (D.R.f : ℝ) * placeRankTwoOne.NN D ^ 2 := by
    have h1 : D.R.N i ≤ D.R.N D.R.m := by
      unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have h2 : D.R.N (i + 1) ≤ D.R.N D.R.m := by
      unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    have h3 : D.R.f * D.R.N i * D.R.N (i + 1) ≤ D.R.f * D.R.N D.R.m ^ 2 := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    rw [show placeRankTwoOne.NN D = (D.R.N D.R.m : ℝ) from rfl]
    exact_mod_cast h3
  have hBs : ∀ s, Real.log (⨆ z, flipTwoThree.dens D i s (Th s) z) ≤
      ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * (Cs * large₂.sc.L) := by
    intro s
    have hy0 : (0 : ℝ) ≤ 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hv
    have hy : (0 : ℝ) < 2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v := by linarith
    have hb : ∀ z, flipTwoThree.dens D i s (Th s) z ≤ (4 : ℝ) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
        (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) := by
      intro z
      have := h i s (T s) (Th s) (hTh s).1 z
      rwa [(hTh s).2, mul_one] at this
    have h0 : ∀ z, 0 ≤ flipTwoThree.dens D i s (Th s) z := fun z => by unfold flipTwoThree.dens; positivity
    have hlogB : Real.log ((4 : ℝ) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
        (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ^ (D.R.f * D.R.N i * D.R.N (i + 1))) ≤
        ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * (Cs * large₂.sc.L) := by
      rw [Real.log_mul (pow_pos (by norm_num) _).ne' (pow_pos hy _).ne', Real.log_pow, Real.log_pow, ← mul_add]
      exact mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg _)
    have hsup := ciSup_le hb
    have hsup0 : 0 ≤ ⨆ z, flipTwoThree.dens D i s (Th s) z := Real.iSup_nonneg h0
    rcases hsup0.eq_or_lt with h00 | hpos
    · rw [← h00, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCs hL.le)
    · exact (Real.log_le_log hpos hsup).trans hlogB
  refine (meanE_le_lemma D _ _ hBs).trans ?_
  have := mul_le_mul_of_nonneg_right hNle (mul_nonneg hCs hL.le)
  linarith
end Formalism.MainNotions.J
