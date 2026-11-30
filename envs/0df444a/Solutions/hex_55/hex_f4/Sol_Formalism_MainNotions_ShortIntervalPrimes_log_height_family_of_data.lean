-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.log_height_family_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:58:02.348261+00:00
-- url     : https://prove2.me/submissions/c2689b7f-7ff4-4803-813b-60e33510fe6f

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_df.Thm_Formalism_MainNotions_ShortIntervalPrimes_crystalline_lift_of_theorem_c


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
namespace _root_.Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) (h : StandardLattice.PartFiveFamilyBounds Fm)
    (hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ), StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w)
    (hm : ∀ K : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, K ≤ ((Fm.D x i).R.m : ℝ)) :
    ShortIntervalPrimes.proportionalityInputFamily Fm := by
  obtain ⟨C, xa, ha⟩ := h C0
  obtain ⟨xb, hb⟩ := hB
  obtain ⟨xc, hc⟩ := hm |C|
  refine ⟨max (max xa xb) (max xc (Fm.x1 + 1)), ?_, ?_⟩
  · have h1 := Fm.one_lt_family_threshold
    have h2 : Fm.x1 + 1 ≤ max (max xa xb) (max xc (Fm.x1 + 1)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  intro x hx i
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨Δ, w, hdb⟩ := hb x hxb hx1 i
  have hmm := hc x hxc hx1 i
  have hL : (1 : ℝ) ≤ (Fm.L x i).sc.L :=
    Real.one_le_rpow (le_of_lt (Fm.L x i).sc.one_lt_alt) (le_of_lt (Fm.L x i).sc.eps_pos)
  have hC : C * ((Fm.L x i).sc.L + 1) ≤ 31 / 2 * ((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L := by
    have h1 := mul_nonneg (sub_nonneg.2 (le_abs_self C)) (by linarith : (0 : ℝ) ≤ (Fm.L x i).sc.L + 1)
    have h2 := mul_nonneg (abs_nonneg C) (by linarith : (0 : ℝ) ≤ (Fm.L x i).sc.L - 1)
    have h3 := mul_nonneg (abs_nonneg C) (by linarith : (0 : ℝ) ≤ (Fm.L x i).sc.L)
    have h4 := mul_nonneg (sub_nonneg.2 hmm) (by linarith : (0 : ℝ) ≤ (Fm.L x i).sc.L)
    nlinarith [h1, h2, h3, h4]
  have key := ShortIntervalPrimes.crystalline_lift_of_theorem_c (Fm.D x i) (Fm.L x i).sc C0 C (ha x hxa hx1 i).1 Δ w hdb
    (Fm.ex x hx1 i).duStar_def (Fm.ex x hx1 i).Dstar_def hC
  rw [Fm.L_x x i hx1, Fm.L_eps x i] at key
  exact key
end _root_.Formalism.MainNotions.ShortIntervalPrimes
end Formalism.MainNotions.GlobalTheoryTheory
