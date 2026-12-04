-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:11:41.531902+00:00
-- url     : https://prove2.me/submissions/3d1d455e-ce91-48bd-a7d4-e3aa3a736eba

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c1.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_norm_eq_re
import Theorems.hex_41.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_span_trR_short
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
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (q : ℕ) (hq : q ≠ 0) :
    ShortSpan S q (18 * (S.rank : ℝ) ^ 2 *
      ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (1 / (finrank ℚ E : ℝ)) + 18) := by
  intro L hL hLT
  obtain ⟨r, hr, hspan⟩ := LT.span_trR_short S hσ hsig hpos q hq L hL hLT
  rw [eq_top_iff, ← hspan]
  refine Submodule.span_mono fun x hx ↦ ⟨hx.1, ?_⟩
  set d : ℝ := (finrank ℚ E : ℝ) with hd
  set X : ℝ := (q : ℝ) * ((discr E).natAbs : ℝ) ^ 2 with hXdef
  have hX : 0 < X := by
    have : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
    positivity
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos
  set Y : ℝ := X ^ (1 / d) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hneg : X ^ (-(1 / d)) = Y⁻¹ := Real.rpow_neg hX.le _
  set lam := Real.sqrt (d * X ^ (-(1 / d))) with hlam
  have hlam2 : lam ^ 2 = d / Y := by
    rw [hlam, Real.sq_sqrt (by positivity), hneg, div_eq_mul_inv]
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hmean : meanAbs (S.hT x x) = LT.trR (S.hT x x) / d := by
    unfold meanAbs LT.trR
    rw [Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ LT.norm_eq_re S hσ hsig hpos σ x
  rw [hmean, div_le_iff₀ (by linarith)]
  refine hx.2.trans ?_
  set t : ℝ := (r : ℝ) / 2 / lam with ht
  have ht0 : 0 ≤ t := by positivity
  have htl : t * lam = (r : ℝ) / 2 := by rw [ht]; field_simp
  have ht2 : t ^ 2 * (d / Y) = (r : ℝ) ^ 2 / 4 := by
    rw [← hlam2, ← mul_pow, htl]; ring
  have hr' : (r : ℝ) ≤ 2 * d * S.rank := by
    have := (Nat.cast_le (α := ℝ)).2 hr
    push_cast at this
    linarith
  have hr2 : (r : ℝ) ^ 2 ≤ 4 * d ^ 2 * (S.rank : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have ht2' : t ^ 2 ≤ d * (S.rank : ℝ) ^ 2 * Y := by
    have e1 : t ^ 2 = (r : ℝ) ^ 2 * Y / (4 * d) := by
      field_simp at ht2 ⊢
      linarith
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : (3 * (t + 1)) ^ 2 ≤ 18 * t ^ 2 + 18 := by nlinarith [sq_nonneg (t - 1)]
  have hn : (0 : ℝ) ≤ (S.rank : ℝ) ^ 2 * Y := by positivity
  calc (3 * ((r : ℝ) / 2 / lam + 1)) ^ 2 = (3 * (t + 1)) ^ 2 := rfl
    _ ≤ 18 * t ^ 2 + 18 := hsq
    _ ≤ 18 * (d * (S.rank : ℝ) ^ 2 * Y) + 18 := by linarith
    _ ≤ (18 * (S.rank : ℝ) ^ 2 * Y + 18) * d := by nlinarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
