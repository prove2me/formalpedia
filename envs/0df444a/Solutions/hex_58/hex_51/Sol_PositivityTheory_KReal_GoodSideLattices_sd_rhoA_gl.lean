-- Prove2me | solution 1 for PositivityTheory.KReal.GoodSideLattices.sd_rhoA_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:29.209996+00:00
-- url     : https://prove2.me/submissions/54fc9c90-010b-46dc-80b3-e750d41225f2

import Definitions.hex_66.hex_c8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreStar
import Definitions.hex_7d.hex_a1.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGen
import Definitions.hex_6f.hex_d2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSide
import Theorems.hex_57.hex_81.Thm_PositivityTheory_KReal_GoodSideLattices_sd_sb_trans
import Theorems.hex_06.hex_f7.Thm_PositivityTheory_KReal_GoodSideLattices_sd_rhoA_coe
import Theorems.hex_a1.hex_c4.Thm_PositivityTheory_KReal_lie_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
namespace GoodSideLattices
variable {p q r s : ℕ}
private theorem Eab_mul_Eab (a b c e : Ix r s) :
    Eab a b * Eab c e = if b = c then Eab a e else 0 := by
  unfold Eab
  split_ifs with h
  · subst h
    simp
  · simp [h]
end GoodSideLattices
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.GoodSideLattices
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.GoodSideLattices
theorem _root_.solution (τ : ℂ) (d : ℕ) : GlK (sd_rhoA p q r s τ d) := by
  intro a b c e hab hce
  have hM : Eab a b * Eab c e - Eab c e * Eab a b =
      (if b = c then Eab a e else 0) - (if e = a then Eab c b else 0) := by
    rw [Eab_mul_Eab, Eab_mul_Eab]
  have hL : IsLie (sd_fvTw p q r s τ) := lie_tw p q r s τ
  have hu : ∀ u : FV p q r s,
      sd_fvTw p q r s τ (Eab a b) (sd_fvTw p q r s τ (Eab c e) u) -
        sd_fvTw p q r s τ (Eab c e) (sd_fvTw p q r s τ (Eab a b) u) =
      sd_fvTw p q r s τ ((if b = c then Eab a e else 0) - (if e = a then Eab c b else 0)) u := by
    intro u
    rw [← hM, ← hL]
    rfl
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  rw [LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
    sd_rhoA_coe τ d hab, sd_rhoA_coe τ d hce, sd_rhoA_coe τ d hce, sd_rhoA_coe τ d hab, hu]
  have s1 : b = c → sameBlock a e := fun h1 => sd_sb_trans hab (by rw [h1]; exact hce)
  have s2 : e = a → sameBlock c b := fun h2 => sd_sb_trans hce (by rw [h2]; exact hab)
  split_ifs with h1 h2 h2
  · rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub,
      sd_rhoA_coe τ d (s1 h1), sd_rhoA_coe τ d (s2 h2)]
  · rw [sub_zero, sub_zero, sd_rhoA_coe τ d (s1 h1)]
  · rw [zero_sub, zero_sub, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      Submodule.coe_neg, sd_rhoA_coe τ d (s2 h2)]
  · simp
end PositivityTheory.KReal.GoodSideLattices
