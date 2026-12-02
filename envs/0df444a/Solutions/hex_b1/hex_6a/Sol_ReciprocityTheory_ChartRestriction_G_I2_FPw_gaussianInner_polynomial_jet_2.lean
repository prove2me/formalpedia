-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.FPw.gaussianInner_polynomial_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:09:06.368551+00:00
-- url     : https://prove2.me/submissions/5bf77672-e42b-413a-b301-d3330f5f030c

import Definitions.hex_20.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaPolyTranslate
import Definitions.hex_98.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaIPZeroRight
import Theorems.hex_3b.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paJet_add
import Theorems.hex_38.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paJet_smul
import Theorems.hex_e3.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paJet_zero
import Theorems.hex_3b.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paJet_mono
import Theorems.hex_f9.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_gaussianInner_zero_left
import Theorems.hex_1c.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_gaussianInner_monomial_high
import Theorems.hex_ce.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paPoly_contDiff
import Theorems.hex_5d.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paPoly_mono
import Theorems.hex_99.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_add_left
import Theorems.hex_64.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_smul_left
import Theorems.hex_7a.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_I2_paJet_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution {q c d : ℕ} (hq : 1 ≤ q) {S G : EuclideanSpace ℂ ι → ℂ} (hS : S ∈ paPoly d)
    (hG : G ∈ paPoly c) : paIP q S G = paIP q (paJet c S) G := by
  have hupd : paPoly (ι := ι) d ≤ paPoly (max d c) := paPoly_mono (le_max_left _ _)
  have hupc : paPoly (ι := ι) c ≤ paPoly (max d c) := paPoly_mono (le_max_right _ _)
  induction hS using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [paJet_mono]
    split_ifs with h
    · rfl
    · rw [gaussianInner_monomial_high hq h hG, gaussianInner_zero_left]
  | zero => rw [paJet_zero]
  | add x y hx hy ihx ihy =>
    rw [paJet_add c (paPoly_contDiff hx) (paPoly_contDiff hy),
      gaussianInner_add_left hq (hupd hx) (hupd hy) (hupc hG),
      gaussianInner_add_left hq (hupc (paJet_mem c x)) (hupc (paJet_mem c y)) (hupc hG), ihx, ihy]
  | smul r x hx ihx =>
    rw [paJet_smul c r (paPoly_contDiff hx), gaussianInner_smul_left, gaussianInner_smul_left, ihx]
end ReciprocityTheory.ChartRestriction.G.I2.FPw
