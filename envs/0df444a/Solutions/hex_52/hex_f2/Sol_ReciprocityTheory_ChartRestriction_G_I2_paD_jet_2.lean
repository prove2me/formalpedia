-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.paD_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:43:31.688232+00:00
-- url     : https://prove2.me/submissions/844a4539-ced1-4e6b-8b1c-2d3e4529733a

import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Definitions.hex_60.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropABSt
import Definitions.hex_ec.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaThContinuous
import Definitions.hex_d3.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_ExpNEllMem
import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Theorems.hex_e4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_I2_paD_add
import Theorems.hex_b9.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_I2_paD_smul
import Theorems.hex_ad.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_I2_paMono_contDiff
import Theorems.hex_c5.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_cd_sum
import Theorems.hex_66.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_cd_smul
import Theorems.hex_77.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paD_add
import Theorems.hex_61.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paD_smul
import Theorems.hex_9b.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paD_zero
import Theorems.hex_17.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_I2_paD_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
private theorem paD_sum_smul_paMono (α : ι →₀ ℕ) (s : Finset (ι →₀ ℕ)) (f : (ι →₀ ℕ) → ℂ) :
    paD α (∑ β ∈ s, f β • paMono (ι := ι) β) = ∑ β ∈ s, f β * paD α (paMono β) := by
  refine Finset.induction_on s (by simp [FPw.paD_zero]) ?_
  intro b s hb ih
  rw [Finset.sum_insert hb, FPw.paD_add α (pa_cd_smul _ _) (pa_cd_sum _ _),
    FPw.paD_smul α _ (paMono_contDiff _), ih, Finset.sum_insert hb]
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (c : ℕ) (H : EuclideanSpace ℂ ι → ℂ) {α : ι →₀ ℕ} (hα : α ∈ paS c) :
    paD α (paJet c H) = paD α H := by
  show paD α (∑ β ∈ paS c, (paD β H / paFact β) • paMono β) = _
  rw [paD_sum_smul_paMono, Finset.sum_eq_single α]
  · have hf : (paFact α : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [paD_mono, if_pos rfl, div_mul_cancel₀ _ hf]
  · intro β _ hβ
    rw [paD_mono, if_neg (Ne.symm hβ), mul_zero]
  · intro h
    exact absurd hα h
end ReciprocityTheory.ChartRestriction.G.I2
