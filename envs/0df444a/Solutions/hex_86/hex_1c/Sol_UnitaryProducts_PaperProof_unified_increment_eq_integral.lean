-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_increment_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:26.013508+00:00
-- url     : https://prove2.me/submissions/59f9d676-ebb0-46d9-898c-f7cfe2b6450f

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    F b - F a = ∫ s in a..b, derivWithin F J s := by
  have hsub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hderiv_cont : ContinuousOn (derivWithin F J) J :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint : IntervalIntegrable (derivWithin F J) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hderiv_cont.mono hsub
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hF.continuousOn.mono hsub) _ hint
  intro s hs
  have hsJ : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩
  exact ((hF.differentiableOn (by norm_num) s
    (Ioo_subset_Icc_self hsJ)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hsJ.1 hsJ.2)
end UnitaryProducts.PaperProof
