-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.translate_zeroModeLift_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:37.900813+00:00
-- url     : https://prove2.me/submissions/1ef4aa63-78a1-415a-8247-2ea3bea15273

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_fb.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusC
import Theorems.hex_18.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_I2_ct_Hf_uc
import Theorems.hex_24.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_decomp
import Theorems.hex_49.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sub_l
import Theorems.hex_fb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_wmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
variable {K : Submodule ℝ (EuclideanSpace ℂ ι)} (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (q : ℕ) (β : EuclideanSpace ℂ (Fin (Col.gB K)) → ℂ) (a v : EuclideanSpace ℂ ι) :
    cexp (q * Real.pi * Hf v a - q * Real.pi * Hf a a / 2) *
        (cexp ((q * Real.pi / 2 : ℂ) * Col.S K (v - a)) * β (Col.wmap K (v - a))) =
      cexp ((q * Real.pi / 2 : ℂ) * Col.S K a - q * Real.pi * Hf a a / 2 +
          q * Real.pi * Hf (Col.wmap K a) (Col.wmap K a) / 2) *
        cexp (-(2 * Real.pi * q : ℂ) * I * Hf v (Col.uc K a)) *
        (cexp ((q * Real.pi / 2 : ℂ) * Col.S K v) * ctU q (Col.wmap K a) β (Col.wmap K v)) := by
  have hz : ∀ k, Col.z K k (v - a) = Col.z K k v - Col.z K k a := fun k => Col.Hf_sub_l _ _ _
  have hS : Col.S K (v - a) = ∑ k, (Col.z K k v - Col.z K k a) ^ 2 := by
    unfold Col.S; simp only [hz]
  have hk : ∀ k, (q : ℂ) * Real.pi * (Col.z K k v * (starRingEnd ℂ) (Col.z K k a)) +
      (q * Real.pi / 2 : ℂ) * (Col.z K k v - Col.z K k a) ^ 2 =
      (q * Real.pi / 2 : ℂ) * Col.z K k a ^ 2 + (q * Real.pi / 2 : ℂ) * Col.z K k v ^ 2 +
        (-(2 * Real.pi * q : ℂ) * I) * (((Col.z K k a).im : ℂ) * Col.z K k v) := by
    intro k
    have hc : (starRingEnd ℂ) (Col.z K k a) = Col.z K k a - 2 * ((Col.z K k a).im : ℂ) * I := by
      apply Complex.ext <;> simp <;> ring
    rw [hc]; ring_nf
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hk k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdec := Col.Hf_decomp hK v a
  have hw : Col.wmap K (v - a) = Col.wmap K v - Col.wmap K a := map_sub _ _ _
  have hww := Col.Hf_wmap hK v a
  unfold ctU
  rw [hw, ct_Hf_uc hK]
  have E : (q : ℂ) * Real.pi * Hf v a - q * Real.pi * Hf a a / 2 +
      (q * Real.pi / 2 : ℂ) * Col.S K (v - a) =
      ((q * Real.pi / 2 : ℂ) * Col.S K a - q * Real.pi * Hf a a / 2 +
          q * Real.pi * Hf (Col.wmap K a) (Col.wmap K a) / 2) +
        -(2 * Real.pi * q : ℂ) * I * ∑ k, ((Col.z K k a).im : ℂ) * Col.z K k v +
        ((q * Real.pi / 2 : ℂ) * Col.S K v +
          ((q : ℂ) * Real.pi * Hf (Col.wmap K v) (Col.wmap K a) -
            q * Real.pi * Hf (Col.wmap K a) (Col.wmap K a) / 2)) := by
    rw [hS, hdec, hww]
    unfold Col.S
    linear_combination hsum
  calc _ = cexp ((q : ℂ) * Real.pi * Hf v a - q * Real.pi * Hf a a / 2 +
        (q * Real.pi / 2 : ℂ) * Col.S K (v - a)) * β (Col.wmap K v - Col.wmap K a) := by
        rw [Complex.exp_add]; ring
    _ = _ := by rw [E]; simp only [Complex.exp_add, Complex.exp_sub]; ring
end ReciprocityTheory.ChartRestriction.G.I2
