-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.first_pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:37.352061+00:00
-- url     : https://prove2.me/submissions/3694bf58-d604-4509-87ed-0acf0887fb97

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Theorems.hex_df.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_GV_mul_inv
import Theorems.hex_5e.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_KH_pos
import Theorems.hex_1f.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_inv_le
import Theorems.hex_8d.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_mul_le
import Theorems.hex_a6.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_nonneg
import Theorems.hex_70.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_key_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (hCG : IsClosedSubgroup (GV k r)) (hL : ∀ g ∈ GV k r, 1 ≤ gN g) {a : ℝ} (ha : 0 ≤ a)
    {s y : Mat k r} (hs : s ∈ GV k r) (hy : y ∈ GV k r) {c1 c2 C1 C2 : ℝ}
    (h1 : c1 ≤ C1 * gN y ^ (-a)) (h2 : c2 ≤ C2 * gN (s * y) ^ (-a)) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    c1 * c2 ≤ C1 * C2 * KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * gN s ^ (-(a / 2))) := by
  have hK := KH_pos hCG hL
  have hsy : s * y ∈ GV k r := hCG.mul_mem _ hs _ hy
  have hX : gN s ≤ KH k r * (gN y * gN (s * y)) := by
    have e : s * y * y⁻¹ = s := by rw [Matrix.mul_assoc, GV_mul_inv hy, Matrix.mul_one]
    calc gN s = gN (s * y * y⁻¹) := by rw [e]
      _ ≤ gN (s * y) * gN y⁻¹ := gN_mul_le _ _
      _ ≤ gN (s * y) * (KH k r * gN y) := mul_le_mul_of_nonneg_left (gN_inv_le hy) (gN_nonneg _)
      _ = KH k r * (gN y * gN (s * y)) := by ring
  have hkb := key_bound (hL y hy) (hL _ hsy) (hL s hs) hK ha hX
  calc c1 * c2 ≤ (C1 * gN y ^ (-a)) * (C2 * gN (s * y) ^ (-a)) :=
        mul_le_mul h1 h2 hc2 (le_trans hc1 h1)
    _ = C1 * C2 * (gN y ^ (-a) * gN (s * y) ^ (-a)) := by ring
    _ ≤ C1 * C2 * (KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * gN s ^ (-(a / 2)))) :=
        mul_le_mul_of_nonneg_left hkb (mul_nonneg hC1 hC2)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
