-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.residue_at_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:23.690533+00:00
-- url     : https://prove2.me/submissions/b4004f38-b37f-4a06-bfb1-afabbbc8881b

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Theorems.hex_12.hex_a8.Thm_Formalism_RepresentationBoundsCohomology_N2_residue_finite_holds
import Theorems.hex_81.hex_c9.Thm_Formalism_RepresentationBoundsCohomology_N2_geom_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatResCut := by
  unfold StatResCut
  intro n _ ℓ c G Hm s H i j hℓ hc hG hHm hH hrec
  have hF : StatResFinite := residue_finite_holds
  unfold StatResFinite at hF
  have hq : (1:ℝ) < ℓ - 1 := by linarith
  have hq0 : (0:ℝ) < ℓ - 1 := by linarith
  have h1 := hF n ℓ c s H (by linarith) hrec i j
  have hK0 : (0:ℝ) ≤ 2 * G + c + 3 := by linarith
  have hsum : ∑ a ∈ Finset.range j, (H (i + ((a + 1 : ℕ) : ZMod n)) + c + 3) / (ℓ - 1) ^ a ≤
      ∑ a ∈ Finset.range j, (2 * G + c + 3) / (ℓ - 1) ^ a := by
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mem_range] at ha
    have hb := hH (a + 1) (by omega) (by omega)
    rw [div_eq_mul_inv, div_eq_mul_inv (2 * G + c + 3)]
    apply mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_pos hq0 a).le)
    linarith
  have hg := geom_id (2 * G + c + 3) (ℓ - 1) hq j
  have htail : 0 ≤ (2 * G + c + 3) * (ℓ - 1) / ((ℓ - 1 - 1) * (ℓ - 1) ^ j) := by
    apply div_nonneg (mul_nonneg hK0 hq0.le)
    exact mul_nonneg (by linarith) (pow_pos hq0 j).le
  have hlast : s (i + (j : ZMod n)) / (ℓ - 1) ^ j ≤ Hm / (ℓ - 1) ^ j := by
    rw [div_eq_mul_inv, div_eq_mul_inv Hm]
    exact mul_le_mul_of_nonneg_right (hHm _) (inv_nonneg.mpr (pow_pos hq0 j).le)
  have hfin : (2 * G + c + 3) * (ℓ - 1) / (ℓ - 1 - 1) = (2 * G + c + 3) * (ℓ - 1) / (ℓ - 2) := by
    rw [show ℓ - 1 - 1 = ℓ - 2 by ring]
  linarith
end Formalism.RepresentationBoundsCohomology.N2
