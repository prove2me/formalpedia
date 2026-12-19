-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.norm_maxUnramifiedFrobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:58:06.786891+00:00
-- url     : https://prove2.me/submissions/9688f215-a6fb-4889-b0d0-f5faea1a3f5f

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Theorems.hex_01.hex_22.Thm_GroundTheory_PAdicHodge_norm_pow_natDegree_minpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : K₀) : ‖((maxUnramifiedFrobenius K x : K₀) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by
  have hm : minpoly ℚ_[p] ((maxUnramifiedFrobenius K x : K₀) : PadicAlgCl p) = minpoly ℚ_[p] (x : PadicAlgCl p) := by
    rw [← IntermediateField.minpoly_eq, ← IntermediateField.minpoly_eq, minpoly.algEquiv_eq]
  have h1 := norm_pow_natDegree_minpoly ((maxUnramifiedFrobenius K x : K₀) : PadicAlgCl p)
  have h2 := norm_pow_natDegree_minpoly (x : PadicAlgCl p)
  rw [hm] at h1
  have hd : (minpoly ℚ_[p] (x : PadicAlgCl p)).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (x : PadicAlgCl p))).ne'
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd).1 (h1.trans h2.symm)
end GroundTheory.PAdicHodge.ACris
