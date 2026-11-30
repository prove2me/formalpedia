-- Prove2me | solution 1 for GlobalTheory.SmoothForms.HeightCoset.infHt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:34.892349+00:00
-- url     : https://prove2.me/submissions/156b23c9-3c18-4db2-a810-71d277d29ea4

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Theorems.hex_4e.hex_ad.Thm_GlobalTheory_SmoothForms_HeightCoset_infNorm_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.HeightCoset
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
namespace GlobalTheory.SmoothForms.HeightCoset
theorem _root_.solution (τ : D.what₂.Tau) (x g : GA D V) :
    infHt θ V τ (x * g) ≤ infHt θ V τ x * infHt θ V τ g := by
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) (max_le ?_ ?_)
  · refine (infNorm_mul_le θ V τ x g).trans (mul_le_mul' ?_ ?_) <;>
      exact le_max_of_le_right (le_max_left _ _)
  · rw [_root_.mul_inv_rev, mul_comm (infHt θ V τ x)]
    refine (infNorm_mul_le θ V τ g⁻¹ x⁻¹).trans (mul_le_mul' ?_ ?_) <;>
      exact le_max_of_le_right (le_max_right _ _)
end GlobalTheory.SmoothForms.HeightCoset
