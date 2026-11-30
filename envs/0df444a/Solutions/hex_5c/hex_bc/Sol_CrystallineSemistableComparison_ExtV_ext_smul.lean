-- Prove2me | solution 1 for CrystallineSemistableComparison.ExtV.ext_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:37:22.764841+00:00
-- url     : https://prove2.me/submissions/5410de22-9752-4b6b-964f-0819596b3606

import Mathlib
import Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
import Theorems.hex_40.hex_51.Thm_CrystallineSemistableComparison_ExtV_ext_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.ExtV
variable {p : ℕ} [Fact p.Prime] {T Q C : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Q] [CommRing C]
  (ρ : ℚ_[p] →+* C) (g : T →+ (Q →+ C))
variable {ρ g}
namespace CrystallineSemistableComparison.ExtV
theorem _root_.solution (hg : ∀ (r : ℤ_[p]) (v : T) (f : Q), g (r • v) f = ρ (algebraMap ℤ_[p] ℚ_[p] r) * g v f)
    (z : ℚ_[p]) (w : ℚ_[p] ⊗[ℤ_[p]] T) (f : Q) : ext ρ g hg (z • w) f = ρ z * ext ρ g hg w f := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [TensorProduct.smul_tmul', ext_tmul, ext_tmul, smul_eq_mul, map_mul, mul_assoc]
  | add u w hu hw => rw [smul_add, map_add, AddMonoidHom.add_apply, hu, hw, map_add, AddMonoidHom.add_apply, mul_add]
end CrystallineSemistableComparison.ExtV
