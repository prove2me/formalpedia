-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.tmul_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:38.079463+00:00
-- url     : https://prove2.me/submissions/d04bcac3-abe0-4c53-8d6b-fc3ba4a43720

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Theorems.hex_f7.hex_19.Thm_CrystallineSemistableComparison_Adic_isLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]
namespace CrystallineSemistableComparison.Adic
theorem _root_.solution (v : ℚ_[l] ⊗[ℤ_[l]] M) : ∃ (c : ℚ_[l]) (x : M), v = c ⊗ₜ x := by
  have hL := isLoc (l := l) (M := M)
  obtain ⟨⟨x, s⟩, hv⟩ := IsLocalizedModule.mk'_surjective (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) v
  refine ⟨(algebraMap ℤ_[l] ℚ_[l] s)⁻¹, x, ?_⟩
  rw [← hv]
  simp only [Function.uncurry_apply_pair]
  rw [IsLocalizedModule.mk'_eq_iff, TensorProduct.mk_apply, Submonoid.smul_def, TensorProduct.smul_tmul',
    Algebra.smul_def, mul_inv_cancel₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
end CrystallineSemistableComparison.Adic
