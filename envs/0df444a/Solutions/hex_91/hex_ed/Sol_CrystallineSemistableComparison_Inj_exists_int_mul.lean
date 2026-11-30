-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.exists_int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:35:57.375818+00:00
-- url     : https://prove2.me/submissions/28e0924a-d632-42af-a49e-1d488d50d747

import Mathlib
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {p : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (v : ℚ_[p] ⊗[ℤ_[p]] T) : ∃ s : ℤ_[p], s ≠ 0 ∧ ∃ x : T, (s : ℚ_[p]) • v = (1 : ℚ_[p]) ⊗ₜ x := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul q y =>
    obtain ⟨⟨ζ, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) q
    refine ⟨s, nonZeroDivisors.ne_zero s.2, ζ • y, ?_⟩
    simp only at hs
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    calc ((s : ℤ_[p]) : ℚ_[p]) • q = q * algebraMap ℤ_[p] ℚ_[p] s := by rw [smul_eq_mul, mul_comm]; rfl
      _ = algebraMap ℤ_[p] ℚ_[p] ζ := hs
      _ = ζ • (1 : ℚ_[p]) := by rw [Algebra.smul_def, mul_one]
  | add v v' hv hv' =>
    obtain ⟨s, hs, x, hx⟩ := hv
    obtain ⟨s', hs', x', hx'⟩ := hv'
    refine ⟨s * s', mul_ne_zero hs hs', s' • x + s • x', ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← hx, ← hx', smul_add]
    simp only [PadicInt.coe_mul]
    rw [← algebraMap_smul ℚ_[p] s', ← algebraMap_smul ℚ_[p] s, smul_smul, smul_smul]
    congr 2 <;> simp [PadicInt.algebraMap_apply] <;> ring
end CrystallineSemistableComparison.Inj
