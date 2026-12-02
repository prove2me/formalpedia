-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_truncation_bits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:44.443315+00:00
-- url     : https://prove2.me/submissions/a0dc7a23-27c4-4c4f-a9bd-a6972e1fa938

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian
public import Theorems.hex_9f.hex_a1.Thm_UnitaryProducts_PaperProof_truncBits_odd_from_sign
public import Theorems.hex_3d.hex_c3.Thm_UnitaryProducts_PaperProof_truncBits_entry_sqrt_chain
public import Theorems.hex_29.hex_69.Thm_UnitaryProducts_PaperProof_truncBits_error_chain
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_b8.hex_97.Thm_UnitaryProducts_maxEntryNorm_le
public import Theorems.hex_89.hex_61.Thm_UnitaryProducts_norm_le_sparsity_mul_maxEntryNorm
public import Theorems.hex_52.hex_8c.Thm_UnitaryProducts_truncBits_eq_self_iff
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem truncation_proof_bounds (k : ℕ) :
    ((∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x) ∧
      ∀ x, (truncation (d := d) k).1 x = x ↔ ∃ m : ℤ, x = m / 2 ^ k) ∧
    (∀ (H : ℝ → 𝕄) (t : ℝ), ∀ i j,
      |UnitaryProducts.truncBits k (H t i j).re-(H t i j).re| ≤ ((2:ℝ)^k)⁻¹ ∧
      |UnitaryProducts.truncBits k (H t i j).im-(H t i j).im| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄), A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian →
      UnitaryProducts.RowSparse s (A-(truncation k).2.2.1 A) →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹) := by
  -- (i): oddness.
  have hodd : ∀ x, truncBits k (-x) = -truncBits k x := truncBits_odd_from_sign k
  -- The displayed scalar loss bounds both components of each entry.
  have hcomponents : ∀ (H : ℝ → 𝕄) (t : ℝ), ∀ i j,
      |truncBits k (H t i j).re - (H t i j).re| ≤ ((2 : ℝ)^k)⁻¹ ∧
      |truncBits k (H t i j).im - (H t i j).im| ≤ ((2 : ℝ)^k)⁻¹ := by
    intro H t i j
    have hr := truncBits_error_chain k (H t i j).re
    have hi := truncBits_error_chain k (H t i j).im
    exact ⟨by simpa only [abs_sub_comm] using (hr.1.trans_lt hr.2).le,
      by simpa only [abs_sub_comm] using (hi.1.trans_lt hi.2).le⟩
  have hpoint : ∀ A : 𝕄, A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹ := by
    intro A hA
    refine ⟨(scalarEntryMap_and_error_isHermitian (truncBits k) hodd hA).1, ?_, ?_⟩
    · intro i j hij
      change (⟨truncBits k (A i j).re, truncBits k (A i j).im⟩ : ℂ) = 0
      have hz : truncBits k 0 = 0 := Function.Odd.map_zero hodd
      simp only [hij, Complex.zero_re, Complex.zero_im, hz]
      rfl
    · exact maxEntryNorm_le (by positivity)
        (fun i j ↦ by
          have hc := truncBits_entry_sqrt_chain k (A i j)
          exact (hc.1.trans_lt (hc.2.1.trans_eq hc.2.2)).le)
  refine ⟨⟨hodd, truncBits_eq_self_iff k⟩, hcomponents, hpoint, ?_⟩
  -- (ii): apply Schur to the Hermitian error and insert the max-entry bound.
  intro A s hA hs
  exact (norm_le_sparsity_mul_maxEntryNorm (hA.sub (hpoint A hA).1) hs).trans
    ((mul_le_mul_of_nonneg_left (hpoint A hA).2.2 (Nat.cast_nonneg s)).trans_eq (by ring))
end UnitaryProducts.PaperProof
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (k : ℕ) :
    Function.Odd (truncation (d := d) k).1 ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian →
      UnitaryProducts.RowSparse s (A - (truncation k).2.2.1 A) →
      ‖A - (truncation k).2.2.1 A‖ ≤ Real.sqrt 2 * s * ((2 : ℝ)^k)⁻¹) := by
  have h := truncation_proof_bounds (d := d) k
  exact ⟨h.1.1, h.2.2.2⟩
end UnitaryProducts.PaperProof
