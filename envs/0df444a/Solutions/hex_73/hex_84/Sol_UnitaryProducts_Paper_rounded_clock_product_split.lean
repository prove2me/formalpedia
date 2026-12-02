-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_product_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:29.702032+00:00
-- url     : https://prove2.me/submissions/a7077d29-647f-4752-80cd-ab45b37af702

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem pieceProduct_first_piece (σ : ℕ → ℝ) (A : ℕ → 𝕄) (a b : ℝ) (n : ℕ)
    (hσ0 : σ 0 = a) (hσ : ∀ j, 0 < j → j ≤ n → σ j = b) :
    UnitaryProducts.pieceProduct σ A (n+1) =
      UnitaryProducts.pieceProduct (fun _ ↦ b) A (n+1) * UnitaryProducts.evol (A 0) (a - b) := by
  induction n with
  | zero =>
    change UnitaryProducts.evol (A 0) (σ 0) * 1 =
      UnitaryProducts.evol (A 0) b * 1 * UnitaryProducts.evol (A 0) (a - b)
    rw [mul_one, mul_one, ← UnitaryProducts.evol_add, hσ0]; congr 1; ring
  | succ n ih =>
    change UnitaryProducts.evol (A (n+1)) (σ (n+1)) * UnitaryProducts.pieceProduct σ A (n+1) =
      UnitaryProducts.evol (A (n+1)) b * UnitaryProducts.pieceProduct (fun _ ↦ b) A (n+1) *
        UnitaryProducts.evol (A 0) (a - b)
    rw [ih (fun j hj hjn ↦ hσ j hj (Nat.le_succ_of_le hjn)),
      hσ (n+1) (Nat.succ_pos n) le_rfl, mul_assoc]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (T : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    UnitaryProducts.pieceProduct (roundedClockDuration T N) (fun j : ℕ ↦ H (j/N)) (N+1) =
      UnitaryProducts.evol (H 1) (T/(2*N)) *
        UnitaryProducts.pieceProduct (fun _ ↦ T/N) (fun j : ℕ ↦ H (j/N)) N *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let τ := roundedClockDuration T N
  have hτmid : ∀ j, j ≠ 0 → j ≠ N → τ j = T/N := fun j h0 hN' ↦
    if_neg (by rintro (h | h) <;> contradiction)
  obtain ⟨n, hn⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  have hfirst := pieceProduct_first_piece τ (fun j : ℕ ↦ H (j/N)) (T/(2*N)) (T/N) n
    (if_pos (Or.inl rfl)) (fun j hj hjn ↦ hτmid j (by omega) (by omega))
  rw [← hn] at hfirst
  have hτN : τ N = T/(2*N) := if_pos (Or.inr rfl)
  have hHN : H ((N:ℝ)/N) = H 1 := by rw [div_self hN0.ne']
  have hH0 : H (((0:ℕ):ℝ)/N) = H 0 := by rw [Nat.cast_zero, zero_div]
  have hsub : T/(2*N) - T/N = -(T/(2*N)) := by field_simp; ring
  change UnitaryProducts.evol (H ((N:ℝ) / N)) (τ N) *
      UnitaryProducts.pieceProduct τ (fun j : ℕ ↦ H (j/N)) N = _
  rw [hfirst, hτN, hHN, hsub, ← mul_assoc]
  simp only [hH0]
end UnitaryProducts.Paper
