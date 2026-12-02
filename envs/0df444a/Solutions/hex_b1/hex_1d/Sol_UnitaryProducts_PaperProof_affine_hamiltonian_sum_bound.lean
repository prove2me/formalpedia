-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_hamiltonian_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:22.98374+00:00
-- url     : https://prove2.me/submissions/3340808b-0136-4292-92d1-a86225f3ce88

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_69.hex_d6.Thm_UnitaryProducts_PaperProof_affine_hamiltonian_cell_bound
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : ∀ s ∈ J, (H s).IsHermitian)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {L h w η : ℝ} (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L)
    (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hη : 0 ≤ η)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hpoint : ∀ j < T, ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp
        (jumpSegment (H ((j : ℝ) / T)) (H (((j : ℝ) + 1) / T)) t)
        (H (((j : ℝ) + 1) / T) - H ((j : ℝ) / T))) J s‖ ≤
      η * ‖H (((j : ℝ) + 1) / T) - H ((j : ℝ) / T)‖ ^ 2) :
    (∑ j ∈ Finset.range T,
      ‖frameOp (H (((j : ℝ) + 1) / T)) (Hd (((j : ℝ) + 1) / T)) -
        frameOp (H ((j : ℝ) / T)) (Hd ((j : ℝ) / T))‖) ≤
      frameBound w * h + η * L ^ 2 := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcell (j : ℕ) (hj : j < T) :
      ‖frameOp (H (((j : ℝ) + 1) / T)) (Hd (((j : ℝ) + 1) / T)) -
        frameOp (H ((j : ℝ) / T)) (Hd ((j : ℝ) / T))‖ ≤
        (frameBound w * h + η * L ^ 2) / T := by
    have hb : ((j : ℝ) + 1) / T ∈ J := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using walkCubic_sample hj
    have hbw : ∀ p q, |(hH _ hb).eigenvalues p - (hH _ hb).eigenvalues q| ≤ w := by
      simpa only [Nat.cast_add, Nat.cast_one] using hwidth (j + 1) hj
    have hab : (j : ℝ) / T < ((j : ℝ) + 1) / T :=
      (div_lt_div_iff_of_pos_right ht).mpr (by linarith)
    have hlength : ((j : ℝ) + 1) / T - (j : ℝ) / T = 1 / T := by ring
    simpa only [hlength, mul_one_div] using
      affine_hamiltonian_cell_bound hH hd hbd hlip hw0 hw hη
        (walkCubic_sample hj.le) hb hab (hwidth j hj.le) hbw (hpoint j hj)
  calc
    _ ≤ ∑ j ∈ Finset.range T, (frameBound w * h + η * L ^ 2) / T :=
      Finset.sum_le_sum fun j hj ↦ hcell j (Finset.mem_range.mp hj)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
end UnitaryProducts.PaperProof
