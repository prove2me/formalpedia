-- Prove2me | solution 1 for UnitaryProducts.PaperProof.odd_of_scalarEntryMap_preserves_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:28.142223+00:00
-- url     : https://prove2.me/submissions/0e6289e9-173f-4845-9d73-7b85d24f35c9

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (hd : 2 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ A : 𝕄, A.IsHermitian → (scalarEntryMap F A).IsHermitian) :
    Function.Odd F := by
  classical
  let p : Fin d := ⟨0, by omega⟩
  let q : Fin d := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q]
  intro y
  let M : 𝕄 := fun i j ↦ if i = p ∧ j = q then ⟨0, y⟩ else 0
  let A := M + M.conjTranspose
  have hA : A.IsHermitian := by
    change (M + M.conjTranspose).conjTranspose = M + M.conjTranspose
    simp [Matrix.conjTranspose_add, add_comm]
  have hAqp : (A q p).im = -y := by
    simp only [A, Matrix.add_apply, Pi.add_apply, Matrix.conjTranspose_apply]
    simp [M, hpq, hpq.symm]
  have hApq : (A p q).im = y := by
    simp only [A, Matrix.add_apply, Pi.add_apply, Matrix.conjTranspose_apply]
    simp [M, hpq, hpq.symm]
  have he := congrArg Complex.im ((hF A hA).apply q p)
  simpa [scalarEntryMap, hAqp, hApq] using he.symm
end UnitaryProducts.PaperProof
