-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridScalarProof.grid_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:46.533204+00:00
-- url     : https://prove2.me/submissions/505f4aeb-cb78-495b-9267-71dad2317941

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_1f.hex_b0.Thm_GlobalTheory_LeviCut_GridScalarProof_row_scalar
import Theorems.hex_e6.hex_ee.Thm_GlobalTheory_LeviCut_GridScalarProof_gridP_succ
import Theorems.hex_91.hex_ae.Thm_GlobalTheory_LeviCut_GridScalarProof_grid_van
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution (hS : StepScalar) {a b K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {v : V}
    {φ : V →ₗ[ℚ] ℚ} (he : GlRel (a + b) e) (hD : Dom (a + b) e lam) (hv : IsWt (a + b) e lam v)
    (hij : ∀ i j : ℕ, i < j → j < a + b → e i j v = 0 ∧ (∀ x, φ (e j i x) = 0) ∧ lam j ≤ lam i ∧ lam i ≤ lam j + K)
    {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) :
    ∀ t, t ≤ a → φ (gridP (fun c d => adj (e c d)) K a b t T v) *
      ∏ i ∈ Finset.range t, ∏ j ∈ Finset.Ico a (a + b), (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) = φ (T v) := by
  intro t
  induction t with
  | zero => intro _; simp [gridP]
  | succ t ih =>
    intro ht
    rw [gridP_succ, Module.End.mul_apply, Finset.prod_range_succ, mul_comm (Finset.prod _ _) _, ← mul_assoc,
      row_scalar hS he hD hv hij (by omega : t < a) (grid_van he hD hT t t le_rfl (by omega)) b a (by omega) le_rfl]
    exact ih (by omega)
end GlobalTheory.LeviCut.GridScalarProof
