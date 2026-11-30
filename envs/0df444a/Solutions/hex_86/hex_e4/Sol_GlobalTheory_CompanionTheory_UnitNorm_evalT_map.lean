-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.evalT_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:10.770664+00:00
-- url     : https://prove2.me/submissions/5f2f3470-7b2d-4a3f-97f6-2895797fcfc0

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
import Theorems.hex_25.hex_b6.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalRight_mk
import Theorems.hex_7e.hex_1a.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (τ : O' →ₐ[O] O') (s : E →ₐ[O] E) (hs : ∀ x, s (j x) = j (τ x))
    (hMs : M.map s = M) (t : O' ⊗[O] AdjoinRoot P) :
    (evalT j P M hM t).map s =
      evalT j P M hM (Algebra.TensorProduct.map τ (AlgHom.id O (AdjoinRoot P)) t) := by
  have hφ : ∀ A : Matrix (Fin n) (Fin n) E, A.map s = s.mapMatrix A := fun _ => rfl
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x r =>
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    rw [Algebra.TensorProduct.map_tmul, evalT_tmul, evalT_tmul, evalRight_mk, AlgHom.id_apply,
      evalRight_mk, hφ, map_mul, ← aeval_algHom_apply, ← hφ M, hMs, ← hs]
    congr 1
    ext a b
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ← ha, ← hb]
    ext a b
    simp
end GlobalTheory.CompanionTheory.UnitNorm
