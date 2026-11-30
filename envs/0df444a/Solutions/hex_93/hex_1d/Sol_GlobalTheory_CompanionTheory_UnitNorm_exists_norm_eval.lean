-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.exists_norm_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:43.702281+00:00
-- url     : https://prove2.me/submissions/deef242d-6de8-4360-836e-db2947d342d9

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
import Theorems.hex_25.hex_b6.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalRight_mk
import Theorems.hex_7e.hex_1a.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_tmul
import Theorems.hex_34.hex_26.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_poly
import Theorems.hex_86.hex_e4.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_map
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CompanionTheory_UnitNorm_pow_compat
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow
import Theorems.hex_91.hex_a4.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_val
import Theorems.hex_e3.hex_fc.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_succ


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
variable {k E O O' : Type} [Field k] [Field E] [Algebra k E] [CommRing O] [CommRing O']
  [Algebra O O'] [Algebra O k] [Algebra O E] [IsScalarTower O k E]
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (j : O' →ₐ[O] E) (σ : E ≃ₐ[k] E) (τ : O' ≃ₐ[O] O')
    (hτ : ∀ x, σ (j x) = j (τ x)) (S : Subring E) (hS : ∀ x, j x ∈ S) {n : ℕ}
    (γ : GL (Fin n) k) (P : O[X])
    (hP : P.map (algebraMap O k) = (γ : Matrix (Fin n) (Fin n) k).charpoly)
    (s : (O' ⊗[O] AdjoinRoot P)ˣ)
    (hs : ∏ i ∈ Finset.range (Module.finrank k E),
        Algebra.TensorProduct.map ((τ ^ i : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O (AdjoinRoot P))
          (s : O' ⊗[O] AdjoinRoot P) =
      Algebra.TensorProduct.includeRight (AdjoinRoot.root P)) :
    ∃ c : GL (Fin n) E,
      (∃ p : E[X], (c : Matrix (Fin n) (Fin n) E) =
          aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p ∧ ∀ i, p.coeff i ∈ S) ∧
      (∃ q : E[X], ((c⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
          aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) q ∧ ∀ i, q.coeff i ∈ S) ∧
      normGL σ c = incl γ := by
  set M : Matrix (Fin n) (Fin n) E := ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) with hMdef
  have hMk : M = (γ : Matrix (Fin n) (Fin n) k).map (algebraMap k E) := rfl
  have hM : aeval M P = 0 := by
    have h1 : P.map (algebraMap O E) = M.charpoly := by
      rw [hMk, Matrix.charpoly_map, ← hP, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [← aeval_map_algebraMap E, h1, Matrix.aeval_self_charpoly]
  let ev := evalT j P M hM
  let c : GL (Fin n) E := Units.map (ev : _ →* _) s
  have hc : ((c : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = ev s := rfl
  have hci : ((c⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = ev (s⁻¹ : (O' ⊗[O] AdjoinRoot P)ˣ).val := rfl
  have hfix : ∀ i : ℕ, M.map (((σ ^ i : E ≃ₐ[k] E) : E →ₐ[k] E).restrictScalars O) = M := by
    intro i
    rw [hMk]
    ext a b
    exact (σ ^ i).commutes _
  have hmap : ∀ (i : ℕ) (t : O' ⊗[O] AdjoinRoot P),
      ((sigmaGL σ ^ i) (Units.map (ev : _ →* _) s) : GL (Fin n) E).val =
        ev (Algebra.TensorProduct.map ((τ ^ i : O' ≃ₐ[O] O').toAlgHom)
          (AlgHom.id O (AdjoinRoot P)) s.val) := by
    intro i _
    rw [← sigmaGL_pow, sigmaGL_val]
    exact evalT_map j P M hM ((τ ^ i : O' ≃ₐ[O] O').toAlgHom)
      (((σ ^ i : E ≃ₐ[k] E) : E →ₐ[k] E).restrictScalars O)
      (fun x => pow_compat j σ τ hτ i x) (hfix i) s.val
  have key : ∀ m : ℕ, ((twNorm (sigmaGL σ) m c : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      ev (∏ i ∈ Finset.range m, Algebra.TensorProduct.map ((τ ^ i : O' ≃ₐ[O] O').toAlgHom)
        (AlgHom.id O (AdjoinRoot P)) s.val) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [twNorm_succ, Units.val_mul, ih, Finset.prod_range_succ, map_mul, hmap m 0]
  refine ⟨c, ?_, ?_, ?_⟩
  · exact evalT_poly j P M hM S hS s.val
  · exact evalT_poly j P M hM S hS (s⁻¹ : (O' ⊗[O] AdjoinRoot P)ˣ).val
  · apply Units.ext
    show ((twNorm (sigmaGL σ) (Module.finrank k E) c : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = M
    rw [key, hs]
    show evalT j P M hM (1 ⊗ₜ AdjoinRoot.root P) = M
    rw [evalT_tmul, map_one, map_one, one_mul]
    show evalRight P M hM (AdjoinRoot.mk P X) = M
    rw [evalRight_mk, aeval_X]
end GlobalTheory.CompanionTheory.UnitNorm
