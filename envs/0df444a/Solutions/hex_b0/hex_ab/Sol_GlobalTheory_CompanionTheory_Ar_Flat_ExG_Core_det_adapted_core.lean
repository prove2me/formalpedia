-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.det_adapted_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:28:11.199716+00:00
-- url     : https://prove2.me/submissions/487bafed-e80b-405a-80ac-0d173df93ddb

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_ad.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_isFiltration_kerFil
import Theorems.hex_c2.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_filSpace_kerFil
import Theorems.hex_e5.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_isLatticeBasis_mkQ
import Theorems.hex_c2.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_exists_unit_of_val_eq
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_42.hex_7e.Thm_GlobalTheory_FrameModel_det_append_eq_mul_det
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution : ∀ (C : Type) [Field C] (w : Valuation C ℝ≥0) (ℓ : C), 0 < w ℓ → w ℓ < 1 → ∀ (S : Type) [Fintype S] [DecidableEq S] (a : S → w.valuationSubring) (p q : ℕ) (τ : S) (r : S → ℕ) (W : Type) [AddCommGroup W] [Module C W] [Module w.valuationSubring W] [IsScalarTower w.valuationSubring C W] (g : S → (Fin (p + q) → C) →ₗ[C] W) (v : Fin p → W) (U : Fin (p + q) → Fin (p + q) → C) (A : Matrix (Fin (p + q)) (Fin (p + q)) C), Function.Injective a → (∀ f : S → Fin (p + q) → C, ∑ s, g s (f s) = 0 → ∀ s, g s (f s) = 0) → (∀ s, Module.finrank C (LinearMap.ker (g s)) = r s) → r τ = q → LinearIndependent C v → (∀ y, y ∈ Submodule.span w.valuationSubring (Set.range v) ↔ y ∈ LinearMap.range (g τ) ∧ ∃ f ∈ freeLattice a (p + q), ∑ s, g s (f s) = y) → (∀ i, g τ (U (Fin.castAdd q i)) = v i) → (∀ j, g τ (U (Fin.natAdd p j)) = 0) → IsLatticeBasis w (fun j => U (Fin.natAdd p j)) (eigenQuot (W := fun _ => Fin (p + q) → C) (kerFil a (p + q) g) τ) → IsLatticeBasis w (fun i => ∑ j, A i j • U j) (eigenQuot (W := fun _ => Fin (p + q) → C) (freeLattice a (p + q)) τ) → ∃ ε : (w.valuationSubring)ˣ, A.det * (∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C))) ^ (p + q) = (ε : w.valuationSubring) * ∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C)) ^ r s := by
  intro C _ w ℓ hℓ0 hℓ1 S _ _ a p q τ r W _ _ _ _ g v U A ha hind hrank hrq hv hspan hU1 hU2 hM hX
  have hFil := isFiltration_kerFil a (p + q) g
  have hLie := isLatticeBasis_mkQ a ha (p + q) g τ v hind hv hspan
    (fun i => U (Fin.castAdd q i)) hU1
  obtain ⟨c, hc, hdet⟩ := GlobalTheory.FrameModel.det_append_eq_mul_det C w ℓ hℓ0 hℓ1 S a p q
    (kerFil a (p + q) g) τ ha hFil _ _ _ hX hLie hM
  have happ : Fin.append (fun i => U (Fin.castAdd q i)) (fun j => U (Fin.natAdd p j)) = U := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  have hx : Matrix.of (fun i => ∑ j, A i j • U j) = A * Matrix.of U := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [happ, hx, Matrix.det_mul] at hdet
  have hAU : (A * Matrix.of U).det ≠ 0 := by
    have hu : IsUnit (Matrix.of (fun i => ∑ j, A i j • U j)) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 hX.1
    rw [hx] at hu
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hU0 : (Matrix.of U).det ≠ 0 := by
    rw [Matrix.det_mul] at hAU
    exact right_ne_zero_of_mul hAU
  have hcA : c * A.det = 1 := by
    have h1 : (c * A.det) * (Matrix.of U).det = 1 * (Matrix.of U).det := by
      rw [one_mul, mul_assoc]; exact hdet.symm
    exact mul_right_cancel₀ hU0 h1
  have hne : ∀ s ∈ Finset.univ.erase τ, (a τ : C) - (a s : C) ≠ 0 := fun s hs e =>
    (Finset.mem_erase.1 hs).1 (ha (Subtype.ext (sub_eq_zero.1 e))).symm
  have hr : ∀ s, Module.finrank C (filSpace (kerFil a (p + q) g) s) = r s := fun s => by
    rw [filSpace_kerFil a ha (p + q) g s, hrank s]
  have hle : ∀ s, r s ≤ p + q := fun s => by
    rw [← hr s]
    simpa using Submodule.finrank_le (filSpace (kerFil a (p + q) g) s)
  have hval : w (A.det * (∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C))) ^ (p + q)) =
      w (∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C)) ^ r s) := by
    have hwc : w c * w A.det = 1 := by rw [← map_mul, hcA, map_one]
    have hsplit : w ((∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C))) ^ (p + q)) =
        w c * w (∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C)) ^ r s) := by
      simp only [hr] at hc
      rw [hc, map_pow, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [map_pow, ← pow_add, Nat.sub_add_cancel (hle s)]
    rw [map_mul, hsplit, ← mul_assoc, mul_comm (w A.det), hwc, one_mul]
  exact exists_unit_of_val_eq (Finset.prod_ne_zero_iff.2 fun s hs => pow_ne_zero _ (hne s hs)) hval
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
