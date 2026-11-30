-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Prism.homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:56:31.841876+00:00
-- url     : https://prove2.me/submissions/5cd1bde5-1efe-47b8-8c42-972e63a7a1d2

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_ad.hex_52.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_sum_pairs
import Theorems.hex_a9.hex_57.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_cof_P
import Theorems.hex_60.hex_2b.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_P_cof
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_lab_comp
import Theorems.hex_bc.hex_3c.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_val_succAbove
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.Hodge.Prism
theorem _root_.solution (n : ℕ) (f : Cn (Cyl G) (n + 1)) :
    dn G n (hop G n f) + hop G (n + 1) (dn (Cyl G) (n + 1) f) =
      P G (𝟙 _) (lab (n + 2) 0) f - P G (𝟙 _) (lab (n + 2) (n + 2)) f := by
  let S : Fin (n + 2) → Fin (n + 1) → Cn G (n + 1) := fun i j ↦
    ((-1 : R) ^ ((i : ℕ) + (j : ℕ))) • P G (SimplexCategory.σ j ≫ SimplexCategory.δ i) (lab (n + 2) (j + 1)) f
  let T : Fin (n + 3) → Fin (n + 2) → Cn G (n + 1) := fun i j ↦
    ((-1 : R) ^ ((i : ℕ) + (j : ℕ))) • P G (SimplexCategory.δ i ≫ SimplexCategory.σ j)
      ((lab (n + 3) (j + 1)).comp (Fin.succAboveOrderEmb i).toOrderHom) f
  have e1 : dn G n (hop G n f) = ∑ i, ∑ j, S i j := by
    simp only [dn, hop, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, cof_P, Finset.smul_sum,
      smul_smul, S, pow_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    first | rfl | exact congrArg₂ (· • ·) (mul_comm _ _) rfl
  have e2 : hop G (n + 1) (dn (Cyl G) (n + 1) f) = ∑ j, ∑ i, T i j := by
    simp only [dn, hop, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, P_cof, Finset.smul_sum,
      smul_smul, T, pow_add]
    rw [Finset.sum_comm]
  have h1 : ∀ i j, i ≤ j.castSucc → T i.castSucc j.succ = - S i j := by
    intro i j h
    have hl : (lab (n + 3) ((j : ℕ) + 1 + 1)).comp (Fin.succAboveOrderEmb i.castSucc).toOrderHom =
        lab (n + 2) (j + 1) := by
      refine lab_comp _ _ _ fun x ↦ ?_
      have h' : i.val ≤ j.val := h
      rw [val_succAbove]
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    have s : ((-1 : R) ^ ((i : ℕ) + ((j : ℕ) + 1))) = -(-1) ^ ((i : ℕ) + (j : ℕ)) := by
      rw [← add_assoc, pow_succ]; simp
    simp only [T, S, Fin.val_castSucc, Fin.val_succ, hl, SimplexCategory.δ_comp_σ_of_le h, s, neg_smul]
  have h2 : ∀ i j, j.castSucc < i → T i.succ j.castSucc = - S i j := by
    intro i j h
    have hl : (lab (n + 3) ((j : ℕ) + 1)).comp (Fin.succAboveOrderEmb i.succ).toOrderHom =
        lab (n + 2) (j + 1) := by
      refine lab_comp _ _ _ fun x ↦ ?_
      have h' : j.val < i.val := h
      rw [val_succAbove]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have s : ((-1 : R) ^ ((i : ℕ) + 1 + (j : ℕ))) = -(-1) ^ ((i : ℕ) + (j : ℕ)) := by
      rw [show (i : ℕ) + 1 + (j : ℕ) = (i : ℕ) + (j : ℕ) + 1 by omega, pow_succ]; simp
    simp only [T, S, Fin.val_castSucc, Fin.val_succ, hl, SimplexCategory.δ_comp_σ_of_gt h, s, neg_smul]
  have d1 : ∀ j : Fin (n + 2), T j.castSucc j + T j.succ j =
      P G (𝟙 _) (lab (n + 2) j) f - P G (𝟙 _) (lab (n + 2) (j + 1)) f := by
    intro j
    have hl1 : (lab (n + 3) ((j : ℕ) + 1)).comp (Fin.succAboveOrderEmb j.castSucc).toOrderHom =
        lab (n + 2) j := by
      refine lab_comp _ _ _ fun x ↦ ?_
      rw [val_succAbove]
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    have hl2 : (lab (n + 3) ((j : ℕ) + 1)).comp (Fin.succAboveOrderEmb j.succ).toOrderHom =
        lab (n + 2) (j + 1) := by
      refine lab_comp _ _ _ fun x ↦ ?_
      rw [val_succAbove]
      simp only [Fin.val_succ]
      split_ifs <;> omega
    simp only [T, hl1, hl2, SimplexCategory.δ_comp_σ_self, SimplexCategory.δ_comp_σ_succ, Fin.val_castSucc,
      Fin.val_succ]
    have s1 : ((-1 : R) ^ ((j : ℕ) + (j : ℕ))) = 1 := by rw [← two_mul, pow_mul]; simp
    have s2 : ((-1 : R) ^ ((j : ℕ) + 1 + (j : ℕ))) = -1 := by
      rw [show (j : ℕ) + 1 + (j : ℕ) = (j : ℕ) + (j : ℕ) + 1 by omega, pow_succ, s1]; simp
    rw [s1, s2]
    simp [sub_eq_add_neg]
  rw [e1, e2, sum_pairs n T S h1 h2, Finset.sum_congr rfl fun j _ ↦ d1 j,
    Fin.sum_univ_eq_sum_range (fun k ↦ P G (𝟙 _) (lab (n + 2) k) f - P G (𝟙 _) (lab (n + 2) (k + 1)) f) (n + 2),
    Finset.sum_range_sub']
end GlobalTheory.CompanionTheory.Hodge.Prism
