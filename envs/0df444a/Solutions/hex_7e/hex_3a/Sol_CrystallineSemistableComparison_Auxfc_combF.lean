-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.combF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:10:10.417621+00:00
-- url     : https://prove2.me/submissions/ddb46c58-38c9-4b5a-910b-0f53b424b2c3

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_f3.hex_e5.Thm_CrystallineSemistableComparison_Auxfc_combN
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_89.hex_3e.Thm_CrystallineSemistableComparison_Auxfc_faceMap_comp_succAbove_castSucc
import Theorems.hex_fe.hex_a6.Thm_CrystallineSemistableComparison_Auxfc_E2
import Theorems.hex_67.hex_5b.Thm_CrystallineSemistableComparison_Auxfc_E2b
import Theorems.hex_05.hex_e2.Thm_CrystallineSemistableComparison_Auxfc_E3
import Theorems.hex_e8.hex_da.Thm_CrystallineSemistableComparison_Auxfc_faceMap_castSucc_comp_eq_succ
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4
import Theorems.hex_e0.hex_82.Thm_CrystallineSemistableComparison_Auxfc_faceMap_zero_comp_eq_one
import Theorems.hex_5d.hex_0e.Thm_CrystallineSemistableComparison_Auxfc_E5
import Theorems.hex_03.hex_6d.Thm_CrystallineSemistableComparison_Auxfc_faceMap_last_comp_eq_zero
import Theorems.hex_c3.hex_3c.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_succ
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution {M : Type*} [AddCommGroup M] (n : ℕ) (T : (Fin (n+2) → Fin (n+2)) → (Fin (n+2) → Fin 2) → M) :
    ∑ j : Fin (n+2), ∑ i : Fin (n+1), (-1:ℤ)^(j:ℕ) • (-1:ℤ)^(i:ℕ) • T (j.succAbove ∘ i.predAbove) (bb i) +
    ∑ i : Fin (n+2), ∑ k : Fin (n+3), (-1:ℤ)^(i:ℕ) • (-1:ℤ)^(k:ℕ) • T (i.predAbove ∘ k.succAbove) (bb i ∘ k.succAbove) =
    T id (fun _ => 1) - T id (fun _ => 0) := by
  let Q : ℕ → ℕ → M := fun i k => if h : i < n+2 ∧ k < n+3 then
    T ((⟨i, h.1⟩ : Fin (n+2)).predAbove ∘ (⟨k, h.2⟩ : Fin (n+3)).succAbove)
      (bb (⟨i, h.1⟩ : Fin (n+2)) ∘ (⟨k, h.2⟩ : Fin (n+3)).succAbove) else 0
  have hQ : ∀ (i : Fin (n+2)) (k : Fin (n+3)), Q i k = T (i.predAbove ∘ k.succAbove) (bb i ∘ k.succAbove) :=
    fun i k => by simp only [Q, dif_pos (And.intro i.2 k.2)]
  have key := combN n Q (fun i hi => by
    have e1 := hQ (⟨i, hi⟩ : Fin (n+1)).castSucc (⟨i, hi⟩ : Fin (n+1)).succ.castSucc
    have e2 := hQ (⟨i, hi⟩ : Fin (n+1)).succ (⟨i, hi⟩ : Fin (n+1)).succ.castSucc
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    rw [e1, e2, E3, faceMap_castSucc_comp_eq_succ])
  have q0 : Q 0 0 = T id (fun _ => 1) := by
    have e := hQ 0 0
    rw [Fin.val_zero, Fin.val_zero, E4, faceMap_zero_comp_eq_one] at e
    exact e
  have q1 : Q (n+1) (n+2) = T id (fun _ => 0) := by
    have e := hQ (Fin.last (n+1)) (Fin.last (n+2))
    rw [Fin.val_last, Fin.val_last, E5, faceMap_last_comp_eq_zero] at e
    exact e
  rw [← q0, ← q1, ← key]
  congr 1
  · rw [Finset.sum_range]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← pow_add]
    congr 1
    split_ifs with h
    · rw [E1 i j h, faceMap_comp_succAbove_castSucc i j h, ← hQ]; simp only [Fin.val_succ, Fin.val_castSucc]
    · rw [E2 i j (by omega), E2b i j (by omega), ← hQ]; simp only [Fin.val_succ, Fin.val_castSucc]
  · rw [Finset.sum_range]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← pow_add, hQ]
end CrystallineSemistableComparison.Auxfc
