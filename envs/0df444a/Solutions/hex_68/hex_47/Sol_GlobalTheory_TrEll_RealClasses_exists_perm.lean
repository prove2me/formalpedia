-- Prove2me | solution 1 for GlobalTheory.TrEll.RealClasses.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:40:00.564587+00:00
-- url     : https://prove2.me/submissions/23f87a5d-a63c-4ccb-a470-19c0a91a0912

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
import Theorems.hex_f9.hex_ea.Thm_GlobalTheory_TrEll_RealClasses_card_pos_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealClasses
variable {r : ℕ}
theorem solution (ε : Fin r → Bool) (x : Fin r → ℝ) (hx : ∀ i, x i ≠ 0) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Formalism.REAL.Jm ε * N = Matrix.diagonal fun i => (x i : ℂ)) :
    ∃ y : Equiv.Perm (Fin r), ε ∘ y = fun i => decide (0 < x i) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, s = fun i => if ε i then 1 else -1 := ⟨_, rfl⟩
  have hsε : ∀ j, 0 < s j ↔ ε j = true := by
    intro j; cases hj : ε j <;> simp [hs, hj]
  have hs0 : ∀ j, s j ≠ 0 := by
    intro j; cases hj : ε j <;> simp [hs, hj]
  have hJ : Formalism.REAL.Jm ε = Matrix.diagonal (fun i => (s i : ℂ)) := by
    unfold Formalism.REAL.Jm
    congr 1
    funext i
    cases hi : ε i <;> simp [hs, hi]
  rw [hJ] at h
  have hneg : Nᴴ * Matrix.diagonal (fun i => ((-s i : ℝ) : ℂ)) * N = Matrix.diagonal fun i => ((-x i : ℝ) : ℂ) := by
    have hd : ∀ v : Fin r → ℝ, Matrix.diagonal (fun i => ((-v i : ℝ) : ℂ)) = -Matrix.diagonal (fun i => (v i : ℂ)) := by
      intro v; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    rw [hd, hd, Matrix.mul_neg, Matrix.neg_mul, h]
  have c1 := card_pos_le s x N h
  have c2 := card_pos_le (fun i => -s i) (fun i => -x i) N hneg
  have compl : ∀ v : Fin r → ℝ, (∀ i, v i ≠ 0) →
      Fintype.card {i // 0 < -v i} = r - Fintype.card {i // 0 < v i} := by
    intro v hv
    have hc := Fintype.card_subtype_compl (fun i => 0 < v i)
    simp only [Fintype.card_fin] at hc
    rw [← hc]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h1 h2 => by linarith [neg_pos.1 h1], fun h1 => neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) (hv i))⟩)
  rw [compl s hs0, compl x hx] at c2
  have b1 := Fintype.card_subtype_le (fun i => 0 < s i)
  have b2 := Fintype.card_subtype_le (fun i => 0 < x i)
  simp only [Fintype.card_fin] at b1 b2
  have hAB : Fintype.card {i // 0 < x i} = Fintype.card {i // 0 < s i} := by omega
  have e1 : {i // 0 < x i} ≃ {j // 0 < s j} := Fintype.equivOfCardEq hAB
  have e2 : {i // ¬ 0 < x i} ≃ {j // ¬ 0 < s j} := by
    apply Fintype.equivOfCardEq
    clear c1 c2 compl b1 b2 hneg h hJ hs0 hsε hs e1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    exact congrArg _ hAB
  clear c1 c2 compl b1 b2 hneg h hJ hs0 hs hAB
  refine ⟨Equiv.subtypeCongr e1 e2, funext fun i => ?_⟩
  show ε (Equiv.subtypeCongr e1 e2 i) = decide (0 < x i)
  by_cases h0 : 0 < x i
  · have hy : Equiv.subtypeCongr e1 e2 i = (e1 ⟨i, h0⟩ : Fin r) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j => 0 < x j) (a := i) h0]
      rfl
    rw [hy, decide_eq_true h0]
    simpa [hsε] using (e1 ⟨i, h0⟩).2
  · have hy : Equiv.subtypeCongr e1 e2 i = (e2 ⟨i, h0⟩ : Fin r) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j => 0 < x j) (a := i) h0]
      rfl
    rw [hy, decide_eq_false h0]
    simpa [hsε] using (e2 ⟨i, h0⟩).2
