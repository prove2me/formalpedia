-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsReps.sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:00.815548+00:00
-- url     : https://prove2.me/submissions/ca33f0ba-463f-4248-b5c5-5f0ff8292f73

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_66.hex_e5.Thm_GlobalTheory_OddFrame_slash_neg_of_odd
import Theorems.hex_e2.hex_87.Thm_GlobalTheory_OddFrame_IsMF_slash_mul
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsReps
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {s : Fin r → SL(2, ℤ)} (hs : IsReps Γ s)
    {ι : Type*} [Fintype ι] {w : ι → ℤ} {F : ι → ℍ → ℂ} (hF : ∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j))
    (c : ι → ℂ) (τ : ℍ) (h : ∀ i, ∑ j, c j * (F j ∣[w j] s i) τ = 0) (x : SL(2, ℤ)) :
    ∑ j, c j * (F j ∣[w j] x) τ = 0 := by
  obtain ⟨i, γ, hγ, hx | hx⟩ := hs.1 x
  · have e : ∀ j, (F j ∣[w j] x) τ = (F j ∣[w j] s i) τ := fun j => by
      rw [hx, (hF j).2.slash_mul hγ]
    simp only [e]
    exact h i
  · have e : ∀ j, (F j ∣[w j] x) τ = -(F j ∣[w j] s i) τ := fun j => by
      rw [hx, slash_neg_of_odd (hF j).1, (hF j).2.slash_mul hγ]
      rfl
    simp only [e, mul_neg, Finset.sum_neg_distrib, h i, neg_zero]
end IsReps
end GlobalTheory.OddFrame
