-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.partner_parD
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:28:17.090075+00:00
-- url     : https://prove2.me/submissions/4fe1d037-8b15-4d8b-85ae-7fd678c39cae

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_a1.hex_84.Thm_GlobalTheory_RemoveBlock_blockC_above
import Theorems.hex_ed.hex_d0.Thm_GlobalTheory_RemoveBlock_blockM_above
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_RemoveBlock_cloud_above
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_RemoveBlock_low_above
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_RemoveBlock_low_below
import Theorems.hex_e1.hex_79.Thm_GlobalTheory_RemoveBlock_partner_true_eq
import Theorems.hex_62.hex_69.Thm_GlobalTheory_SignedHC_GridData_mem_parD
import Theorems.hex_53.hex_9f.Thm_GlobalTheory_SignedHC_lift_shift
import Theorems.hex_1e.hex_37.Thm_GlobalTheory_SignedHC_mem_liftPlus
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem parD_succ (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) :
    (grid D τ).parD i (j + 1) = liftPlus (-((grid D τ).e (j + 1) : ℚ)) D.R.t ((grid D τ).parD i j) := by
  have ht0 : (0 : ℚ) ≤ D.R.t := by positivity
  ext ⟨a, s⟩
  rw [mem_liftPlus, GridData.mem_parD, GridData.mem_parD, GridData.mem_parD]
  try simp only
  constructor
  · rintro (⟨h, rfl⟩ | ⟨l, hl1, hlm, he⟩ | ⟨l, hl1, hlj, h, rfl⟩ | ⟨l, hl1, hlm, h, rfl⟩)
    · exact Or.inl ⟨by linarith [cloud_above D τ hj h], Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
      have hlm0 : l ≤ D.R.m := hlm
      rcases le_or_gt l (j + 1) with h | h
      · refine Or.inl ⟨by linarith [low_above D τ hj hl1 h], Or.inr (Or.inl ⟨l, hl1, hlm, ?_⟩)⟩
        simp only [Prod.mk.injEq, true_and]
        simp [h, show l ≤ j + 1 + 1 by omega]
      · refine Or.inr (Or.inl ⟨by linarith [low_below D τ hj (l := l) (by omega) hlm0], Or.inr (Or.inl ⟨l, hl1, hlm, ?_⟩)⟩)
        simp only [Prod.mk.injEq, true_and]
        have e1 : l - j - 1 = (l - (j + 1) - 1) + 1 := by omega
        simp only [e1, Nat.even_add_one]
        by_cases hl : l ≤ j + 1 + 1
        · have e2 : l - (j + 1) - 1 = 0 := by omega
          simp [hl, e2, show ¬ l ≤ j + 1 by omega]
        · simp [hl, show ¬ l ≤ j + 1 by omega, ← Nat.not_even_iff_odd]
    · rcases (Nat.lt_or_eq_of_le hlj) with h' | h'
      · exact Or.inl ⟨by linarith [blockM_above D τ hj hl1 (by omega) h], Or.inr (Or.inr (Or.inl ⟨l, hl1, by omega, h, rfl⟩))⟩
      · subst h'; exact Or.inr (Or.inr ⟨h, rfl⟩)
    · exact Or.inl ⟨by linarith [blockC_above D τ hj (by omega) hlm h], Or.inr (Or.inr (Or.inr ⟨l, hl1, hlm, h, rfl⟩))⟩
  · rintro (⟨hc, h⟩ | ⟨hc, h⟩ | ⟨h, rfl⟩)
    · rcases h with ⟨h, rfl⟩ | ⟨l, hl1, hlm, he⟩ | ⟨l, hl1, hlj, h, rfl⟩ | ⟨l, hl1, hlm, h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
        have hlm0 : l ≤ D.R.m := hlm
        have h : l ≤ j + 1 := by
          by_contra h
          have := low_below D τ hj (l := l) (by omega) hlm0
          linarith
        refine Or.inr (Or.inl ⟨l, hl1, hlm, ?_⟩)
        simp only [Prod.mk.injEq, true_and]
        simp [h, show l ≤ j + 1 + 1 by omega]
      · exact Or.inr (Or.inr (Or.inl ⟨l, hl1, by omega, h, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨l, hl1, hlm, h, rfl⟩))
    · rcases h with ⟨h, -⟩ | ⟨l, hl1, hlm, he⟩ | ⟨l, hl1, hlj, h, -⟩ | ⟨l, hl1, hlm, h, -⟩
      · linarith [cloud_above D τ hj h]
      · simp only [Prod.mk.injEq] at he
        obtain ⟨ha, hs⟩ := he
        subst ha
        have hlm0 : l ≤ D.R.m := hlm
        have h : ¬ l ≤ j + 1 := by
          intro h
          have := low_above D τ hj hl1 h
          linarith
        refine Or.inr (Or.inl ⟨l, hl1, hlm, ?_⟩)
        simp only [Prod.mk.injEq, true_and]
        have hs' : s = !decide (l ≤ j + 1 ∨ Even (l - j - 1)) := by rw [← hs, Bool.not_not]
        rw [hs']
        have e1 : l - j - 1 = (l - (j + 1) - 1) + 1 := by omega
        simp only [e1, Nat.even_add_one]
        by_cases hl : l ≤ j + 1 + 1
        · have e2 : l - (j + 1) - 1 = 0 := by omega
          simp [hl, e2, h]
        · simp [hl, h, ← Nat.not_even_iff_odd]
      · linarith [blockM_above D τ hj hl1 hlj h]
      · linarith [blockC_above D τ hj (by omega) hlm h]
    · exact Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, le_rfl, h, rfl⟩))
end GlobalTheory.RemoveBlock
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem solution (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) (h h' : ℚ) :
    shift h' ((grid D τ).parD i (j + 1)) =
      partner D.R.t true (-((grid D τ).e (j + 1) : ℚ) + h) (-((grid D τ).e (j + 1) : ℚ) + h')
        (shift h ((grid D τ).parD i j)) := by
  have hl : liftPlus (-((grid D τ).e (j + 1) : ℚ) + h) D.R.t (shift h ((grid D τ).parD i j)) =
      shift h (liftPlus (-((grid D τ).e (j + 1) : ℚ)) D.R.t ((grid D τ).parD i j)) :=
    lift_shift .pos _ h D.R.t _
  have hss : ∀ (a b : ℚ) (S : SPar), shift a (shift b S) = shift (b + a) S := by
    intro a b S; ext x; simp only [mem_shift]; ring_nf
  rw [partner_true_eq, hl, parD_succ D τ i j hi hj, hss]
  congr 1; ring
