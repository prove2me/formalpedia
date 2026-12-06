-- Prove2me | solution 1 for GlobalTheory.T.contragredientThetaParams_removeBlockArrow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:14:13.556699+00:00
-- url     : https://prove2.me/submissions/4ff69d38-d627-4023-99f2-f81ff482054e

import Mathlib
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrowStatement
import Theorems.hex_a1.hex_84.Thm_GlobalTheory_RemoveBlock_blockC_above
import Theorems.hex_ed.hex_d0.Thm_GlobalTheory_RemoveBlock_blockM_above
import Theorems.hex_51.hex_67.Thm_GlobalTheory_RemoveBlock_card_parD_le
import Theorems.hex_ca.hex_d6.Thm_GlobalTheory_RemoveBlock_card_shift
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_RemoveBlock_cloud_above
import Theorems.hex_ae.hex_87.Thm_GlobalTheory_RemoveBlock_farFrom_shift
import Theorems.hex_66.hex_ce.Thm_GlobalTheory_RemoveBlock_gapOver_shift
import Theorems.hex_22.hex_d1.Thm_GlobalTheory_RemoveBlock_grid_b_lt
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_RemoveBlock_grid_blockC
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_RemoveBlock_grid_cloud
import Theorems.hex_1b.hex_f3.Thm_GlobalTheory_RemoveBlock_grid_eb
import Theorems.hex_81.hex_c5.Thm_GlobalTheory_RemoveBlock_int_parD
import Theorems.hex_19.hex_9c.Thm_GlobalTheory_RemoveBlock_isRegular_of_gapOver
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_RemoveBlock_low_above
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_RemoveBlock_low_below
import Theorems.hex_a7.hex_30.Thm_GlobalTheory_RemoveBlock_odd_rkV
import Theorems.hex_e1.hex_79.Thm_GlobalTheory_RemoveBlock_partner_true_eq
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_62.hex_69.Thm_GlobalTheory_SignedHC_GridData_mem_parD
import Theorems.hex_6e.hex_d0.Thm_GlobalTheory_SignedHC_GridData_ofHCParam_spec
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block
import Theorems.hex_53.hex_9f.Thm_GlobalTheory_SignedHC_lift_shift
import Theorems.hex_1e.hex_37.Thm_GlobalTheory_SignedHC_mem_liftPlus
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_T_isRealThetaParameterPair_thetaPartnerSignedParameter
import Theorems.hex_f5.hex_0e.Thm_P2M_GlobalTheory_RemoveBlock_mem_shift__04d318d6e506
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem farFrom_parD (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) :
    FarFrom (-((grid D τ).e (j + 1) : ℚ)) (((D.R.t : ℚ) + 3) / 2) ((grid D τ).parD i j) := by
  intro x hx
  obtain ⟨s, hs⟩ := mem_entries.1 hx
  rcases GridData.mem_parD.1 hs with ⟨h, -⟩ | ⟨l, hl1, hlm, e⟩ | ⟨l, hl1, hlj, h, -⟩ | ⟨l, hl1, hlm, h, -⟩
  · have := cloud_above D τ hj h; rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have hx' : x = -((grid D τ).b l : ℚ) := congrArg Prod.fst e
    have hlm0 : l ≤ D.R.m := hlm
    rw [hx']
    rcases le_or_gt l (j + 1) with h | h
    · have := low_above D τ hj hl1 h
      rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
    · have := low_below D τ hj (l := l) (by omega) hlm0
      rw [abs_of_neg (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have := blockM_above D τ hj hl1 hlj h; rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have := blockC_above D τ hj (by omega) hlm h
    rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
end GlobalTheory.RemoveBlock
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem gapOver_parD (D : D7) (hS : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m)
    (hj : j ≤ D.R.m) : GapOver ((grid D τ).parD i j) (2 * (bigN D : ℚ) ^ 3) := by
  have hm := D.R.two_le_m
  have hk := D.R.m_add_three_le_k
  have hN : (0 : ℚ) ≤ 2 * (bigN D : ℚ) ^ 3 := by positivity
  have hv2 : -((grid D τ).b 1 : ℚ) < (grid D τ).v 2 :=
    (grid_cloud D τ (GridData.mem_cloud.2 ⟨2, le_rfl, by show 2 ≤ D.R.k; omega, rfl⟩)).1

  have key : ∀ x ∈ (grid D τ).parD i j, ∀ y ∈ (grid D τ).parD i j, x.2 = false → y.2 = true →
      2 * (bigN D : ℚ) ^ 3 < y.1 - x.1 ∨ 2 * (bigN D : ℚ) ^ 3 < x.1 - y.1 := by
    intro x hx y hy hxs hys
    rcases GridData.mem_parD.1 hx with ⟨-, h⟩ | ⟨l, hl1, hlm, rfl⟩ | ⟨l, -, -, -, h⟩ | ⟨l, -, -, -, h⟩
    · rw [h] at hxs; exact absurd hxs (by decide)
    swap; · rw [h] at hxs; exact absurd hxs (by decide)
    swap; · rw [h] at hxs; exact absurd hxs (by decide)
    simp only [decide_eq_false_iff_not, not_or, not_le] at hxs
    obtain ⟨hlj, hev⟩ := hxs
    have hlm0 : l ≤ D.R.m := hlm
    simp only
    have hb1 : ((grid D τ).b 1 : ℚ) + 2 * (bigN D : ℚ) ^ 3 < (grid D τ).b l := grid_b_lt D τ hS le_rfl (by omega) hlm
    rcases GridData.mem_parD.1 hy with ⟨hc, -⟩ | ⟨l', hl1', hlm', rfl⟩ | ⟨l', hl1', hlj', hM, -⟩ | ⟨l', hl1', hlm', hC, -⟩
    · left; have := (grid_cloud D τ hc).1; linarith
    · simp only
      rcases lt_trichotomy l' l with h | rfl | h
      · left; have := grid_b_lt D τ hS hl1' h hlm; linarith
      · simp only [decide_eq_true_eq] at hys
        rcases hys with h | h
        · omega
        · exact absurd h hev
      · right; have := grid_b_lt D τ hS hl1 h hlm'; linarith
    · left
      have hblk := GlobalTheory.SignedHC.abs_sub_le_of_mem_block hM
      have heb := grid_eb D τ hl1' (l := l') (by omega)
      have hbl := grid_b_lt D τ hS (l := l' + 1) (l' := l) (by omega) (by omega) hlm
      have ht : ((grid D τ).t : ℚ) = D.R.t := rfl
      rw [ht, abs_le] at hblk
      linarith
    · left
      have := grid_blockC D τ (by omega) hlm' hC
      have hs : (0 : ℚ) ≤ sLen D := by positivity
      linarith
  intro x hx y hy hxy
  cases hxs : x.2 <;> cases hys : y.2
  · exact absurd (hxs.trans hys.symm) hxy
  · rcases key x hx y hy hxs hys with h | h
    · rw [abs_sub_comm]; exact h.trans_le (le_abs_self _)
    · exact h.trans_le (le_abs_self _)
  · rcases key y hy x hx hys hxs with h | h
    · exact h.trans_le (le_abs_self _)
    · rw [abs_sub_comm]; exact h.trans_le (le_abs_self _)
  · exact absurd (hxs.trans hys.symm) hxy
end GlobalTheory.RemoveBlock
end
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
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem partner_parD (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) (h h' : ℚ) :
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
end GlobalTheory.RemoveBlock
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
theorem removeBlock_pairPar : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (i j : ℕ) (τ : D.what₂.Tau), i ≤ D.R.m → ∀ hj : j < D.R.m,
    PairPar (parV D i j τ) (parV D i (j + 1) τ) (att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i j))
      (att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i (j + 1))) := by
  intro D hS i j τ hi hj
  have he : (D.hc τ).e ⟨j, hj⟩ = ((grid D τ).e (j + 1) : ℚ) :=
    (GridData.ofHCParam_spec (D.hc τ) (sLen D) (gap D) (cen D τ)).2.2 ⟨j, hj⟩
  set G := grid D τ with hG
  set δ : ℚ := if Odd (i + j) then -(1 / 2) else 0 with hδ
  set δ' : ℚ := if Odd (i + (j + 1)) then -(1 / 2) else 0 with hδ'
  have hT : att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i (j + 1)) = -(G.e (j + 1) : ℚ) + δ := by
    simp only [att, he, hδ]
    by_cases h : Odd (i + j)
    · have h' : Odd (rkV D i (j + 1)) := by rw [odd_rkV, show i + (j + 1) = i + j + 1 by ring, Nat.odd_add_one]; tauto
      simp only [h, h', if_true]; ring
    · have h' : ¬ Odd (rkV D i (j + 1)) := by rw [odd_rkV, show i + (j + 1) = i + j + 1 by ring, Nat.odd_add_one]; tauto
      simp only [h, h', if_false]; ring
  have hS' : att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i j) = -(G.e (j + 1) : ℚ) + δ' := by
    simp only [att, he, hδ']
    by_cases h : Odd (i + j)
    · have h' : Odd (rkV D i j) ↔ False := by rw [odd_rkV]; tauto
      have h'' : Odd (i + (j + 1)) ↔ False := by rw [show i + (j + 1) = i + j + 1 by ring, Nat.odd_add_one]; tauto
      simp only [h', h'', if_false]; ring
    · have h' : Odd (rkV D i j) := by rw [odd_rkV]; tauto
      have h'' : Odd (i + (j + 1)) := by rw [show i + (j + 1) = i + j + 1 by ring, Nat.odd_add_one]; tauto
      simp only [h', h'', if_true]; ring
  rw [hT, hS']
  set P := shift δ (G.parD i j) with hP
  have hpart := partner_parD D τ i j hi hj δ δ'
  have ht : 1 ≤ D.R.t := D.R.t_odd.pos
  have hN : 1800 < bigN D := by
    have h1 := hS.1
    have h2 : D.R.m ≤ D.R.m * (D.R.t + sLen D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold bigN; unfold Ranks.r at h1
    omega
  have hgap : GapOver P (2 * (bigN D : ℚ) ^ 3) := gapOver_shift (gapOver_parD D hS τ i j hi hj.le)
  have hgap' : GapOver (partner D.R.t true (-(G.e (j + 1) : ℚ) + δ) (-(G.e (j + 1) : ℚ) + δ') P)
      (2 * (bigN D : ℚ) ^ 3) := by
    rw [hP, ← hpart]; exact gapOver_shift (gapOver_parD D hS τ i (j + 1) hi hj)
  have hreg : IsRegular P := isRegular_of_gapOver (by positivity) hgap
  have hfar3 : FarFrom (-(G.e (j + 1) : ℚ) + δ) (((D.R.t : ℚ) + 3) / 2) P := farFrom_shift (farFrom_parD D τ i j hi hj)
  have hfar1 : FarFrom (-(G.e (j + 1) : ℚ) + δ) (((D.R.t : ℚ) + 1) / 2) P := fun x hx =>
    le_trans (by linarith) (hfar3 x hx)
  have hne : P.Nonempty := by
    have hv : ((grid D τ).v 2 : ℚ) ∈ (grid D τ).cloud :=
      GridData.mem_cloud.2 ⟨2, le_rfl, by have := D.R.m_add_three_le_k; show 2 ≤ D.R.k; omega, rfl⟩
    have hmem : (((grid D τ).v 2 : ℚ), true) ∈ (grid D τ).parD i j := GridData.mem_parD.2 (Or.inl ⟨hv, rfl⟩)
    exact ⟨_, mem_shift' hmem⟩
  have hcard : P.card + D.R.t ≤ bigN D := by
    rw [hP, card_shift]
    have h0 : (G.parD i j).card ≤ rkV D i j := card_parD_le D τ i j hi
    have a : (j + 1) * D.R.t ≤ D.R.m * D.R.t := Nat.mul_le_mul_right _ hj
    have b : i * sLen D ≤ D.R.m * sLen D := Nat.mul_le_mul_right _ hi
    have c : D.R.m * (D.R.t + sLen D + 1) = D.R.m * D.R.t + D.R.m * sLen D + D.R.m := by ring
    have d : (j + 1) * D.R.t = j * D.R.t + D.R.t := by ring
    show _ ≤ D.R.k + D.R.m * (D.R.t + sLen D + 1)
    unfold rkV Ranks.r at h0
    omega
  have hcos : InCoset (-(G.e (j + 1) : ℚ) + δ + ((D.R.t : ℚ) + 1) / 2) (entries P) := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_entries.1 hx
    have hy := fst_mem_entries (mem_shift.1 hs)
    obtain ⟨z, hz⟩ := int_parD D τ i j _ hy
    simp only at hz
    obtain ⟨q, hq⟩ := D.R.t_odd
    have htq : ((D.R.t : ℚ) + 1) / 2 = q + 1 := by rw [hq]; push_cast; ring
    refine ⟨z + G.e (j + 1) - (q + 1), ?_⟩
    rw [htq]; push_cast; linarith
  refine ⟨D.R.t, P, partner D.R.t true (-(G.e (j + 1) : ℚ) + δ) (-(G.e (j + 1) : ℚ) + δ') P, rfl, ?_, Or.inl ⟨?_, hfar3⟩⟩
  · rw [parV, ← hpart]
  · exact GlobalTheory.T.isRealThetaParameterPair_thetaPartnerSignedParameter D.R.t true _ _ P (bigN D) ht hne hreg hcos hfar1 hcard hN hgap hgap'
end GlobalTheory.RemoveBlock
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
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (i j : ℕ) (τ : D.what₂.Tau), i ≤ D.R.m → ∀ hj : j < D.R.m, PairPar (parV D i j τ) (parV D i (j + 1) τ) (att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i j)) (att (-(D.hc τ).e ⟨j, hj⟩) (rkV D i (j + 1))) := by
  first | exact @GlobalTheory.RemoveBlock.removeBlock_pairPar | exact GlobalTheory.RemoveBlock.removeBlock_pairPar | (intros; apply GlobalTheory.RemoveBlock.removeBlock_pairPar <;> assumption)
