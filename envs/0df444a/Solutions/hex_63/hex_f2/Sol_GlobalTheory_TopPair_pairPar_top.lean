-- Prove2me | solution 1 for GlobalTheory.TopPair.pairPar_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:45:04.396218+00:00
-- url     : https://prove2.me/submissions/07dd715d-8ee3-4ed0-854a-abda754f5b38

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_59.hex_b7.Thm_GlobalTheory_SignedHC_GridData_weightX_succ
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block
import Theorems.hex_da.hex_1b.Thm_GlobalTheory_SignedHC_plus_union
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_T_isRealThetaParameterPair_thetaPartnerSignedParameter
import Theorems.hex_e9.hex_b5.Thm_GlobalTheory_TopPair_grid_card_weightX_le
import Theorems.hex_a1.hex_31.Thm_GlobalTheory_TopPair_grid_e
import Theorems.hex_fe.hex_47.Thm_GlobalTheory_TopPair_grid_inCoset_weightX
import Theorems.hex_69.hex_f1.Thm_GlobalTheory_TopPair_grid_weightX_above
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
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
noncomputable section
open GlobalTheory GlobalTheory.TopPair
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
theorem solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (j : ℕ) (τ : D.what₂.Tau) (hj : j < D.R.m),
    PairPar (dualPar (parXp D (j + 1) τ)) (dualPar (parXp D j τ)) (-(D.hc τ).e ⟨j, hj⟩) (-(D.hc τ).e ⟨j, hj⟩) := by
  intro D hS j τ hj
  set G := grid D τ with hG
  have hj' : j + 1 ≤ D.R.m := hj
  have hce : (D.hc τ).e ⟨j, hj⟩ = ((G.e (j + 1) : ℤ) : ℚ) := by
    have := grid_e D τ (l := j + 1) (by omega) hj'
    simp only [Nat.add_sub_cancel] at this
    exact this.symm
  set c : ℚ := -(D.hc τ).e ⟨j, hj⟩ with hc
  have hblock : G.blockMPlus (j + 1) = TPar.block c (D.R.t + 1) := by
    rw [hc, hce]; rfl

  have habove : ∀ x ∈ G.weightX j, c + (D.R.t : ℚ) / 2 + 1 ≤ x := by
    intro x hx
    have htop : c + (D.R.t : ℚ) / 2 ∈ TPar.block c (D.R.t + 1) :=
      mem_block.2 ⟨0, by omega, by push_cast; ring⟩
    have hlt := grid_weightX_above D τ hj' hx (hblock ▸ htop)
    obtain ⟨z, hz⟩ := grid_inCoset_weightX D τ (j := j) x hx
    obtain ⟨u, hu⟩ := D.R.t_odd
    have ht : (D.R.t : ℚ) = 2 * u + 1 := by rw [hu]; push_cast; ring
    obtain ⟨w, hw⟩ : ∃ w : ℤ, c = w := ⟨-(G.e (j + 1)), by rw [hc, hce]; push_cast; ring⟩
    rw [hz, hw, ht] at hlt ⊢
    have : (w : ℚ) + u < z := by linarith
    have h2 : w + u < z := by exact_mod_cast this
    have h3 : ((w + u + 1 : ℤ) : ℚ) ≤ z := by exact_mod_cast Int.add_one_le_iff.2 h2
    push_cast at h3
    linarith
  have hX : parXp D j τ = G.parX j := rfl
  have hX' : parXp D (j + 1) τ = G.parX (j + 1) := rfl
  have hpart : partner (D.R.t + 1) true c c (G.parX j) = G.parX (j + 1) := by
    unfold partner
    have h1 : ((G.parX j).image fun x : ℚ × Bool => (x.1 - c + c, if x.1 < c then !x.2 else x.2)) = G.parX j := by
      rw [← image_id (s := G.parX j)]
      rw [image_image]
      refine image_congr fun x hx => ?_
      have hx1 : x.1 ∈ G.weightX j := (mem_plus.1 hx).1
      have := habove _ hx1
      have ht : (0 : ℚ) ≤ D.R.t := by positivity
      have hn : ¬ x.1 < c := by linarith
      simp [hn]
    rw [h1, GridData.parX, GridData.parX, GridData.weightX_succ, plus_union, hblock]
    rfl
  have hT : (((D.R.t + 1 : ℕ) : ℚ) + 1) / 2 = (D.R.t : ℚ) / 2 + 1 := by push_cast; ring
  have hne : (G.parX j).Nonempty := by
    refine ⟨(G.a 0, true), mem_plus.2 ⟨GridData.mem_weightX.2 (Or.inl (GridData.mem_tops.2 ⟨0, by omega, rfl⟩)), rfl⟩⟩
  have hcos : InCoset (c + (((D.R.t + 1 : ℕ) : ℚ) + 1) / 2) (entries (G.parX j)) := by
    rw [GridData.parX, entries_plus, hT]
    intro x hx
    obtain ⟨z, hz⟩ := grid_inCoset_weightX D τ (j := j) x hx
    obtain ⟨u, hu⟩ := D.R.t_odd
    have ht : (D.R.t : ℚ) = 2 * u + 1 := by rw [hu]; push_cast; ring
    obtain ⟨w, hw⟩ : ∃ w : ℤ, c = w := ⟨-(G.e (j + 1)), by rw [hc, hce]; push_cast; ring⟩
    refine ⟨z - w - u - 1, ?_⟩
    rw [hz, hw, ht]; push_cast; ring
  have hfar : FarFrom c ((((D.R.t + 1 : ℕ) : ℚ) + 1) / 2) (G.parX j) := by
    rw [hT]
    intro x hx
    rw [GridData.parX, entries_plus] at hx
    have := habove x hx
    have h0 : (0 : ℚ) ≤ D.R.t := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hcard : (G.parX j).card + (D.R.t + 1) ≤ bigN D := by
    rw [GridData.parX, ← (isRegular_plus _).card_entries, entries_plus]
    have := grid_card_weightX_le D τ j
    have e : bigN D = D.R.k + D.R.m * (D.R.t + sLen D + 1) := rfl
    have : (j + 1) * (D.R.t + 1) ≤ D.R.m * (D.R.t + 1) := Nat.mul_le_mul_right _ hj'
    rw [e]
    nlinarith
  have hN : 1800 < bigN D := by
    have h1 := hS.1
    have e : bigN D = D.R.k + D.R.m * (D.R.t + sLen D + 1) := rfl
    have : D.R.m ≤ D.R.m * (D.R.t + sLen D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold Ranks.r at h1
    omega
  have hgap : ∀ E : Finset ℚ, GapOver (plus E) (2 * (bigN D : ℚ) ^ 3) := by
    intro E x hx y hy hxy
    exact absurd ((mem_plus.1 hx).2.trans (mem_plus.1 hy).2.symm) hxy
  have key := GlobalTheory.T.isRealThetaParameterPair_thetaPartnerSignedParameter (D.R.t + 1) true c c (G.parX j) (bigN D) (by omega) hne (isRegular_plus _) hcos hfar hcard hN
    (hgap _) (by rw [hpart]; exact hgap _)
  rw [hpart] at key
  exact ⟨D.R.t + 1, parXp D (j + 1) τ, parXp D j τ, rfl, rfl, Or.inr key⟩
