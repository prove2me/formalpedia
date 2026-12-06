-- Prove2me | solution 1 for GlobalTheory.T.contragredientThetaParams_columnArrows
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:29:09.552382+00:00
-- url     : https://prove2.me/submissions/21ada95c-7497-4a41-9d74-5ef591cabb1b

import Mathlib
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrowsStatement
import Theorems.hex_28.hex_ed.Thm_GlobalTheory_Grid_grid_nearMid
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_Grid_isLeast_gap
import Theorems.hex_43.hex_01.Thm_GlobalTheory_ParPairArrows_a_add_le
import Theorems.hex_c2.hex_24.Thm_GlobalTheory_ParPairArrows_a_le_of_le
import Theorems.hex_13.hex_93.Thm_GlobalTheory_ParPairArrows_card_parPi
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_ParPairArrows_cen_bounds
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_ParPairArrows_far_parPi
import Theorems.hex_89.hex_4e.Thm_GlobalTheory_ParPairArrows_gap_parPi
import Theorems.hex_e3.hex_72.Thm_GlobalTheory_ParPairArrows_inCoset_parPi
import Theorems.hex_65.hex_86.Thm_GlobalTheory_ParPairArrows_low_bound
import Theorems.hex_f1.hex_d9.Thm_GlobalTheory_ParPairArrows_sign_step
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
import Theorems.hex_01.hex_d5.Thm_GlobalTheory_SignedHC_mem_flip
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_T_isRealThetaParameterPair_thetaPartnerSignedParameter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
section
variable (G : GridData)
theorem partner_parPi (hN : G.NearMid) (hs : 1 ≤ G.s) (hγ : (G.s : ℚ) + 4 ≤ G.ga) {i : ℕ} (hi : i < G.m) :
    partner (G.s - 1) false (G.cen (G.m - i) : ℚ) (G.cen (G.m - i) : ℚ) (G.parPi i) = flip (G.parPi (i + 1)) := by
  obtain ⟨hc1, hc2⟩ := cen_bounds G hN hi
  have hlow : ∀ x, (x ∈ G.cloudHalf ∨ ∃ l, G.m - i + 1 ≤ l ∧ l ≤ G.m ∧ x ∈ G.blockC' l) →
      x < (G.cen (G.m - i) : ℚ) := fun x hx => by
    have := low_bound G hN hs hi.le hx; linarith
  have habove : ∀ l, l < G.m - i → (G.cen (G.m - i) : ℚ) < G.a l := fun l hl => by
    have := a_add_le G (show l + 1 ≤ G.m - i by omega); linarith
  have hbelow : ∀ l, G.m - i ≤ l → G.a l < (G.cen (G.m - i) : ℚ) := fun l hl => by
    have := a_le_of_le G hl; linarith
  ext ⟨q, b⟩
  simp only [partner, mem_union, mem_image, mem_flip, sub_add_cancel, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨y, yb⟩, hy, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
    · rw [GridData.mem_parPi]
      rcases GridData.mem_parPi.1 hy with ⟨l, hl, he⟩ | ⟨hq, hyb⟩ | ⟨l, h1, h2, hq, hyb⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        left
        refine ⟨l, hl, ?_⟩
        by_cases hlt : l < G.m - i
        · rw [if_neg (not_lt.2 (habove l hlt).le)]
          simp only [Prod.mk.injEq, true_and]
          exact sign_step hlt
        · rw [if_pos (hbelow l (by omega))]
          simp only [Prod.mk.injEq, true_and, Bool.not_not]
          have h1 : G.m - i ≤ l := by omega
          have h2 : G.m - (i + 1) ≤ l := by omega
          simp [h1, h2]
      · simp only at hq hyb
        subst hyb
        rw [if_pos (hlow y (Or.inl hq))]
        exact Or.inr (Or.inl ⟨hq, rfl⟩)
      · simp only at hq hyb
        subst hyb
        rw [if_pos (hlow y (Or.inr ⟨l, h1, h2, hq⟩))]
        exact Or.inr (Or.inr ⟨l, by omega, h2, hq, rfl⟩)
    · exact GridData.mem_parPi.2 (Or.inr (Or.inr ⟨G.m - i, by omega, by omega, hz, rfl⟩))
  · intro h
    rcases GridData.mem_parPi.1 h with ⟨l, hl, he⟩ | ⟨hq, hb⟩ | ⟨l, h1, h2, hq, hb⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hb⟩ := he
      left
      by_cases hlt : l < G.m - i
      · refine ⟨(G.a l, decide (G.m - i ≤ l ∨ Even (G.m - i - l))),
          GridData.mem_parPi.2 (Or.inl ⟨l, hl, rfl⟩), rfl, ?_⟩
        rw [if_neg (not_lt.2 (habove l hlt).le)]
        rw [← sign_step hlt] at hb
        exact (Bool.not_inj hb).symm
      · have h1 : G.m - i ≤ l := by omega
        have h2 : G.m - (i + 1) ≤ l := by omega
        refine ⟨(G.a l, true), GridData.mem_parPi.2 (Or.inl ⟨l, hl, by simp [h1]⟩), rfl, ?_⟩
        rw [if_pos (hbelow l h1)]
        simp [h2] at hb
        simp [hb]
    · simp only at hq hb
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
      subst hb
      exact Or.inl ⟨(q, true), GridData.mem_parPi.2 (Or.inr (Or.inl ⟨hq, rfl⟩)), rfl,
        by rw [if_pos (hlow q (Or.inl hq))]; rfl⟩
    · simp only at hq hb
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
      subst hb
      by_cases hl : l = G.m - i
      · subst hl
        exact Or.inr ⟨q, hq, rfl, rfl⟩
      · exact Or.inl ⟨(q, true), GridData.mem_parPi.2 (Or.inr (Or.inr ⟨l, by omega, h2, hq, rfl⟩)), rfl,
          by rw [if_pos (hlow q (Or.inr ⟨l, by omega, h2, hq⟩))]; rfl⟩
end
end GlobalTheory.ParPairArrows
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
theorem parPi_pairPar : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (i : ℕ) (τ : D.what₂.Tau), i < D.R.m →
    PairPar (dualPar (GlobalTheory.SignedHC.flip (parP D (i + 1) τ))) (dualPar (parP D i τ)) (cen D τ (D.R.m - i))
      (cen D τ (D.R.m - i)) ∧
    PairPar (dualPar (parP D i τ)) (dualPar (GlobalTheory.SignedHC.flip (parP D (i + 1) τ))) (cen D τ (D.R.m - i))
      (cen D τ (D.R.m - i)) := by
  intro D hS i τ hi
  have hN : (grid D τ).NearMid := grid_nearMid D τ
  have hγ := (isLeast_gap D).1.2.1
  have hr := hS.1
  have hsl : sLen D = D.R.r + 6 := rfl
  have hrk : D.R.r = D.R.k + D.R.m - 1 := rfl
  obtain ⟨a, ha⟩ := D.R.k_even
  obtain ⟨b, hb⟩ := D.R.m_even
  have hkm := D.R.m_add_three_le_k
  have hs1 : 1 ≤ (grid D τ).s := show 1 ≤ sLen D by omega
  have hq : (grid D τ).s = 2 * (a + b + 2) + 1 := show sLen D = _ by rw [hsl, hrk]; omega
  have hmN : D.R.m ≤ D.R.m * (D.R.t + sLen D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hN1 : 1800 < bigN D := by unfold bigN; omega
  have hN3 : 1 ≤ bigN D ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hγq : ((grid D τ).s : ℚ) + 4 ≤ (grid D τ).ga := by
    show (sLen D : ℚ) + 4 ≤ (gap D : ℚ)
    exact_mod_cast (by omega : sLen D + 4 ≤ gap D)
  have hγ2 : 2 * (bigN D : ℚ) ^ 3 < (grid D τ).ga := by
    show 2 * (bigN D : ℚ) ^ 3 < (gap D : ℚ)
    exact_mod_cast (by omega : 2 * bigN D ^ 3 < gap D)
  have hsγ : ((grid D τ).s : ℚ) ≤ (grid D τ).ga := by linarith
  have hs0 : (0 : ℚ) ≤ (grid D τ).s := by positivity
  have hcastT : ((sLen D - 1 : ℕ) : ℚ) = (sLen D : ℚ) - 1 := by rw [Nat.cast_sub (show 1 ≤ sLen D by omega)]; simp
  have hsq : ((grid D τ).s : ℚ) = (sLen D : ℚ) := rfl
  have hpart : partner (sLen D - 1) false (cen D τ (D.R.m - i) : ℚ) (cen D τ (D.R.m - i) : ℚ) (parP D i τ) =
      flip (parP D (i + 1) τ) := partner_parPi (grid D τ) hN hs1 hγq hi
  have hgap : ∀ j, j ≤ D.R.m → GapOver (parP D j τ) (2 * (bigN D : ℚ) ^ 3) := fun j hj x hx y hy hne =>
    lt_of_lt_of_le hγ2 (gap_parPi (grid D τ) hN hs1 hsγ hj x hx y hy hne)
  have hfar : FarFrom (cen D τ (D.R.m - i) : ℚ) (((sLen D : ℚ) + 2) / 2) (parP D i τ) :=
    far_parPi (grid D τ) hN hs1 hγq hi
  have hth : ThetaPar (sLen D - 1) (parP D i τ) (flip (parP D (i + 1) τ)) (cen D τ (D.R.m - i))
      (cen D τ (D.R.m - i)) := by
    have h := GlobalTheory.T.isRealThetaParameterPair_thetaPartnerSignedParameter (sLen D - 1) false (cen D τ (D.R.m - i) : ℚ) (cen D τ (D.R.m - i) : ℚ) (parP D i τ) (bigN D)
      (by omega) ⟨_, GridData.mem_parPi.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩)⟩
      (by
        intro x hx y hy e
        by_contra hne
        have := gap_parPi (grid D τ) hN hs1 hsγ hi.le x hx y hy hne
        rw [e, sub_self, abs_zero] at this
        linarith)
      (inCoset_parPi (grid D τ) hq (cen D τ (D.R.m - i)) i)
      (fun x hx => by
        have := hfar x hx
        rw [hcastT]; linarith)
      (by
        have hc := card_parPi (grid D τ) i
        have h1 : (i + 1) * (sLen D - 1) ≤ D.R.m * (sLen D - 1) := Nat.mul_le_mul_right _ hi
        have h2 : (i + 1) * (sLen D - 1) = i * (sLen D - 1) + (sLen D - 1) := Nat.succ_mul _ _
        have h3 : D.R.m * (sLen D - 1) + D.R.m ≤ D.R.m * (D.R.t + sLen D + 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        show ((grid D τ).parPi i).card + (sLen D - 1) ≤ D.R.k + D.R.m * (D.R.t + sLen D + 1)
        change _ ≤ (D.R.m + 1) + (D.R.k - 1) + i * (sLen D - 1) at hc
        omega)
      (by omega) (hgap i hi.le)
      (by
        rw [hpart]
        intro x hx y hy hne
        rw [mem_flip] at hx hy
        exact hgap (i + 1) hi (x.1, !x.2) hx (y.1, !y.2) hy fun h => hne (Bool.not_inj h))
    rwa [hpart] at h
  refine ⟨⟨sLen D - 1, flip (parP D (i + 1) τ), parP D i τ, rfl, rfl, Or.inr hth⟩,
    ⟨sLen D - 1, parP D i τ, flip (parP D (i + 1) τ), rfl, rfl, Or.inl ⟨hth, fun x hx => ?_⟩⟩⟩
  have := hfar x hx
  rw [hcastT]; linarith
end GlobalTheory.ParPairArrows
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
theorem solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (i : ℕ) (τ : D.what₂.Tau), i < D.R.m → PairPar (dualPar (GlobalTheory.SignedHC.flip (parP D (i + 1) τ))) (dualPar (parP D i τ)) (cen D τ (D.R.m - i)) (cen D τ (D.R.m - i)) ∧ PairPar (dualPar (parP D i τ)) (dualPar (GlobalTheory.SignedHC.flip (parP D (i + 1) τ))) (cen D τ (D.R.m - i)) (cen D τ (D.R.m - i)) := by
  first | exact @GlobalTheory.ParPairArrows.parPi_pairPar | exact GlobalTheory.ParPairArrows.parPi_pairPar | (intros; apply GlobalTheory.ParPairArrows.parPi_pairPar <;> assumption)
