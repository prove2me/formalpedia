-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.rank_alternative_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:55.702047+00:00
-- url     : https://prove2.me/submissions/8f3cba46-75bd-4ace-b3c2-bec1ab961f4b

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Theorems.hex_78.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Ne_ge
import Theorems.hex_9d.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_letters
import Theorems.hex_7c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Pf_kap_eq
import Theorems.hex_97.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_seg_step
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_64.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_numSeg_le_card
import Theorems.hex_92.hex_e5.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_segG
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : Std C0 Cde CE1 CE2 1 X) {Ckap : ℝ} (hCk : 3 ≤ Ckap) {m : ℝ} (hm : 0 ≤ m)
    (R : Fin (numSeg X.TT) → ℝ) (hR0 : ∀ j, 0 ≤ R j) (dim : ℝ)
    (hdim : dim = ∏ s ∈ X.TT, (sd X.m (X.aT s) : ℝ) * (sd X.m (X.bT s) : ℝ))
    (hseg : ∀ j, (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
      lowFac C0 CE1 CE2 X j ⌈m⌉₊ *
        ((symDim (X.m + 1) ((X.seg C0 CE1 CE2 j).A0 X.p) *
          (∏ i, sd X.m (X.bT (segPos X.TT j i)) * sd X.m (X.aT (segPos X.TT j i))) *
          sd X.m (X.bT (segNext X.TT j)) : ℕ) : ℝ) ≤ R j) :
    (1 - kappaMarginBound Ckap X.N X.k X.Q m X.N1 X.b' X.Y (X.E0 C0 CE1 CE2) X.a (X.La C0)) * dim ≤
      gaussianNumber (X.p ^ X.n') (X.m + 1) * ∏ j, R j := by
  rw [kap_eq]
  have hdim0 : 0 ≤ dim := by rw [hdim]; positivity
  have hq2 : 2 ≤ X.p ^ X.n' := by
    have h1 : 1 < X.p ^ X.n' := Nat.one_lt_pow (by have := h.n2; omega) (by have := h.p5; omega)
    omega
  have hNe := Ne_ge (X.p ^ X.n') X.m hq2
  have hNe0 : 0 ≤ gaussianNumber (X.p ^ X.n') (X.m + 1) := le_trans (by positivity) hNe
  have hP0 : 0 ≤ ∏ j, R j := Finset.prod_nonneg fun j _ => hR0 j
  have hN2 := h.N2
  have hB0 : 0 ≤ brk C0 CE1 CE2 X m := by
    have hk0 : 0 ≤ X.k := by have := h.k5; linarith
    have hQ0 : 0 ≤ X.Q := by have := h.Q1; linarith
    have hb := h.bpos.le
    have hY0 : 0 ≤ X.Y := by have := h.Y1; linarith
    have hE := h.E0nn
    unfold brk
    positivity
  by_cases hk1 : 1 ≤ Ckap * X.N * brk C0 CE1 CE2 X m
  · have h1 : (1 - Ckap * X.N * brk C0 CE1 CE2 X m) * dim ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hdim0
    have h2 : 0 ≤ gaussianNumber (X.p ^ X.n') (X.m + 1) * ∏ j, R j := mul_nonneg hNe0 hP0
    linarith
  · have hk1' := not_le.mp hk1
    have hNB : 3 * X.N * brk C0 CE1 CE2 X m ≤ Ckap * X.N * brk C0 CE1 CE2 X m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCk (by linarith)) hB0
    have hB : brk C0 CE1 CE2 X m < 1 / 6 := by
      have h1 : 2 * brk C0 CE1 CE2 X m ≤ X.N * brk C0 CE1 CE2 X m := mul_le_mul_of_nonneg_right hN2 hB0
      have e : 3 * X.N * brk C0 CE1 CE2 X m = 3 * (X.N * brk C0 CE1 CE2 X m) := by ring
      linarith
    have hprod := Finset.prod_le_prod (s := Finset.univ)
      (f := fun j : Fin (numSeg X.TT) => (1 - 3 * brk C0 CE1 CE2 X m) * ((sd X.m (X.aT (segStart X.TT j)) : ℝ) *
        ((∏ i, (sd X.m (X.bT (segPos X.TT j i)) : ℝ) * (sd X.m (X.aT (segPos X.TT j i)) : ℝ)) *
          (sd X.m (X.bT (segNext X.TT j)) : ℝ))))
      (g := fun j => ((X.p ^ segG X.TT j : ℕ) : ℝ) ^ X.m * R j)
      (fun j _ => mul_nonneg (by linarith) (by positivity)) (fun j _ => seg_step h hm hB j (R j) (hseg j))
    have hpl := prod_letters X.TT h.seg2 (fun s => (sd X.m (X.aT s) : ℝ)) (fun s => (sd X.m (X.bT s) : ℝ))
    beta_reduce at hpl
    have hQ : ∏ j, ((X.p ^ segG X.TT j : ℕ) : ℝ) ^ X.m = ((X.p ^ X.n' : ℕ) : ℝ) ^ X.m := by
      rw [Finset.prod_pow, ← Nat.cast_prod, Finset.prod_pow_eq_pow_sum, sum_segG X.TT h.seg2]
    have eL : ∏ j : Fin (numSeg X.TT), (1 - 3 * brk C0 CE1 CE2 X m) * ((sd X.m (X.aT (segStart X.TT j)) : ℝ) *
        ((∏ i, (sd X.m (X.bT (segPos X.TT j i)) : ℝ) * (sd X.m (X.aT (segPos X.TT j i)) : ℝ)) *
          (sd X.m (X.bT (segNext X.TT j)) : ℝ))) = (1 - 3 * brk C0 CE1 CE2 X m) ^ numSeg X.TT * dim := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hpl, ← hdim, Finset.card_univ, Fintype.card_fin]
    have eR : ∏ j, ((X.p ^ segG X.TT j : ℕ) : ℝ) ^ X.m * R j = ((X.p ^ X.n' : ℕ) : ℝ) ^ X.m * ∏ j, R j := by
      rw [Finset.prod_mul_distrib, hQ]
    have hprod' : (1 - 3 * brk C0 CE1 CE2 X m) ^ numSeg X.TT * dim ≤ ((X.p ^ X.n' : ℕ) : ℝ) ^ X.m * ∏ j, R j := by
      rw [← eL, ← eR]
      exact hprod
    have hbern := one_add_mul_le_pow (a := -(3 * brk C0 CE1 CE2 X m)) (by linarith) (numSeg X.TT)
    have hnN : (numSeg X.TT : ℝ) ≤ X.N := by
      unfold Loc.N
      exact_mod_cast numSeg_le_card X.TT
    have h1 : (numSeg X.TT : ℝ) * brk C0 CE1 CE2 X m ≤ X.N * brk C0 CE1 CE2 X m :=
      mul_le_mul_of_nonneg_right hnN hB0
    have h2 : 1 - Ckap * X.N * brk C0 CE1 CE2 X m ≤ (1 - 3 * brk C0 CE1 CE2 X m) ^ numSeg X.TT := by
      have e : (1 + -(3 * brk C0 CE1 CE2 X m)) = 1 - 3 * brk C0 CE1 CE2 X m := by ring
      rw [e] at hbern
      have e2 : 3 * X.N * brk C0 CE1 CE2 X m = 3 * (X.N * brk C0 CE1 CE2 X m) := by ring
      linarith
    calc (1 - Ckap * X.N * brk C0 CE1 CE2 X m) * dim
        ≤ (1 - 3 * brk C0 CE1 CE2 X m) ^ numSeg X.TT * dim := mul_le_mul_of_nonneg_right h2 hdim0
      _ ≤ ((X.p ^ X.n' : ℕ) : ℝ) ^ X.m * ∏ j, R j := hprod'
      _ ≤ gaussianNumber (X.p ^ X.n') (X.m + 1) * ∏ j, R j := mul_le_mul_of_nonneg_right hNe hP0
end Formalism.MainNotions.ColumnSystems.Pf
