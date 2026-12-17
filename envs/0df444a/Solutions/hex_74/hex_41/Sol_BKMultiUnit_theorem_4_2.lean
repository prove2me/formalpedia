-- Prove2me | solution 1 for BKMultiUnit.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:46.072487+00:00
-- url     : https://prove2.me/submissions/69a76cd7-97db-4ae7-a6b4-de1b2b332aac

import Theorems.hex_1f.hex_cd.Thm_BKMultiUnit_large_market_feasibility
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_a1.hex_db.Def_BKMultiUnit_ccSLSupply
import Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL
import Definitions.hex_ec.hex_01.Def_BKMultiUnit_HasAsymptoticCC

open BKMultiUnit Set Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def targetRate (l α Γ β : ℝ) : ℝ :=
  let σ := β*α
  let p := if l=0 then 1/Real.exp 1 else (1-l)^(1/l)
  let B := if l=0 then 1/Real.exp 1 else l*(1-l)^((1-l)/l)
  if p ≤ α then max (σ*(if l=0 then Real.exp (B*(Γ/σ)) else (1+B*(Γ/σ))^(1/l))-1) 0 else 0

private lemma nonneg_rate (l α Γ β : ℝ) : 0 ≤ targetRate l α Γ β := by
  unfold targetRate; dsimp only; split_ifs <;> simp

private lemma from_tests (P : ℕ → ℕ → Prop) (L : ℝ) (hL : 0 ≤ L)
    (hu : ∀ x, L < x → ∀ᶠ n : ℕ in atTop, P n ⌈x*n⌉₊)
    (hl : ∀ x, 0 ≤ x → x < L → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ x*n → ¬P n k) :
    HasAsymptoticCC (fun n => ⨅ (k : ℕ) (_ : P n k), (k:ℕ∞)) L := by
  let C (n : ℕ) : ℕ∞ := ⨅ (k : ℕ) (_ : P n k), (k:ℕ∞)
  have hup (x : ℝ) (hx : L < x) : ∀ᶠ n : ℕ in atTop, C n ≤ (⌈x*n⌉₊:ℕ∞) :=
    (hu x hx).mono fun n hn => iInf₂_le _ hn
  have hfin := (hup (L+1) (by linarith)).mono (fun n hn => ne_top_of_le_ne_top (by simp) hn)
  refine ⟨hfin,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro y hy
    by_cases hy0 : y < 0
    · exact Eventually.of_forall fun n => hy0.trans_le (by positivity)
    obtain ⟨x,hyx,hxL⟩ := exists_between hy
    filter_upwards [hl x ((le_of_not_gt hy0).trans hyx.le) hxL,hfin,eventually_gt_atTop (0:ℕ)] with n hn hf hn0
    have H : (⌈x*n⌉₊:ℕ∞) ≤ C n := le_iInf fun k => le_iInf fun hk => by
      have hkn : x*n < (k:ℝ) := lt_of_not_ge fun h => hn k h hk
      exact_mod_cast Nat.ceil_le.mpr hkn.le
    rw [← ENat.natCast_toNat hf] at H
    have hr : (⌈x*n⌉₊:ℝ) ≤ (C n).toNat := by exact_mod_cast H
    change y < ((C n).toNat:ℝ)/n
    apply (lt_div_iff₀ (by positivity)).mpr
    exact (mul_lt_mul_of_pos_right hyx (by positivity : (0:ℝ)<n)).trans_le ((Nat.le_ceil _).trans hr)
  · intro y hy
    obtain ⟨x,hLx,hxy⟩ := exists_between hy
    have hlim : Tendsto (fun n : ℕ => (⌈x*n⌉₊:ℝ)/n) atTop (𝓝 x) :=
      (tendsto_nat_ceil_mul_div_atTop (hL.trans hLx.le)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hup x hLx,hlim.eventually_lt_const hxy] with n h hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast ENat.toNat_le_of_le_natCast h) (Nat.cast_nonneg n)) hn

private lemma market_le_n {α : ℝ} (hα : α ≤ 1) (n : ℕ) : ⌈α*n⌉₊ ≤ n :=
  Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])

private lemma ordinary (l α Γ : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1) (hΓ : Γ ∈ Ioo (0:ℝ) 1) :
    HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α*n⌉₊ n (lambdaRegClass l) Γ) (targetRate l α Γ 1) := by
  obtain ⟨hu,hd⟩ := large_market_feasibility l α Γ 1 hl hα hΓ ⟨hΓ.2.le,le_rfl⟩
  apply from_tests _ _ (nonneg_rate ..)
  · intro x hx
    simpa using hu x hx
  · intro x hx hxL
    obtain ⟨μ,hμ,h⟩ := hd x hx hxL
    filter_upwards [h] with n hn
    intro k hk htest
    exact hn _ _ _ (Nat.le_ceil _) (market_le_n hα.2 _) (by simpa using Nat.le_ceil (α*n)) (market_le_n hα.2 _) hk (htest μ hμ)

theorem solution (α Γ : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
        (max (α * (lam * Γ / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
          if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0)) ∧
    HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
        (max (α * Real.exp (Γ / (Real.exp 1 * α)) - 1) 0 *
          if 1 / Real.exp 1 ≤ α then 1 else 0) ∧
    HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass 1) Γ)
        (max (Γ + α - 1) 0) := by
  have general (l : ℝ) (hl : l ∈ Ioc (0:ℝ) 1) := ordinary l α Γ ⟨hl.1.le,hl.2⟩ hα hΓ
  constructor
  · intro l hl
    convert general l hl using 1
    unfold targetRate
    simp only [if_neg hl.1.ne',one_mul]
    split_ifs <;> simp <;> congr 3 <;> ring
  constructor
  · convert ordinary 0 α Γ ⟨le_rfl,zero_le_one⟩ hα hΓ using 1
    unfold targetRate
    simp only [if_true,one_mul]
    split_ifs <;> simp <;> congr 3 <;> ring
  · convert general 1 ⟨zero_lt_one,le_rfl⟩ using 1
    have hα0 := hα.1
    norm_num [targetRate,hα0.le]
    congr 1; field_simp; ring
