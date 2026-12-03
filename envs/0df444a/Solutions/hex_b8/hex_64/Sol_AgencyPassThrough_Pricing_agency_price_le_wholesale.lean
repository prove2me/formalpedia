-- Prove2me | solution 1 for AgencyPassThrough.Pricing.agency_price_le_wholesale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:51.627412+00:00
-- url     : https://prove2.me/submissions/3c1ce399-5d82-4b7c-b58f-be0330b15000

import Definitions.hex_21.hex_58.Def_AgencyPassThrough_Pricing_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open AgencyPassThrough.Pricing

private theorem p2m_agency_slope (q : ℝ → ℝ) (D : Set ℝ) (hq : DemandStanding q D)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    StrictMonoOn (fun p => p - lam q p - θ * lam q p * (1 - deriv (lam q) p)) D := by
  have hq2 : ContDiffOn ℝ 2 q D := hq.smooth.of_le (by norm_num)
  have hqd2 : ContDiffOn ℝ 2 (deriv q) D :=
    hq.smooth.deriv_of_isOpen hq.isOpen (by norm_num)
  have hL2 : ContDiffOn ℝ 2 (lam q) D := by
    change ContDiffOn ℝ 2 ((-q) / deriv q) D
    exact hq2.neg.div hqd2 (fun x hx => ne_of_lt (hq.A1 x hx))
  have hLd1 : ContDiffOn ℝ 1 (deriv (lam q)) D :=
    hL2.deriv_of_isOpen hq.isOpen (by norm_num)
  have hLD : DifferentiableOn ℝ (lam q) D :=
    hL2.differentiableOn (by norm_num)
  have hLprodD : DifferentiableOn ℝ
      (fun x => lam q x * (2 - deriv (lam q) x)) D :=
    hLD.mul ((differentiableOn_const (2 : ℝ)).sub hLd1.differentiableOn_one)
  have net_mono (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f D)
      (hf' : ∀ x ∈ D, deriv f x < 1) :
      StrictMonoOn (fun x => x - f x) D := by
    apply strictMonoOn_of_deriv_pos hq.ordConnected.convex
      (continuousOn_id.sub hf.continuousOn)
    intro x hx
    have hxD : x ∈ D := interior_subset hx
    have hfa : DifferentiableAt ℝ f x :=
      (hf x hxD).differentiableAt (hq.isOpen.mem_nhds hxD)
    have hd := ((hasDerivAt_id x).sub hfa.hasDerivAt).deriv
    change deriv (fun t : ℝ => t - f t) x = 1 - deriv f x at hd
    change 0 < deriv (fun t : ℝ => t - f t) x
    rw [hd]
    exact sub_pos.mpr (hf' x hxD)
  have hmono1 := net_mono (lam q) hLD hq.A3_lam
  have hmono2 := net_mono (fun x => lam q x * (2 - deriv (lam q) x))
    hLprodD hq.A3_lam2
  intro x hx y hy hxy
  have h1 := hmono1 hx hy hxy
  have h2 := hmono2 hx hy hxy
  by_cases hθ : θ = 0
  · simpa only [hθ, zero_mul, sub_zero] using h1
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ)
    have hmul1 := mul_le_mul_of_nonneg_left (le_of_lt h1) (sub_nonneg.mpr hθ1)
    have hmul2 := mul_lt_mul_of_pos_left h2 hθpos
    calc
      x - lam q x - θ * lam q x * (1 - deriv (lam q) x) =
          (1 - θ) * (x - lam q x) +
            θ * (x - lam q x * (2 - deriv (lam q) x)) := by ring
      _ < (1 - θ) * (y - lam q y) +
            θ * (y - lam q y * (2 - deriv (lam q) y)) :=
        add_lt_add_of_le_of_lt hmul1 hmul2
      _ = y - lam q y - θ * lam q y * (1 - deriv (lam q) y) := by ring


open AgencyPassThrough.Pricing

theorem solution (q : ℝ → ℝ) (D : Set ℝ)
    (hq : DemandStanding q D) (cs θW θB pW pB : ℝ)
    (hcs : 0 ≤ cs) (hθB0 : 0 ≤ θB) (hθBW : θB ≤ θW) (hθW1 : θW ≤ 1)
    (hW : IsWholesaleEq q D cs θW pW) (hB : IsAgencyEq q D cs θB pB) :
    pB ≤ pW := by
  have hp : pB ∈ D := hB.1
  have hp0 : 0 < pB := hq.pos hp
  have hθB1 : θB ≤ 1 := le_trans hθBW hθW1
  have hθW0 : 0 ≤ θW := le_trans hθB0 hθBW
  let L : ℝ := lam q pB
  let a : ℝ := deriv (lam q) pB
  let r : ℝ := 1 - a
  let e : ℝ := pB - θB * L
  let N : ℝ := (1 - θB) * L + pB * r
  have he : 0 < e := hB.2.1
  have he0 : e ≠ 0 := ne_of_gt he
  have hr : 0 < r := sub_pos.mpr (hq.A3_lam pB hp)
  have hL : 0 < L := by
    dsimp [L, lam]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (hq.q_pos pB hp)) (hq.A1 pB hp)
  have hN : 0 < N :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hθB1) (le_of_lt hL)) (mul_pos hp0 hr)
  have hE : pB - cs = L + cs * θB * L * (N / e ^ 2) := hB.2.2
  have hmul : (pB - cs - L) * e ^ 2 = cs * θB * L * N := by
    have hE' := hE
    field_simp [he0] at hE'
    nlinarith only [hE']
  have hden : 0 < e ^ 2 + θB * L * N :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos he)
      (mul_nonneg (mul_nonneg hθB0 (le_of_lt hL)) (le_of_lt hN))
  have hx : 0 ≤ L - pB * a := sub_nonneg.mpr (hq.A4 pB hp)
  have hb : 0 ≤ 1 - θB * a := by
    have hpart : 0 ≤ (1 - θB) + θB * r :=
      add_nonneg (sub_nonneg.mpr hθB1) (mul_nonneg hθB0 (le_of_lt hr))
    dsimp [r] at hpart
    nlinarith only [hpart]
  have hnon : 0 ≤ θB * L ^ 2 * (L - pB * a) * (1 - θB * a) :=
    mul_nonneg (mul_nonneg (mul_nonneg hθB0 (sq_nonneg L)) hx) hb
  have hid :
      (pB - L - θB * L * r - cs) * (e ^ 2 + θB * L * N) =
        -θB * L ^ 2 * (L - pB * a) * (1 - θB * a) := by
    calc
      _ = θB * L * ((pB - L - θB * L * r) * N - r * e ^ 2) := by
        nlinarith only [hmul]
      _ = _ := by dsimp [r, e, N]; ring
  have hFB : pB - L - θB * L * r ≤ cs := by
    by_contra h
    have hh : 0 < (pB - L - θB * L * r - cs) * (e ^ 2 + θB * L * N) :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) hden
    nlinarith only [hh, hid, hnon]
  have hgap : 0 ≤ (θW - θB) * L * r :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθBW) (le_of_lt hL)) (le_of_lt hr)
  have hFW : pB - L - θW * L * r ≤ cs := by
    nlinarith only [hFB, hgap]
  by_contra h
  have hlt : pW < pB := lt_of_not_ge h
  have hstrict := (p2m_agency_slope q D hq θW hθW0 hθW1)
    hW.1 hp hlt
  change pW - lam q pW - θW * lam q pW * (1 - deriv (lam q) pW) <
    pB - L - θW * L * r at hstrict
  nlinarith only [hstrict, hFW, hW.2]

#print axioms solution
