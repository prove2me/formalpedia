-- Prove2me | solution 1 for SimpleOmega94.halving_colonies_and_bases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:03:41.619388+00:00
-- url     : https://prove2.me/submissions/6ba105b3-bbe1-4bd5-89d7-6a8882233333

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingColonies

/-! # Section 1: Dyadic min-sum, edge-step weights, and contraction-potential lemma -/


/-- For any `a ≥ 0`, `∑_{k=0}^N min(a * 2^{-k}, 2^k) ≤ 4 * √a`. -/
private lemma sum_min_dyadic_le_four_sqrt (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    ∑ k ∈ Finset.range N, min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤ 4 * Real.sqrt a := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : ∀ k ∈ Finset.range N, min ((0 : ℝ) * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) = 0 := by
      intro k _; simp
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, Real.sqrt_zero, mul_zero]
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
  -- Split `Finset.range N` into `2^k ≤ √a` and `√a < 2^k`
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => (2 ^ k : ℝ) ≤ Real.sqrt a)]
  -- Part 1: `∑_{2^k ≤ √a} min(...) ≤ ∑_{2^k ≤ √a} 2^k ≤ 2 * √a`
  have hpart1 :
      ∑ k ∈ (Finset.range N).filter (fun k => (2 ^ k : ℝ) ≤ Real.sqrt a),
        min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤ 2 * Real.sqrt a := by
    set S1 := (Finset.range N).filter (fun k => (2 ^ k : ℝ) ≤ Real.sqrt a)
    by_cases hne : S1.Nonempty
    · set m := S1.max' hne
      have hm_mem : m ∈ S1 := Finset.max'_mem S1 hne
      have hm_le : (2 ^ m : ℝ) ≤ Real.sqrt a := (Finset.mem_filter.mp hm_mem).2
      have hsub : S1 ⊆ Finset.range (m + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S1 k hk))
      calc ∑ k ∈ S1, min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ)
          ≤ ∑ k ∈ S1, (2 ^ k : ℝ) := Finset.sum_le_sum fun k _ => min_le_right _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), (2 ^ k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (2 ^ (m + 1) : ℝ) - 1 := by
            have hgeo : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
              induction m with
              | zero => simp; norm_num
              | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
            exact hgeo
        _ ≤ 2 * Real.sqrt a := by rw [pow_succ]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  -- Part 2: `∑_{√a < 2^k} min(...) ≤ ∑_{√a < 2^k} a * 2^{-k} ≤ 2 * √a`
  have hpart2 :
      ∑ k ∈ (Finset.range N).filter (fun k => ¬(2 ^ k : ℝ) ≤ Real.sqrt a),
        min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤ 2 * Real.sqrt a := by
    set S2 := (Finset.range N).filter (fun k => ¬(2 ^ k : ℝ) ≤ Real.sqrt a)
    by_cases hne : S2.Nonempty
    · set m := S2.min' hne
      have hm_mem : m ∈ S2 := Finset.min'_mem S2 hne
      have hm_gt : Real.sqrt a < (2 ^ m : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hm_mem).2
      have hsub : S2 ⊆ Finset.Ico m N := fun k hk =>
        Finset.mem_Ico.mpr ⟨Finset.min'_le S2 k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
      have hgeom : ∀ t : ℕ, ∑ i ∈ Finset.range t, ((2 ^ i : ℝ)⁻¹) ≤ 2 := by
        intro t
        cases t with
        | zero => simp
        | succ t =>
          have hsum : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), ((2 : ℝ) ^ i)⁻¹ = 2 - ((2 : ℝ) ^ r)⁻¹ := by
            intro r
            induction r with
            | zero => norm_num
            | succ r ihr => rw [Finset.sum_range_succ, ihr, pow_succ]; field_simp; ring
          rw [hsum t]
          have : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
          linarith
      calc ∑ k ∈ S2, min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ)
          ≤ ∑ k ∈ S2, a * ((2 ^ k : ℝ)⁻¹) := Finset.sum_le_sum fun k _ => min_le_left _ _
        _ ≤ ∑ k ∈ Finset.Ico m N, a * ((2 ^ k : ℝ)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = a * ((2 ^ m : ℝ)⁻¹) * ∑ i ∈ Finset.range (N - m), ((2 ^ i : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij' (fun k _ => k - m) (fun i _ => m + i) ?_ ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
            · intro i hi; have := Finset.mem_range.mp hi
              have hmN : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro k hk; have := (Finset.mem_Ico.mp hk).1; omega
            · intro i _; omega
            · intro k hk
              have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
              have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) := by
                rw [← pow_add, Nat.add_sub_of_le hmk]
              rw [hpow, mul_inv, mul_assoc]
        _ ≤ a * ((2 ^ m : ℝ)⁻¹) * 2 :=
            mul_le_mul_of_nonneg_left (hgeom (N - m)) (by positivity)
        _ ≤ 2 * Real.sqrt a := by
            have hinv : (2 ^ m : ℝ)⁻¹ < (Real.sqrt a)⁻¹ :=
              inv_strictAnti₀ hsq_pos hm_gt
            have ha_sq : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
              rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hsq_pos), Real.mul_self_sqrt ha]
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  linarith

/-- Step-weight `s_e` for host graph edges: `64 * Nat.clog 2 (2 * Δ)` on active edges,
`64 * Nat.clog 2 (2 * D_full)` on tethers. Satisfies `∑_{e ∋ v} 2^{-s_e / 16} ≤ 1/8`. -/
private def edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
  64 * Nat.clog 2 (2 * (if isTeth then D_full else Δ))

private lemma edgeStep_ge_64 {Δ D_full : ℕ} (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full) (isTeth : Bool) :
    64 ≤ edgeStep Δ D_full isTeth := by
  unfold edgeStep
  have harg : 2 ≤ 2 * (if isTeth then D_full else Δ) := by split_ifs <;> omega
  have hc1 : 1 ≤ Nat.clog 2 (2 * (if isTeth then D_full else Δ)) := by
    by_contra h0; push Not at h0
    have hc0 : Nat.clog 2 (2 * (if isTeth then D_full else Δ)) = 0 := by omega
    have := Nat.le_pow_clog (b := 2) (by omega) (2 * (if isTeth then D_full else Δ))
    rw [hc0, pow_zero] at this; omega
  omega

private lemma edgeStep_div16_bound {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * d) / 16))⁻¹ ≤ 1 / 16 := by
  have hdiv : 64 * Nat.clog 2 (2 * d) / 16 = 4 * Nat.clog 2 (2 * d) := by omega
  rw [hdiv, mul_comm 4, pow_mul]
  have hle : (2 * d : ℕ) ≤ 2 ^ Nat.clog 2 (2 * d) := Nat.le_pow_clog (b := 2) (by omega) (2 * d)
  have hleR : (2 * (d : ℝ)) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * d) := by exact_mod_cast hle
  have hpow4 : (2 * (d : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ Nat.clog 2 (2 * d)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hleR 4
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ Nat.clog 2 (2 * d)) ^ 4 := by positivity
  rw [mul_inv_le_iff₀ hpos]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h16 : (16 : ℝ) * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 4 := by
    have : (2 * (d : ℝ)) ^ 4 = 16 * (d : ℝ) ^ 4 := by ring
    rw [this]
    have hd4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
    linarith
  linarith

/-- Incidence weight bound: at every vertex `v` of active degree `≤ Δ` and full degree `≤ D_full`,
summing `2^{-s_e / 16}` over all incident edges (both outgoing and incoming) is `≤ 1 / 8`. -/
private lemma sum_incident_edge_weight_le {H E Δ D_full : ℕ}
    (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool)
    (hActDeg : ∀ v : Fin H,
      (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ)
    (hFullDeg : ∀ v : Fin H,
      (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full)
    (v : Fin H) :
    (∑ e ∈ Finset.univ.filter (fun e => src e = v),
      ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) +
    (∑ e ∈ Finset.univ.filter (fun e => dst e = v),
      ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) ≤ 1 / 8 := by
  have hsplit : ∀ (P : Fin E → Prop) [DecidablePred P],
      ∑ e ∈ Finset.univ.filter P, ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹ =
        ((Finset.univ.filter (fun e => isTeth e = false ∧ P e)).card : ℝ) *
          ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * Δ) / 16))⁻¹ +
        ((Finset.univ.filter (fun e => isTeth e = true ∧ P e)).card : ℝ) *
          ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * D_full) / 16))⁻¹ := by
    intro P _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P) (fun e => isTeth e = false)]
    have hf1 : (Finset.univ.filter P).filter (fun e => isTeth e = false) =
        Finset.univ.filter (fun e => isTeth e = false ∧ P e) := by
      ext e; simp [and_comm]
    have hf2 : (Finset.univ.filter P).filter (fun e => ¬isTeth e = false) =
        Finset.univ.filter (fun e => isTeth e = true ∧ P e) := by
      ext e; simp [and_comm]
    rw [hf1, hf2]
    congr 1
    · calc ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ P e),
              ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹
          = ∑ _e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ P e),
              ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * Δ) / 16))⁻¹ :=
            Finset.sum_congr rfl fun e he => by
              have ht : isTeth e = false := (Finset.mem_filter.mp he).2.1
              simp [edgeStep, ht]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ e ∈ Finset.univ.filter (fun e => isTeth e = true ∧ P e),
              ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹
          = ∑ _e ∈ Finset.univ.filter (fun e => isTeth e = true ∧ P e),
              ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * D_full) / 16))⁻¹ :=
            Finset.sum_congr rfl fun e he => by
              have ht : isTeth e = true := (Finset.mem_filter.mp he).2.1
              simp [edgeStep, ht]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit (fun e => src e = v), hsplit (fun e => dst e = v)]
  have hact_le : ((Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card : ℝ) +
      ((Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card : ℝ) ≤ (Δ : ℝ) := by
    exact_mod_cast hActDeg v
  have hteth_le : ((Finset.univ.filter (fun e => isTeth e = true ∧ src e = v)).card : ℝ) +
      ((Finset.univ.filter (fun e => isTeth e = true ∧ dst e = v)).card : ℝ) ≤ (D_full : ℝ) := by
    have h1 : (Finset.univ.filter (fun e => isTeth e = true ∧ src e = v)).card ≤
        (Finset.univ.filter (fun e => src e = v)).card :=
      Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
    have h2 : (Finset.univ.filter (fun e => isTeth e = true ∧ dst e = v)).card ≤
        (Finset.univ.filter (fun e => dst e = v)).card :=
      Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
    have := hFullDeg v
    exact_mod_cast (by omega :
      (Finset.univ.filter (fun e => isTeth e = true ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = true ∧ dst e = v)).card ≤ D_full)
  have hb1 := edgeStep_div16_bound hΔ
  have hb2 := edgeStep_div16_bound (le_trans hΔ hD)
  have hmul1 :
      (((Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card : ℝ) +
       ((Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card : ℝ)) *
      ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * Δ) / 16))⁻¹ ≤ 1 / 16 :=
    le_trans (mul_le_mul_of_nonneg_right hact_le (by positivity)) hb1
  have hmul2 :
      (((Finset.univ.filter (fun e => isTeth e = true ∧ src e = v)).card : ℝ) +
       ((Finset.univ.filter (fun e => isTeth e = true ∧ dst e = v)).card : ℝ)) *
      ((2 : ℝ) ^ (64 * Nat.clog 2 (2 * D_full) / 16))⁻¹ ≤ 1 / 16 :=
    le_trans (mul_le_mul_of_nonneg_right hteth_le (by positivity)) hb2
  linarith

/-- Generic walk-weighted potential bound: if `W : Fin H → ℝ` satisfies
`0 ≤ W v ≤ base v + ∑_{e ∋ v} (2^{-s_e/16}) * W(other e)` (for any `f_e ≥ 0` with
`∑_{e ∋ v} f_e ≤ 1/8` at every vertex `v`), then `∑_v W v ≤ 2 * ∑_v base v`!
This single 15-line lemma replaces ALL explicit walk enumerations in BOTH Step 1 AND Step 2! -/
private lemma sum_le_two_mul_base_of_contraction {H E : ℕ}
    (src dst : Fin E → Fin H) (wt : Fin E → ℝ)
    (_hwt_nn : ∀ e, 0 ≤ wt e)
    (hwt_deg : ∀ v : Fin H,
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e) ≤ 1 / 8)
    (W base : Fin H → ℝ)
    (hW_nn : ∀ v, 0 ≤ W v)
    (hW_rec : ∀ v : Fin H,
      W v ≤ base v +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * W (dst e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * W (src e))) :
    ∑ v : Fin H, W v ≤ 2 * ∑ v : Fin H, base v := by
  have hsum :
      ∑ v : Fin H, W v ≤ (∑ v : Fin H, base v) + (1 / 8 : ℝ) * ∑ v : Fin H, W v := by
    have h1 :
        ∑ v : Fin H, W v ≤
          (∑ v : Fin H, base v) +
          (∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * W (dst e)) +
          (∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * W (src e)) := by
      calc ∑ v : Fin H, W v
          ≤ ∑ v : Fin H, (base v +
              (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * W (dst e)) +
              (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * W (src e))) :=
            Finset.sum_le_sum fun v _ => hW_rec v
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hswap1 :
        ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * W (dst e) =
          ∑ e : Fin E, wt e * W (dst e) :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := src)
        (f := fun e => wt e * W (dst e)) (fun _ _ => Finset.mem_univ _)
    have hswap2 :
        ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * W (src e) =
          ∑ e : Fin E, wt e * W (src e) :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := dst)
        (f := fun e => wt e * W (src e)) (fun _ _ => Finset.mem_univ _)
    have hregroup1 :
        ∑ e : Fin E, wt e * W (dst e) =
          ∑ u : Fin H, W u * ∑ e ∈ Finset.univ.filter (fun e => dst e = u), wt e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := dst)
        (f := fun e => wt e * W (dst e)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2, mul_comm]
    have hregroup2 :
        ∑ e : Fin E, wt e * W (src e) =
          ∑ u : Fin H, W u * ∑ e ∈ Finset.univ.filter (fun e => src e = u), wt e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := src)
        (f := fun e => wt e * W (src e)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2, mul_comm]
    rw [hswap1, hswap2, hregroup1, hregroup2, add_assoc, ← Finset.sum_add_distrib] at h1
    have hbound :
        ∑ u : Fin H,
          (W u * ∑ e ∈ Finset.univ.filter (fun e => dst e = u), wt e +
           W u * ∑ e ∈ Finset.univ.filter (fun e => src e = u), wt e) ≤
        (1 / 8 : ℝ) * ∑ u : Fin H, W u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hd := hwt_deg u
      have hw := hW_nn u
      nlinarith
    linarith
  have hsum_nn : 0 ≤ ∑ v : Fin H, W v := Finset.sum_nonneg fun v _ => hW_nn v
  linarith


/-! # Section 2: Computable Birkhoff–von Neumann decomposition -/

private lemma exists_perm_support_of_regular {Y L : ℕ} (hL : 1 ≤ L)
    (M : Fin Y → Fin Y → ℕ)
    (hRow : ∀ a, ∑ j : Fin Y, M a j = L)
    (hCol : ∀ j, ∑ a : Fin Y, M a j = L) :
    ∃ π : Equiv.Perm (Fin Y), ∀ a : Fin Y, 1 ≤ M a (π a) := by
  let t : Fin Y → Finset (Fin Y) := fun a => Finset.univ.filter (fun j => 0 < M a j)
  have hHall : ∀ s : Finset (Fin Y), s.card ≤ (s.biUnion t).card := by
    intro s
    have hLHS : s.card * L = ∑ a ∈ s, ∑ j ∈ s.biUnion t, M a j := by
      calc s.card * L = ∑ a ∈ s, L := by simp [Finset.sum_const, smul_eq_mul]
        _ = ∑ a ∈ s, ∑ j : Fin Y, M a j := Finset.sum_congr rfl fun a _ => (hRow a).symm
        _ = ∑ a ∈ s, ∑ j ∈ s.biUnion t, M a j := by
            refine Finset.sum_congr rfl fun a ha => (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro j _ hjnot
            by_contra hne
            have hpos : 0 < M a j := Nat.pos_of_ne_zero hne
            exact hjnot (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
    have hRHS : ∑ a ∈ s, ∑ j ∈ s.biUnion t, M a j ≤ (s.biUnion t).card * L := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ s.biUnion t, ∑ a ∈ s, M a j
          ≤ ∑ j ∈ s.biUnion t, ∑ a : Fin Y, M a j :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ _j ∈ s.biUnion t, L := Finset.sum_congr rfl fun j _ => hCol j
        _ = (s.biUnion t).card * L := by simp [Finset.sum_const, smul_eq_mul]
    have hmul : s.card * L ≤ (s.biUnion t).card * L := le_trans (le_of_eq hLHS) hRHS
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun a => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem a)).2

/-- Birkhoff–von Neumann integer matrix decomposition: every `Y × Y` matrix with row and column
sums `≤ L` is dominated by a sum of `L` permutation matrices `π : Fin L → Equiv.Perm (Fin Y)`
(and also by a weighted list of at most `Y ^ 2` distinct permutations!). -/

private def bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
  Fin.foldl Y (fun R a =>
    Fin.foldl Y (fun R' j =>
      let rSum := ∑ j' : Fin Y, R' a j'
      let cSum := ∑ a' : Fin Y, R' a' j
      let add := min (L - rSum) (L - cSum)
      fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M

private lemma bvnPad_cell_step {Y L : ℕ} (R : Fin Y → Fin Y → ℕ) (a j : Fin Y)
    (hRow : ∀ a', ∑ j' : Fin Y, R a' j' ≤ L)
    (hCol : ∀ j', ∑ a' : Fin Y, R a' j' ≤ L) :
    let add := min (L - ∑ j' : Fin Y, R a j') (L - ∑ a' : Fin Y, R a' j)
    let R' : Fin Y → Fin Y → ℕ := fun a' j' => if a' = a ∧ j' = j then R a' j' + add else R a' j'
    (∀ a' j', R a' j' ≤ R' a' j') ∧
    (∀ a', ∑ j' : Fin Y, R' a' j' ≤ L) ∧
    (∀ j', ∑ a' : Fin Y, R' a' j' ≤ L) ∧
    (∑ j' : Fin Y, R' a j' = L ∨ ∑ a' : Fin Y, R' a' j = L) := by
  intro add R'
  have hle : ∀ a' j', R a' j' ≤ R' a' j' := fun a' j' => by
    dsimp only [R']; split_ifs <;> omega
  have hRowSum : ∀ a', ∑ j' : Fin Y, R' a' j' =
      (∑ j' : Fin Y, R a' j') + (if a' = a then add else 0) := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun j' => R a' j') (Finset.mem_univ j)]
      have h1 : R' a' j = R a' j + add := by simp [R']
      have h2 : ∑ j' ∈ Finset.univ.erase j, R' a' j' = ∑ j' ∈ Finset.univ.erase j, R a' j' :=
        Finset.sum_congr rfl fun j' hj' => by
          have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
          simp [R', hne]
      rw [h1, h2]; omega
    · rw [if_neg ha, add_zero]
      exact Finset.sum_congr rfl fun j' _ => by simp [R', ha]
  have hColSum : ∀ j', ∑ a' : Fin Y, R' a' j' =
      (∑ a' : Fin Y, R a' j') + (if j' = j then add else 0) := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ (fun a' => R a' j') (Finset.mem_univ a)]
      have h1 : R' a j' = R a j' + add := by simp [R']
      have h2 : ∑ a' ∈ Finset.univ.erase a, R' a' j' = ∑ a' ∈ Finset.univ.erase a, R a' j' :=
        Finset.sum_congr rfl fun a' ha' => by
          have hne : a' ≠ a := (Finset.mem_erase.mp ha').1
          simp [R', hne]
      rw [h1, h2]; omega
    · rw [if_neg hj, add_zero]
      exact Finset.sum_congr rfl fun a' _ => by simp [R', hj]
  refine ⟨hle, fun a' => ?_, fun j' => ?_, ?_⟩
  · rw [hRowSum a']; split_ifs with h
    · subst h; have := hRow a'; have : add ≤ L - ∑ j' : Fin Y, R a' j' := min_le_left _ _; omega
    · exact hRow a'
  · rw [hColSum j']; split_ifs with h
    · subst h; have := hCol j'; have : add ≤ L - ∑ a' : Fin Y, R a' j' := min_le_right _ _; omega
    · exact hCol j'
  · rw [hRowSum a, hColSum j, if_pos rfl, if_pos rfl]
    have := hRow a; have := hCol j
    rcases min_choice (L - ∑ j' : Fin Y, R a j') (L - ∑ a' : Fin Y, R a' j) with hm | hm
    · left; dsimp only [add]; rw [hm]; omega
    · right; dsimp only [add]; rw [hm]; omega

private lemma bvnPad_spec {Y L : ℕ} (M : Fin Y → Fin Y → ℕ)
    (hRow : ∀ a : Fin Y, ∑ j : Fin Y, M a j ≤ L)
    (hCol : ∀ j : Fin Y, ∑ a : Fin Y, M a j ≤ L) :
    (∀ a j, M a j ≤ bvnPad Y L M a j) ∧
    (∀ a, ∑ j : Fin Y, bvnPad Y L M a j = L) ∧
    (∀ j, ∑ a : Fin Y, bvnPad Y L M a j = L) := by
  let stepCell (a : Fin Y) (R' : Fin Y → Fin Y → ℕ) (j : Fin Y) : Fin Y → Fin Y → ℕ :=
    let rSum := ∑ j' : Fin Y, R' a j'
    let cSum := ∑ a' : Fin Y, R' a' j
    let add := min (L - rSum) (L - cSum)
    fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j'
  let stepRow (R : Fin Y → Fin Y → ℕ) (a : Fin Y) : Fin Y → Fin Y → ℕ :=
    Fin.foldl Y (stepCell a) R
  have hRowStep : ∀ (R : Fin Y → Fin Y → ℕ) (a : Fin Y),
      (∀ a', ∑ j' : Fin Y, R a' j' ≤ L) →
      (∀ j', ∑ a' : Fin Y, R a' j' ≤ L) →
      (∀ a' j', R a' j' ≤ stepRow R a a' j') ∧
      (∀ a', ∑ j' : Fin Y, stepRow R a a' j' ≤ L) ∧
      (∀ j', ∑ a' : Fin Y, stepRow R a a' j' ≤ L) ∧
      (∀ j : Fin Y, ∑ j' : Fin Y, stepRow R a a j' = L ∨ ∑ a' : Fin Y, stepRow R a a' j = L) := by
    intro R a hR hC
    have hfold : ∀ (k : ℕ) (hk : k ≤ Y),
        let Rk := Fin.foldl k (fun acc (i : Fin k) => stepCell a acc ⟨i.1, lt_of_lt_of_le i.2 hk⟩) R
        (∀ a' j', R a' j' ≤ Rk a' j') ∧
        (∀ a', ∑ j' : Fin Y, Rk a' j' ≤ L) ∧
        (∀ j', ∑ a' : Fin Y, Rk a' j' ≤ L) ∧
        (∀ (j : Fin Y), j.1 < k → ∑ j' : Fin Y, Rk a j' = L ∨ ∑ a' : Fin Y, Rk a' j = L) := by
      intro k
      induction k with
      | zero =>
        intro _; refine ⟨fun _ _ => le_rfl, hR, hC, fun j hj => by omega⟩
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        set Rk := Fin.foldl k (fun acc (i : Fin k) => stepCell a acc ⟨i.1, by omega⟩) R
        have hstep_eq : Fin.foldl (k + 1) (fun acc (i : Fin (k + 1)) => stepCell a acc ⟨i.1, lt_of_lt_of_le i.2 hk⟩) R =
            stepCell a Rk ⟨k, hk⟩ := by
          rw [Fin.foldl_succ_last]; rfl
        rw [hstep_eq]
        have hcs := bvnPad_cell_step Rk a ⟨k, hk⟩ hprev.2.1 hprev.2.2.1
        refine ⟨fun a' j' => le_trans (hprev.1 a' j') (hcs.1 a' j'), hcs.2.1, hcs.2.2.1, fun j hj => ?_⟩
        by_cases hjk : j.1 < k
        · rcases hprev.2.2.2 j hjk with hrL | hcL
          · left; exact le_antisymm (hcs.2.1 a) (hrL ▸ Finset.sum_le_sum fun j' _ => hcs.1 a j')
          · right; exact le_antisymm (hcs.2.2.1 j) (hcL ▸ Finset.sum_le_sum fun a' _ => hcs.1 a' j)
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [hjEq]; exact hcs.2.2.2
    simpa [stepRow] using hfold Y le_rfl
  have hOuter : ∀ (k : ℕ) (hk : k ≤ Y),
      let Rk := Fin.foldl k (fun acc (i : Fin k) => stepRow acc ⟨i.1, lt_of_lt_of_le i.2 hk⟩) M
      (∀ a' j', M a' j' ≤ Rk a' j') ∧
      (∀ a', ∑ j' : Fin Y, Rk a' j' ≤ L) ∧
      (∀ j', ∑ a' : Fin Y, Rk a' j' ≤ L) ∧
      (∀ (a : Fin Y), a.1 < k → ∀ (j : Fin Y), ∑ j' : Fin Y, Rk a j' = L ∨ ∑ a' : Fin Y, Rk a' j = L) := by
    intro k
    induction k with
    | zero => intro _; refine ⟨fun _ _ => le_rfl, hRow, hCol, fun a ha => by omega⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      set Rk := Fin.foldl k (fun acc (i : Fin k) => stepRow acc ⟨i.1, by omega⟩) M
      have hstep_eq : Fin.foldl (k + 1) (fun acc (i : Fin (k + 1)) => stepRow acc ⟨i.1, lt_of_lt_of_le i.2 hk⟩) M =
          stepRow Rk ⟨k, hk⟩ := by
        rw [Fin.foldl_succ_last]; rfl
      rw [hstep_eq]
      have hrs := hRowStep Rk ⟨k, hk⟩ hprev.2.1 hprev.2.2.1
      refine ⟨fun a' j' => le_trans (hprev.1 a' j') (hrs.1 a' j'), hrs.2.1, hrs.2.2.1, fun a ha j => ?_⟩
      by_cases hak : a.1 < k
      · rcases hprev.2.2.2 a hak j with hrL | hcL
        · left; exact le_antisymm (hrs.2.1 a) (hrL ▸ Finset.sum_le_sum fun j' _ => hrs.1 a j')
        · right; exact le_antisymm (hrs.2.2.1 j) (hcL ▸ Finset.sum_le_sum fun a' _ => hrs.1 a' j)
      · have haEq : a = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [haEq]; exact hrs.2.2.2 j
  have hfin := hOuter Y le_rfl
  dsimp only at hfin
  have hfoldEq : Fin.foldl Y (fun acc (i : Fin Y) => stepRow acc ⟨i.1, i.2⟩) M = bvnPad Y L M := rfl
  rw [hfoldEq] at hfin
  have hAllEq : ∀ a : Fin Y, ∑ j : Fin Y, bvnPad Y L M a j = L := by
    intro a
    by_contra hne
    have hlt : ∑ j : Fin Y, bvnPad Y L M a j < L := lt_of_le_of_ne (hfin.2.1 a) hne
    have hAllCol : ∀ j : Fin Y, ∑ a' : Fin Y, bvnPad Y L M a' j = L := fun j =>
      (hfin.2.2.2 a a.2 j).resolve_left hne
    have htot1 : ∑ a' : Fin Y, ∑ j : Fin Y, bvnPad Y L M a' j < Y * L := by
      calc ∑ a' : Fin Y, ∑ j : Fin Y, bvnPad Y L M a' j
          < ∑ _a' : Fin Y, L := Finset.sum_lt_sum (fun a' _ => hfin.2.1 a') ⟨a, Finset.mem_univ a, hlt⟩
        _ = Y * L := by simp
    have htot2 : ∑ a' : Fin Y, ∑ j : Fin Y, bvnPad Y L M a' j = Y * L := by
      rw [Finset.sum_comm]; simp [hAllCol]
    omega
  have hAllCol : ∀ j : Fin Y, ∑ a : Fin Y, bvnPad Y L M a j = L := by
    intro j
    by_contra hne
    have hlt : ∑ a : Fin Y, bvnPad Y L M a j < L := lt_of_le_of_ne (hfin.2.2.1 j) hne
    have htot1 : ∑ j' : Fin Y, ∑ a : Fin Y, bvnPad Y L M a j' < Y * L := by
      calc ∑ j' : Fin Y, ∑ a : Fin Y, bvnPad Y L M a j'
          < ∑ _j' : Fin Y, L := Finset.sum_lt_sum (fun j' _ => hfin.2.2.1 j') ⟨j, Finset.mem_univ j, hlt⟩
        _ = Y * L := by simp
    have htot2 : ∑ j' : Fin Y, ∑ a : Fin Y, bvnPad Y L M a j' = Y * L := by
      rw [Finset.sum_comm]; simp [hAllEq]
    omega
  exact ⟨hfin.1, hAllEq, hAllCol⟩

private def bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
  ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩

private def bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
  (List.finRange Y).all fun a =>
    decide (0 < R a (bvnDecodePerm Y hY code a)) &&
    (List.finRange Y).all fun a' =>
      decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')

private def bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
  ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0

private def bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
    (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
  let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
  (f, fun a j => if f a = j then R a j - 1 else R a j)

private def bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
    Fin Y → Fin Y :=
  (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1

private lemma bvnEncode_spec {Y : ℕ} (hY : 0 < Y) (σ : Equiv.Perm (Fin Y)) :
    let code := ∑ a : Fin Y, (σ a).1 * Y ^ a.1
    code < Y ^ Y ∧ ∀ a : Fin Y, bvnDecodePerm Y hY code a = σ a := by
  intro code
  have hlt : ∀ n (f : Fin n → ℕ), (∀ i, f i < Y) → ∑ i : Fin n, f i * Y ^ i.1 < Y ^ n := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro f hf
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : f (Fin.last n) ≤ Y - 1 := by have := hf (Fin.last n); omega
      have hmul : f (Fin.last n) * Y ^ n ≤ (Y - 1) * Y ^ n := Nat.mul_le_mul_right _ h2
      have hpow : Y ^ (n + 1) = (Y - 1) * Y ^ n + Y ^ n := by
        rw [pow_succ', ← Nat.add_one_mul]; congr 1; omega
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
  refine ⟨hlt Y (fun a => (σ a).1) (fun a => (σ a).2), fun a => ?_⟩
  ext
  simp only [bvnDecodePerm]
  -- Split `code` into `i < a`, `i = a`, `i > a`
  let lo := ∑ i ∈ Finset.univ.filter (fun i : Fin Y => i.1 < a.1), (σ i).1 * Y ^ i.1
  let hi := ∑ i ∈ Finset.univ.filter (fun i : Fin Y => a.1 < i.1), (σ i).1 * Y ^ (i.1 - (a.1 + 1))
  have hlo_lt : lo < Y ^ a.1 := by
    have heq : lo = ∑ i : Fin a.1, (σ ⟨i.1, lt_trans i.2 a.2⟩).1 * Y ^ i.1 := by
      dsimp only [lo]
      refine Finset.sum_bij'
        (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun i _ => ⟨i.1, lt_trans i.2 a.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [heq]; exact hlt a.1 _ (fun i => (σ _).2)
  have hcode_eq : code = lo + (σ a).1 * Y ^ a.1 + hi * Y ^ (a.1 + 1) := by
    have hpart : (Finset.univ : Finset (Fin Y)) =
        (Finset.univ.filter (fun i : Fin Y => i.1 < a.1)) ∪
        ({a} ∪ Finset.univ.filter (fun i : Fin Y => a.1 < i.1)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, true_and, true_iff, Fin.ext_iff]; omega
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin Y => i.1 < a.1))
        ({a} ∪ Finset.univ.filter (fun i : Fin Y => a.1 < i.1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, true_and, Fin.ext_iff] at hi1 hi2
      omega
    have hdisj2 : Disjoint ({a} : Finset (Fin Y)) (Finset.univ.filter (fun i : Fin Y => a.1 < i.1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi1 hi2
      omega
    dsimp only [code]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hhi_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin Y => a.1 < i.1), (σ i).1 * Y ^ i.1 =
        hi * Y ^ (a.1 + 1) := by
      dsimp only [hi]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hgt : a.1 < i.1 := (Finset.mem_filter.mp hi').2
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hhi_eq]; omega
  rw [hcode_eq, show lo + (σ a).1 * Y ^ a.1 + hi * Y ^ (a.1 + 1) =
      lo + ((σ a).1 + hi * Y) * Y ^ a.1 by rw [pow_succ]; ring]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hY), Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (σ a).2]

private lemma bvnStep_spec {Y L : ℕ} (hY : 0 < Y) (hL : 1 ≤ L) (R : Fin Y → Fin Y → ℕ)
    (hRow : ∀ a, ∑ j : Fin Y, R a j = L)
    (hCol : ∀ j, ∑ a : Fin Y, R a j = L) :
    let f := (bvnStep Y hY R).1
    let R' := (bvnStep Y hY R).2
    Function.Bijective f ∧
    (∀ a, 0 < R a (f a)) ∧
    (∀ a, ∑ j : Fin Y, R' a j = L - 1) ∧
    (∀ j, ∑ a : Fin Y, R' a j = L - 1) ∧
    (∀ a j, R a j = R' a j + if f a = j then 1 else 0) := by
  obtain ⟨σ, hσ⟩ := exists_perm_support_of_regular hL R hRow hCol
  have henc := bvnEncode_spec hY σ
  set code₀ := ∑ a : Fin Y, (σ a).1 * Y ^ a.1
  have hvalid₀ : bvnIsValidPerm Y hY R code₀ = true := by
    unfold bvnIsValidPerm
    simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_implies]
    intro a
    rw [henc.2 a]
    exact ⟨hσ a, fun a' => by
      by_cases h : a = a'
      · exact Or.inl h
      · exact Or.inr (by rw [henc.2 a']; exact σ.injective.ne h)⟩
  have hne : (List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R) ≠ none := by
    intro hnone
    have := List.find?_eq_none.mp hnone code₀ (List.mem_range.mpr henc.1)
    rw [hvalid₀] at this; exact absurd rfl this
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
  have hfc : bvnFirstCode Y hY R = c := by unfold bvnFirstCode; rw [hc]; rfl
  have hvc : bvnIsValidPerm Y hY R c = true := List.find?_some hc
  unfold bvnIsValidPerm at hvc
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_implies] at hvc
  set f := bvnDecodePerm Y hY c
  have hpos : ∀ a, 0 < R a (f a) := fun a => (hvc a).1
  have hinj : Function.Injective f := fun a a' hEq =>
    ((hvc a).2 a').resolve_right (not_not.mpr hEq)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  set R' : Fin Y → Fin Y → ℕ := fun a j => if f a = j then R a j - 1 else R a j
  have hdec : ∀ a j, R a j = R' a j + if f a = j then 1 else 0 := fun a j => by
    dsimp only [R']; split_ifs with h
    · subst h; have := hpos a; omega
    · omega
  have hRow' : ∀ a, ∑ j : Fin Y, R' a j = L - 1 := fun a => by
    have hsum : ∑ j : Fin Y, R a j = (∑ j : Fin Y, R' a j) + ∑ j : Fin Y, (if f a = j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hdec a j
    rw [hRow a, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at hsum; omega
  have hCol' : ∀ j, ∑ a : Fin Y, R' a j = L - 1 := fun j => by
    have hsum : ∑ a : Fin Y, R a j = (∑ a : Fin Y, R' a j) + ∑ a : Fin Y, (if f a = j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => hdec a j
    obtain ⟨a₀, ha₀⟩ := hbij.2 j
    have h1 : ∑ a : Fin Y, (if f a = j then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro a _ hne; rw [if_neg]; intro hEq; exact hne (hinj (hEq.trans ha₀.symm))
      · intro hm; exact absurd (Finset.mem_univ a₀) hm
    rw [hCol j, h1] at hsum; omega
  dsimp only [bvnStep]
  rw [hfc]
  exact ⟨hbij, hpos, hRow', hCol', hdec⟩

private lemma bvnDecomp_spec {Y L : ℕ} (hY : 0 < Y) (M : Fin Y → Fin Y → ℕ)
    (hRow : ∀ a, ∑ j : Fin Y, M a j ≤ L) (hCol : ∀ j, ∑ a : Fin Y, M a j ≤ L) :
    (∀ l : Fin L, Function.Bijective (bvnDecomp Y hY L M l)) ∧
    (∀ a j : Fin Y, M a j ≤ (Finset.univ.filter fun l : Fin L => bvnDecomp Y hY L M l a = j).card) := by
  have hpad := bvnPad_spec M hRow hCol
  have hgen : ∀ (k : ℕ) (R : Fin Y → Fin Y → ℕ),
      (∀ a, ∑ j : Fin Y, R a j = k) → (∀ j, ∑ a : Fin Y, R a j = k) →
      (∀ l : Fin k, Function.Bijective (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 R)).1) ∧
      (∀ a j : Fin Y, R a j =
        (Finset.univ.filter fun l : Fin k =>
          (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 R)).1 a = j).card) := by
    intro k
    induction k with
    | zero =>
      intro R hR _
      refine ⟨fun l => Fin.elim0 l, fun a j => ?_⟩
      have h0 : R a j = 0 := by
        have hle := Finset.single_le_sum (f := fun j' => R a j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [hR a] at hle; omega
      simp [h0]
    | succ k ih =>
      intro R hR hC
      have hs := bvnStep_spec hY (Nat.succ_pos k) R hR hC
      have ih' := ih (bvnStep Y hY R).2 (by simpa using hs.2.2.1) (by simpa using hs.2.2.2.1)
      constructor
      · intro l
        cases l using Fin.cases with
        | zero => simpa using hs.1
        | succ l' =>
          have hiter : Nat.iterate (fun R => (bvnStep Y hY R).2) l'.succ.1 R =
              Nat.iterate (fun R => (bvnStep Y hY R).2) l'.1 (bvnStep Y hY R).2 := by
            exact Function.iterate_succ_apply _ l'.1 R
          simpa [hiter] using ih'.1 l'
      · intro a j
        rw [hs.2.2.2.2 a j, ih'.2 a j]
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        have h0 : (if (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) (0 : Fin (k + 1)).1 R)).1 a = j then 1 else 0) =
            if (bvnStep Y hY R).1 a = j then 1 else 0 := rfl
        have htail : ∑ l' : Fin k,
            (if (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l'.succ.1 R)).1 a = j then 1 else 0) =
            ∑ l' : Fin k,
              (if (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l'.1 (bvnStep Y hY R).2)).1 a = j then 1 else 0) :=
          Finset.sum_congr rfl fun l' _ => by
            have hiter : Nat.iterate (fun R => (bvnStep Y hY R).2) l'.succ.1 R =
                Nat.iterate (fun R => (bvnStep Y hY R).2) l'.1 (bvnStep Y hY R).2 :=
              Function.iterate_succ_apply _ l'.1 R
            rw [hiter]
        rw [h0, htail]; omega
  have hres := hgen L (bvnPad Y L M) hpad.2.1 hpad.2.2
  exact ⟨hres.1, fun a j => by unfold bvnDecomp; rw [← hres.2 a j]; exact hpad.1 a j⟩

/-! # Section 3: Generalized dyadic colony marking and expected colony count -/

private def colIntervalLoad (H μ_hi ϱ : ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
    load v g i

private def colMarkTable (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
  Nat.rec
    (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
    (fun rem prev r' v g p =>
      if r' ≤ rem then prev r' v g p
      else
        let j := ϱ - (rem + 1)
        decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
        prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
        (List.finRange E).any fun e =>
          let s := stepOf e
          if 1 ≤ s ∧ s ≤ rem + 1 then
            let g' : Fin (2 ^ μ_hi) :=
              ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
            let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
            (List.range (2 ^ s)).any fun q =>
              let p' := ((p <<< s) ^^^ q) ^^^ τs
              (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
              (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
          else false)

private def colMark (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
  colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p

private def colDepth (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
  ((List.range (ϱ + 1)).find? fun j =>
    !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
      ((αPerm i).1 >>> (ϱ - j))).getD ϱ

private lemma colMarkTable_stable {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (thresh : ℝ)
    (rem₁ rem₂ r' : ℕ) (h1 : r' ≤ rem₁) (h2 : rem₁ ≤ rem₂) (v : Fin H) (g : Fin (2 ^ μ_hi)) (p : ℕ) :
    colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem₂ r' v g p =
    colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem₁ r' v g p := by
  induction rem₂ with
  | zero =>
    have h0 : rem₁ = 0 := by omega
    subst h0; rfl
  | succ rem ih =>
    by_cases hEq : rem₁ = rem + 1
    · subst hEq; rfl
    · have hle : rem₁ ≤ rem := by omega
      change (if r' ≤ rem then _ else _) = _
      rw [if_pos (by omega)]
      exact ih hle

private lemma colMark_eq_table {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (thresh : ℝ)
    {j : ℕ} (hj : j ≤ ϱ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (p : ℕ) :
    colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p =
    colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (ϱ - j) (ϱ - j) v g p := by
  unfold colMark
  exact colMarkTable_stable src dst shiftHi shiftLo stepOf αPerm load thresh (ϱ - j) ϱ (ϱ - j) le_rfl (by omega) v g p

private lemma colMark_iff {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (thresh : ℝ)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) {j : ℕ} (hj : j ≤ ϱ) (p : ℕ) :
    colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p = true ↔
      colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh ∨
      (j < ϱ ∧ (colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g (j + 1) (2 * p) = true ∨
                colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g (j + 1) (2 * p + 1) = true)) ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true) ∨
         (dst e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true))) := by
  rw [colMark_eq_table src dst shiftHi shiftLo stepOf αPerm load thresh hj]
  cases hrem : ϱ - j with
  | zero =>
    have hjEq : j = ϱ := by omega
    subst hjEq
    have h0 : colMarkTable H E μ_hi j src dst shiftHi shiftLo stepOf αPerm load thresh 0 0 v g p =
        decide (colIntervalLoad H μ_hi j αPerm load v g j p > thresh) := rfl
    rw [h0]
    simp only [decide_eq_true_eq, lt_self_iff_false, false_and, false_or]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨e, hjs, _⟩)
      · exact h
      · have := hstep e; omega
  | succ rem =>
    have hjlt : j < ϱ := by omega
    have hrem_eq : ϱ - (rem + 1) = j := by omega
    have hsucc : colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (rem + 1) (rem + 1) v g p =
        (decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
        colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem rem v g (2 * p) ||
        colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem rem v g (2 * p + 1) ||
        (List.finRange E).any fun e =>
          let s := stepOf e
          if 1 ≤ s ∧ s ≤ rem + 1 then
            let g' : Fin (2 ^ μ_hi) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
            let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
            (List.range (2 ^ s)).any fun q =>
              let p' := ((p <<< s) ^^^ q) ^^^ τs
              (decide (src e = v) && colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - s) (dst e) g' p') ||
              (decide (dst e = v) && colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - s) (src e) g' p')
          else false) := by
      show (if rem + 1 ≤ rem then _ else _) = _
      rw [if_neg (by omega), hrem_eq]; rfl
    rw [hsucc]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
    have hchild : ∀ c,
        colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem rem v g c =
        colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g (j + 1) c := fun c => by
      rw [colMark_eq_table src dst shiftHi shiftLo stepOf αPerm load thresh (by omega : j + 1 ≤ ϱ)]
      have : ϱ - (j + 1) = rem := by omega
      rw [this]
    rw [hchild (2 * p), hchild (2 * p + 1)]
    have hedg : (∃ e : Fin E, (if 1 ≤ stepOf e ∧ stepOf e ≤ rem + 1 then
        (List.range (2 ^ stepOf e)).any (fun q =>
          let g' : Fin (2 ^ μ_hi) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
          let p' := ((p <<< stepOf e) ^^^ q) ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))
          (decide (src e = v) && colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - stepOf e) (dst e) g' p') ||
          (decide (dst e = v) && colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - stepOf e) (src e) g' p'))
        else false) = true) ↔
        (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
          (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
          ((src e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
              ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true) ∨
           (dst e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
              ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true))) := by
      constructor
      · rintro ⟨e, he⟩
        have hs1 : 1 ≤ stepOf e := hstep e
        split_ifs at he with hcond
        · have hjs : j + stepOf e ≤ ϱ := by omega
          simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at he
          rcases he with ⟨r, hr, hside⟩
          set τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e))
          set q := ((p <<< stepOf e) ^^^ r) ^^^ τs
          have hqp : (q ^^^ τs) >>> stepOf e = p := by
            dsimp only [q]
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.shiftRight_xor_distrib,
              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hr,
              Nat.xor_zero, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]
          have htbl : ∀ u g' p',
              colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - stepOf e) u g' p' =
              colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh u g' (j + stepOf e) p' := fun u g' p' => by
            rw [colMark_eq_table src dst shiftHi shiftLo stepOf αPerm load thresh hjs]
            have hrEq : ϱ - (j + stepOf e) = rem + 1 - stepOf e := by omega
            rw [hrEq]
            exact colMarkTable_stable src dst shiftHi shiftLo stepOf αPerm load thresh
              (rem + 1 - stepOf e) rem (rem + 1 - stepOf e) le_rfl (by omega) u g' p'
          rw [htbl, htbl] at hside
          exact ⟨e, hjs, q, hqp, hside⟩
      · rintro ⟨e, hjs, q, hqp, hside⟩
        refine ⟨e, ?_⟩
        have hs1 : 1 ≤ stepOf e := hstep e
        rw [if_pos (by omega)]
        simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        set τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e))
        set r := (q ^^^ τs) % 2 ^ stepOf e
        refine ⟨r, Nat.mod_lt _ (by positivity), ?_⟩
        have hqEq : ((p <<< stepOf e) ^^^ r) ^^^ τs = q := by
          have h1 : (p <<< stepOf e) ^^^ r = q ^^^ τs := by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
            by_cases hb : b < stepOf e
            · simp [hb, show ¬ stepOf e ≤ b by omega]
            · have hge : stepOf e ≤ b := by omega
              simp [hb, hge, ← hqp, Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
          rw [h1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have htbl : ∀ u g' p',
            colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh rem (rem + 1 - stepOf e) u g' p' =
            colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh u g' (j + stepOf e) p' := fun u g' p' => by
          rw [colMark_eq_table src dst shiftHi shiftLo stepOf αPerm load thresh hjs]
          have hrEq : ϱ - (j + stepOf e) = rem + 1 - stepOf e := by omega
          rw [hrEq]
          exact colMarkTable_stable src dst shiftHi shiftLo stepOf αPerm load thresh
            (rem + 1 - stepOf e) rem (rem + 1 - stepOf e) le_rfl (by omega) u g' p'
        rw [hqEq, htbl, htbl]; exact hside
    rw [hedg]
    constructor
    · rintro (((h1 | h2) | h3) | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hjlt, Or.inl h2⟩)
      · exact Or.inr (Or.inl ⟨hjlt, Or.inr h3⟩)
      · exact Or.inr (Or.inr h4)
    · rintro (h1 | ⟨_, h2 | h3⟩ | h4)
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4

private lemma colDepth_spec {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (hα_xor : ∀ i₁ i₂ : Fin (2 ^ ϱ),
      (αPerm ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 = (αPerm i₁).1 ^^^ (αPerm i₂).1)
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (thresh : ℝ)
    (hleaf : ∀ v g i, load v g i ≤ thresh) :
    (∀ v g i,
      let j := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g i
      j ≤ ϱ ∧
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j
        ((αPerm i).1 >>> (ϱ - j)) = false ∧
      colIntervalLoad H μ_hi ϱ (fun x => αPerm x) load v g j ((αPerm i).1 >>> (ϱ - j)) ≤ thresh ∧
      ∀ j' < j, colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j'
        ((αPerm i).1 >>> (ϱ - j')) = true) ∧
    (∀ (e : Fin E) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)),
      let g' : Fin (2 ^ μ_hi) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
      let j₁ := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (src e) g i
      let j₂ := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (dst e) g' i'
      j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e) := by
  have hleaf_unmarked : ∀ v g i,
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g ϱ
        ((αPerm i).1 >>> (ϱ - ϱ)) = false := by
    intro v g i
    by_contra hne
    have ht := Bool.eq_true_of_not_eq_false hne
    rw [colMark_iff src dst shiftHi shiftLo stepOf hstep _ load thresh v g le_rfl] at ht
    rcases ht with hinit | ⟨hlt, _⟩ | ⟨e, hjs, _⟩
    · have hload_eq : colIntervalLoad H μ_hi ϱ (fun x => αPerm x) load v g ϱ
          ((αPerm i).1 >>> (ϱ - ϱ)) = load v g i := by
        unfold colIntervalLoad
        simp only [Nat.sub_self, Nat.shiftRight_zero]
        rw [Finset.sum_eq_single i]
        · intro x hx hxi
          have hEq := (Finset.mem_filter.mp hx).2
          exact absurd (αPerm.injective (Fin.ext hEq)) hxi
        · intro hm
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (rfl : (αPerm i).1 = (αPerm i).1)⟩) hm
      linarith [hleaf v g i]
    · omega
    · have := hstep e; omega
  have h1 : ∀ v g i,
      let j := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g i
      j ≤ ϱ ∧
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j
        ((αPerm i).1 >>> (ϱ - j)) = false ∧
      colIntervalLoad H μ_hi ϱ (fun x => αPerm x) load v g j ((αPerm i).1 >>> (ϱ - j)) ≤ thresh ∧
      ∀ j' < j, colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j'
        ((αPerm i).1 >>> (ϱ - j')) = true := by
    intro v g i
    set pred : ℕ → Bool := fun j =>
      !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j
        ((αPerm i).1 >>> (ϱ - j))
    have hpredϱ : pred ϱ = true := by
      dsimp only [pred]; rw [hleaf_unmarked v g i]; rfl
    have hne : (List.range (ϱ + 1)).find? pred ≠ none := by
      intro hnone
      have := List.find?_eq_none.mp hnone ϱ (List.mem_range.mpr (Nat.lt_succ_self ϱ))
      rw [hpredϱ] at this; exact absurd rfl this
    obtain ⟨j, hjFind⟩ := Option.ne_none_iff_exists'.mp hne
    have hj_eq : colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g i = j := by
      unfold colDepth; change ((List.range (ϱ + 1)).find? pred).getD ϱ = j; rw [hjFind]; rfl
    rw [hj_eq]
    have hj_le : j ≤ ϱ := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hjFind))
    have hj_f : colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j
        ((αPerm i).1 >>> (ϱ - j)) = false := by
      have hp := List.find?_some hjFind
      simpa [pred] using hp
    have hload_le : colIntervalLoad H μ_hi ϱ (fun x => αPerm x) load v g j ((αPerm i).1 >>> (ϱ - j)) ≤ thresh := by
      by_contra hgt; push Not at hgt
      have htr : colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh v g j
          ((αPerm i).1 >>> (ϱ - j)) = true :=
        (colMark_iff src dst shiftHi shiftLo stepOf hstep _ load thresh v g hj_le _).mpr (Or.inl hgt)
      rw [hj_f] at htr; exact Bool.false_ne_true htr
    refine ⟨hj_le, hj_f, hload_le, fun j' hj' => ?_⟩
    obtain ⟨_, xs, ys, hcat, hxs⟩ := List.find?_eq_some_iff_append.mp hjFind
    have hlen : xs.length = j := by
      have hlt' : xs.length < (List.range (ϱ + 1)).length := by
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_cons, List.length_range] at this ⊢; omega
      have hget := congrArg (fun l => l[xs.length]?) hcat
      rw [List.getElem?_range (by simpa [List.length_range] using hlt')] at hget
      simp at hget; exact hget
    have hget := congrArg (fun l => l[j']?) hcat
    rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at hget
    have hf := hxs j' (List.mem_of_getElem? hget.symm)
    simpa [pred] using hf
  refine ⟨h1, fun e g i => ?_⟩
  set g' : Fin (2 ^ μ_hi) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
  set i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
  set j₁ := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (src e) g i
  set j₂ := colDepth H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (dst e) g' i'
  have ha1 := h1 (src e) g i
  have ha2 := h1 (dst e) g' i'
  have hα_xor' : (αPerm i').1 = (αPerm i).1 ^^^ (αPerm (shiftLo e)).1 := hα_xor i (shiftLo e)
  constructor
  · by_contra hgt; push Not at hgt
    have hmk1 := ha1.2.2.2 (j₂ + stepOf e) hgt
    have hmk2 : colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (dst e) g' j₂
        ((αPerm i').1 >>> (ϱ - j₂)) = true := by
      rw [colMark_iff src dst shiftHi shiftLo stepOf hstep _ load thresh (dst e) g' ha2.1]
      right; right
      refine ⟨e, by omega, (αPerm i).1 >>> (ϱ - (j₂ + stepOf e)), ?_, Or.inr ⟨rfl, ?_⟩⟩
      · rw [← Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add,
          show ϱ - (j₂ + stepOf e) + stepOf e = ϱ - j₂ by omega, hα_xor']
      · have hg_back : (⟨g'.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g'.2 (shiftHi e).2⟩ : Fin (2 ^ μ_hi)) = g := by
          ext; simp [g']
        rw [hg_back]; exact hmk1
    rw [ha2.2.1] at hmk2; exact Bool.false_ne_true hmk2
  · by_contra hgt; push Not at hgt
    have hmk2 := ha2.2.2.2 (j₁ + stepOf e) hgt
    have hmk1 : colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun x => αPerm x) load thresh (src e) g j₁
        ((αPerm i).1 >>> (ϱ - j₁)) = true := by
      rw [colMark_iff src dst shiftHi shiftLo stepOf hstep _ load thresh (src e) g ha1.1]
      right; right
      refine ⟨e, by omega, (αPerm i').1 >>> (ϱ - (j₁ + stepOf e)), ?_, Or.inl ⟨rfl, hmk2⟩⟩
      rw [← Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add,
        show ϱ - (j₁ + stepOf e) + stepOf e = ϱ - j₁ by omega, hα_xor',
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [ha1.2.1] at hmk1; exact Bool.false_ne_true hmk1

/-- Binary-tree counting lemma: in a dyadic tree of height `ϱ` where all leaves at depth `ϱ` are
unmarked, the number of distinct maximal unmarked intervals is at most `1 + #(marked nodes)`. -/
private lemma dyadic_unmarked_le_one_add_marked (ϱ : ℕ) (mark : ℕ → ℕ → Bool)
    (_hleaf : ∀ p < 2 ^ ϱ, mark ϱ p = false) :
    let depth (x : Fin (2 ^ ϱ)) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j => !mark j (x.1 >>> (ϱ - j))).getD ϱ
    (Finset.univ.image fun x : Fin (2 ^ ϱ) => (depth x, x.1 >>> (ϱ - depth x))).card ≤
      1 + ∑ j : Fin (ϱ + 1), ∑ p : Fin (2 ^ j.1), cond (mark j.1 p.1) 1 0 := by
  intro depth
  -- Prove stronger subtree bound by induction on `rem = ϱ - j`
  have hsub : ∀ (rem j p : ℕ), j + rem = ϱ → p < 2 ^ j →
      let S := (Finset.univ.filter fun x : Fin (2 ^ ϱ) => x.1 >>> rem = p).image
        (fun x => (depth x, x.1 >>> (ϱ - depth x)))
      let M := ∑ k ∈ Finset.range (rem + 1),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ (j + k)) => q.1 >>> k = p),
          cond (mark (j + k) q.1) 1 0
      (∀ j' < j, mark j' (p >>> (j - j')) = true) → S.card ≤ 1 + M := by
    intro rem
    induction rem with
    | zero =>
      intro j p hj hp S M _
      have hjEq : j = ϱ := by omega
      subst j
      have hcard : S.card ≤ 1 := by
        dsimp only [S]
        have hsub1 : (Finset.univ.filter fun x : Fin (2 ^ ϱ) => x.1 >>> 0 = p) ⊆ {⟨p, hp⟩} := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.shiftRight_zero] at hx
          exact Finset.mem_singleton.mpr (Fin.ext hx)
        exact le_trans Finset.card_image_le (le_trans (Finset.card_le_card hsub1) (by simp))
      omega
    | succ rem ih =>
      intro j p hj hp S M hanc
      by_cases hmk : mark j p = false
      · -- Every `x` in this subtree has `depth x = j`, so `S.card ≤ 1`!
        have hdepth_eq : ∀ x : Fin (2 ^ ϱ), x.1 >>> (rem + 1) = p → depth x = j := by
          intro x hx
          have hsh : x.1 >>> (ϱ - j) = p := by rwa [show ϱ - j = rem + 1 by omega]
          have hanc' : ∀ j' < j, mark j' (x.1 >>> (ϱ - j')) = true := fun j' hj' => by
            have hdiv : x.1 >>> (ϱ - j') = p >>> (j - j') := by
              rw [← hsh, ← Nat.shiftRight_add, show ϱ - j + (j - j') = ϱ - j' by omega]
            rw [hdiv]; exact hanc j' hj'
          set pred : ℕ → Bool := fun j' => !mark j' (x.1 >>> (ϱ - j'))
          have hne : (List.range (ϱ + 1)).find? pred ≠ none := by
            intro hn
            have := List.find?_eq_none.mp hn j (List.mem_range.mpr (by omega))
            simp [pred, hsh, hmk] at this
          obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
          have hdeq : depth x = d := by unfold depth; change ((List.range (ϱ + 1)).find? pred).getD ϱ = d; rw [hd]; rfl
          rw [hdeq]
          have hpred_d := List.find?_some hd
          have hmd : mark d (x.1 >>> (ϱ - d)) = false := by simpa [pred] using hpred_d
          have hge : j ≤ d := by
            by_contra hlt; push Not at hlt
            have := hanc' d hlt; rw [hmd] at this; exact Bool.false_ne_true this
          have hle : d ≤ j := by
            by_contra hgt; push Not at hgt
            obtain ⟨_, xs, ys, hcat, hxs⟩ := List.find?_eq_some_iff_append.mp hd
            have hlen : xs.length = d := by
              have hlt' : xs.length < (List.range (ϱ + 1)).length := by
                have := congrArg List.length hcat
                simp only [List.length_append, List.length_cons, List.length_range] at this ⊢; omega
              have hget := congrArg (fun l => l[xs.length]?) hcat
              rw [List.getElem?_range (by simpa [List.length_range] using hlt')] at hget
              simp at hget; exact hget
            have hget := congrArg (fun l => l[j]?) hcat
            rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at hget
            have hf := hxs j (List.mem_of_getElem? hget.symm)
            simp [pred, hsh, hmk] at hf
          omega
        have hsub1 : S ⊆ {(j, p)} := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          have hxsh := (Finset.mem_filter.mp hx).2
          have hd := hdepth_eq x hxsh
          simp only [Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨hd, by rw [hd, show ϱ - j = rem + 1 by omega]; exact hxsh⟩
        exact le_trans (Finset.card_le_card hsub1) (by simp)
      · have hmk_t : mark j p = true := Bool.eq_true_of_not_eq_false hmk
        have hanc_child : ∀ (b : ℕ), b < 2 → ∀ j' < j + 1, mark j' ((2 * p + b) >>> (j + 1 - j')) = true := by
          intro b hb j' hj'
          by_cases hEq : j' = j
          · subst hEq; simp only [Nat.add_sub_cancel_left, Nat.shiftRight_succ, Nat.shiftRight_zero,
              show (2 * p + b) / 2 = p by omega]; exact hmk_t
          · have hlt : j' < j := by omega
            have hsh : (2 * p + b) >>> (j + 1 - j') = p >>> (j - j') := by
              rw [show j + 1 - j' = 1 + (j - j') by omega, Nat.shiftRight_add,
                Nat.shiftRight_succ, Nat.shiftRight_zero, show (2 * p + b) / 2 = p by omega]
            rw [hsh]; exact hanc j' hlt
        have hL := ih (j + 1) (2 * p) (by omega) (by rw [pow_succ]; omega) (hanc_child 0 (by omega))
        have hR := ih (j + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega) (hanc_child 1 (by omega))
        -- Split `S` into left and right children
        have hS_sub : S ⊆
            ((Finset.univ.filter fun x : Fin (2 ^ ϱ) => x.1 >>> rem = 2 * p).image
              (fun x => (depth x, x.1 >>> (ϱ - depth x)))) ∪
            ((Finset.univ.filter fun x : Fin (2 ^ ϱ) => x.1 >>> rem = 2 * p + 1).image
              (fun x => (depth x, x.1 >>> (ϱ - depth x)))) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          have hxsh : x.1 >>> (rem + 1) = p := (Finset.mem_filter.mp hx).2
          have hdiv : (x.1 >>> rem) / 2 = p := by
            rw [← Nat.shiftRight_succ, ← hxsh]
          have hcases : x.1 >>> rem = 2 * p ∨ x.1 >>> rem = 2 * p + 1 := by omega
          rcases hcases with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
        have hM_eq : M = 1 +
            (∑ k ∈ Finset.range (rem + 1),
              ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ (j + 1 + k)) => q.1 >>> k = 2 * p),
                cond (mark (j + 1 + k) q.1) 1 0) +
            (∑ k ∈ Finset.range (rem + 1),
              ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ (j + 1 + k)) => q.1 >>> k = 2 * p + 1),
                cond (mark (j + 1 + k) q.1) 1 0) := by
          dsimp only [M]
          rw [Finset.sum_range_succ']
          have h0 : (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ (j + 0)) => q.1 >>> 0 = p),
              cond (mark (j + 0) q.1) 1 0) = 1 := by
            rw [Finset.sum_eq_single ⟨p, by simpa using hp⟩]
            · simp [hmk_t]
            · intro q hq hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.shiftRight_zero] at hq
              exact absurd (Fin.ext hq) hne
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm
          rw [h0, add_comm _ 1, add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have heq_exp : j + (k + 1) = j + 1 + k := by omega
          have hsplit : ∀ (q : Fin (2 ^ (j + 1 + k))),
              q.1 >>> (k + 1) = p ↔ q.1 >>> k = 2 * p ∨ q.1 >>> k = 2 * p + 1 := fun q => by
            rw [Nat.shiftRight_succ]; omega
          have hdisj : Disjoint
              (Finset.univ.filter (fun q : Fin (2 ^ (j + 1 + k)) => q.1 >>> k = 2 * p))
              (Finset.univ.filter (fun q : Fin (2 ^ (j + 1 + k)) => q.1 >>> k = 2 * p + 1)) := by
            rw [Finset.disjoint_left]; intro q h1 h2
            have ha := (Finset.mem_filter.mp h1).2
            have hb := (Finset.mem_filter.mp h2).2; omega
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_bij'
            (fun q _ => ⟨q.1, heq_exp ▸ q.2⟩)
            (fun q _ => ⟨q.1, heq_exp.symm ▸ q.2⟩)
            (fun q hq => by
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact (hsplit ⟨q.1, heq_exp ▸ q.2⟩).mp hq)
            (fun q hq => by
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact (hsplit q).mpr hq)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun q _ => by dsimp only; congr 2)
        have hScard := le_trans (Finset.card_le_card hS_sub) (Finset.card_union_le _ _)
        omega
  have hroot := hsub ϱ 0 0 (by omega) (by norm_num) (fun j' hj' => by omega)
  have hS_eq : (Finset.univ.filter fun x : Fin (2 ^ ϱ) => x.1 >>> ϱ = 0) = Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.2]
  have hM_eq : (∑ k ∈ Finset.range (ϱ + 1),
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ (0 + k)) => q.1 >>> k = 0),
        cond (mark (0 + k) q.1) 1 0) =
      ∑ j : Fin (ϱ + 1), ∑ p : Fin (2 ^ j.1), cond (mark j.1 p.1) 1 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : (Finset.univ.filter fun q : Fin (2 ^ (0 + j.1)) => q.1 >>> j.1 = 0) = Finset.univ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by simpa [Nat.zero_add] using q.2 : q.1 < 2 ^ j.1)]
    rw [hf]
    refine Finset.sum_bij' (fun q _ => ⟨q.1, by simpa [Nat.zero_add] using q.2⟩)
      (fun p _ => ⟨p.1, by simp⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by simp)
  rw [hS_eq, hM_eq] at hroot
  exact hroot

private lemma min_add_le_add_min {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    min (a + b) m ≤ min a m + min b m := by
  rcases le_total a m with h1 | h1 <;> rcases le_total b m with h2 | h2 <;>
    simp [min_def] at * <;> split_ifs <;> linarith

private lemma min_sum_le_sum_min {ι : Type*} (S : Finset ι) (f : ι → ℝ) (m : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hm : 0 ≤ m) :
    min (∑ x ∈ S, f x) m ≤ ∑ x ∈ S, min (f x) m := by
  induction S using Finset.induction_on with
  | empty => simp [min_eq_left hm]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hfS : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have h1 := min_add_le_add_min hfa hfS hm
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    linarith

private lemma expected_initMark_le {H μ_hi ϱ : ℕ} (hϱ : 1 ≤ ϱ)
    (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ)))
    (hcoll : ∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
      ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
        (αPerm α i₁).1 >>> (ϱ - j) = (αPerm α i₂).1 >>> (ϱ - j)).card : ℝ) /
        ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹)
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (hnn : ∀ v g i, 0 ≤ load v g i)
    (B A : ℝ) (hB : 0 < B) (hA : 2 ≤ A)
    (hload_le : ∀ v g i, load v g i ≤ B)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) (j : ℕ) (hj : j ≤ ϱ) :
    (∑ α : Fin (2 ^ ϱ - 1),
      ((Finset.univ.filter fun p : Fin (2 ^ j) =>
        colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ)) /
      ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
      2 * ((∑ i : Fin (2 ^ ϱ), load v g i) / (A * B)) ^ 2 * ((2 ^ j : ℝ)⁻¹) := by
  have hAB_pos : 0 < A * B := mul_pos (by linarith) hB
  have hden_pos : (0 : ℝ) < ((2 ^ ϱ - 1 : ℕ) : ℝ) := by
    have : 1 < 2 ^ ϱ := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast (by omega : 0 < 2 ^ ϱ - 1)
  let l (i : Fin (2 ^ ϱ)) : ℝ := load v g i / (A * B)
  have hl_nn : ∀ i, 0 ≤ l i := fun i => div_nonneg (hnn v g i) (le_of_lt hAB_pos)
  have hl_half : ∀ i, l i ≤ 1 / 2 := fun i => by
    dsimp only [l]; rw [div_le_iff₀ hAB_pos]; nlinarith [hload_le v g i]
  have hpt : ∀ α : Fin (2 ^ ϱ - 1),
      ((Finset.univ.filter fun p : Fin (2 ^ j) =>
        colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ) ≤
        2 * ∑ i : Fin (2 ^ ϱ), ∑ i' ∈ Finset.univ.erase i,
          if (αPerm α i).1 >>> (ϱ - j) = (αPerm α i').1 >>> (ϱ - j) then l i * l i' else 0 := by
    intro α
    have hheavy : ∀ p : Fin (2 ^ j),
        colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B →
        (1 / 2 : ℝ) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1),
            ∑ i' ∈ (Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm α i').1 >>> (ϱ - j) = p.1)).erase i,
              l i * l i' := by
      intro p hp
      set bucket := Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1)
      set S := ∑ i ∈ bucket, l i
      have hS_gt1 : 1 < S := by
        dsimp only [S, l]; rw [← Finset.sum_div, one_lt_div hAB_pos]; exact hp
      have hsq_split : S ^ 2 = (∑ i ∈ bucket, (l i) ^ 2) + ∑ i ∈ bucket, ∑ i' ∈ bucket.erase i, l i * l i' := by
        dsimp only [S]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.add_sum_erase bucket (fun i' => l i * l i') hi, sq]
      have hdiag_le : ∑ i ∈ bucket, (l i) ^ 2 ≤ (1 / 2 : ℝ) * S := by
        dsimp only [S]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => by nlinarith [hl_nn i, hl_half i]
      nlinarith
    have hsum_buckets :
        ((Finset.univ.filter fun p : Fin (2 ^ j) =>
          colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ) ≤
          2 * ∑ p : Fin (2 ^ j),
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1),
              ∑ i' ∈ (Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm α i').1 >>> (ϱ - j) = p.1)).erase i,
                l i * l i' := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_one]
      calc ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 ^ j) =>
              colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B), (1 : ℝ)
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ j) =>
              colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B),
              2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1),
                ∑ i' ∈ (Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm α i').1 >>> (ϱ - j) = p.1)).erase i,
                  l i * l i' :=
            Finset.sum_le_sum fun p hp => by linarith [hheavy p (Finset.mem_filter.mp hp).2]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun p =>
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
              Finset.sum_nonneg fun i' _ => mul_nonneg (hl_nn i) (hl_nn i'))
    have hmap : ∀ i : Fin (2 ^ ϱ), (αPerm α i).1 >>> (ϱ - j) < 2 ^ j := fun i => by
      rw [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ ϱ = 2 ^ (ϱ - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
      exact Nat.div_lt_of_lt_mul (by linarith [(αPerm α i).2])
    have hreidx :
        ∑ p : Fin (2 ^ j),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1),
            ∑ i' ∈ (Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm α i').1 >>> (ϱ - j) = p.1)).erase i,
              l i * l i' =
        ∑ i : Fin (2 ^ ϱ), ∑ i' ∈ Finset.univ.erase i,
          if (αPerm α i).1 >>> (ϱ - j) = (αPerm α i').1 >>> (ϱ - j) then l i * l i' else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i : Fin (2 ^ ϱ) => (⟨(αPerm α i).1 >>> (ϱ - j), hmap i⟩ : Fin (2 ^ j)))
        (f := fun i => ∑ i' ∈ Finset.univ.erase i,
          if (αPerm α i).1 >>> (ϱ - j) = (αPerm α i').1 >>> (ϱ - j) then l i * l i' else 0)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hfeq : Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm α i).1 >>> (ϱ - j) = p.1) =
          Finset.univ.filter (fun i : Fin (2 ^ ϱ) =>
            (⟨(αPerm α i).1 >>> (ϱ - j), hmap i⟩ : Fin (2 ^ j)) = p) := by
        ext i; simp [Fin.ext_iff]
      rw [hfeq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hip : (αPerm α i).1 >>> (ϱ - j) = p.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i'; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hip, Fin.ext_iff, eq_comm]; tauto
    rw [← hreidx]; exact hsum_buckets
  calc (∑ α : Fin (2 ^ ϱ - 1),
          ((Finset.univ.filter fun p : Fin (2 ^ j) =>
            colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ)) /
        ((2 ^ ϱ - 1 : ℕ) : ℝ)
      ≤ (∑ α : Fin (2 ^ ϱ - 1), 2 * ∑ i : Fin (2 ^ ϱ), ∑ i' ∈ Finset.univ.erase i,
          if (αPerm α i).1 >>> (ϱ - j) = (αPerm α i').1 >>> (ϱ - j) then l i * l i' else 0) /
          ((2 ^ ϱ - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun α _ => hpt α) (le_of_lt hden_pos)
    _ = 2 * ∑ i : Fin (2 ^ ϱ), ∑ i' ∈ Finset.univ.erase i,
          (l i * l i') *
            (((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
              (αPerm α i).1 >>> (ϱ - j) = (αPerm α i').1 >>> (ϱ - j)).card : ℝ) /
              ((2 ^ ϱ - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
        congr 1; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm, mul_div_assoc]
    _ ≤ 2 * ∑ i : Fin (2 ^ ϱ), ∑ i' ∈ Finset.univ.erase i, (l i * l i') * ((2 ^ j : ℝ)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' hi' => ?_
        exact mul_le_mul_of_nonneg_left
          (hcoll j hj i i' (Finset.mem_erase.mp hi').1.symm)
          (mul_nonneg (hl_nn i) (hl_nn i'))
    _ ≤ 2 * ((∑ i : Fin (2 ^ ϱ), load v g i) / (A * B)) ^ 2 * ((2 ^ j : ℝ)⁻¹) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simp_rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsq : ((∑ i : Fin (2 ^ ϱ), load v g i) / (A * B)) ^ 2 =
            ∑ i : Fin (2 ^ ϱ), ∑ i' : Fin (2 ^ ϱ), l i * l i' := by
          rw [Finset.sum_div, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hsq]
        exact Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            (fun i' _ _ => mul_nonneg (hl_nn i) (hl_nn i'))

/-- Parent interval load dominates child interval load when loads are nonnegative. -/
private lemma colIntervalLoad_mono_parent {H μ_hi ϱ : ℕ}
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (hnn : ∀ v g i, 0 ≤ load v g i)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) {j : ℕ} (hj : j < ϱ) (p c : ℕ) (hc : c / 2 = p) :
    colIntervalLoad H μ_hi ϱ αPerm load v g (j + 1) c ≤
      colIntervalLoad H μ_hi ϱ αPerm load v g j p := by
  unfold colIntervalLoad
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [show ϱ - j = (ϱ - (j + 1)) + 1 by omega, Nat.shiftRight_add,
      Nat.shiftRight_succ, Nat.shiftRight_zero, hi, hc]
  · intro i _ _; exact hnn v g i

private lemma colMark_no_child_needed {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (hnn : ∀ v g i, 0 ≤ load v g i)
    (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) {j : ℕ} (hj : j ≤ ϱ) (p : ℕ) :
    colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p = true →
      colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true) ∨
         (dst e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true))) := by
  -- Induction on `rem = ϱ - j`
  suffices h : ∀ (rem j : ℕ), j + rem = ϱ → ∀ v g p,
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p = true →
      colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true) ∨
         (dst e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
            ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true))) by
    exact h (ϱ - j) j (by omega) v g p
  intro rem
  induction rem with
  | zero =>
    intro j hj' v g p hmk
    rw [colMark_iff src dst shiftHi shiftLo stepOf hstep αPerm load thresh v g (by omega)] at hmk
    rcases hmk with h1 | ⟨hlt, _⟩ | h3
    · exact Or.inl h1
    · omega
    · exact Or.inr h3
  | succ rem ih =>
    intro j hj' v g p hmk
    rw [colMark_iff src dst shiftHi shiftLo stepOf hstep αPerm load thresh v g (by omega)] at hmk
    rcases hmk with h1 | ⟨hlt, hch⟩ | h3
    · exact Or.inl h1
    · have hch_case : ∀ c, c / 2 = p →
          colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g (j + 1) c = true →
          colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh ∨
          (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
            (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
            ((src e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
                ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true) ∨
             (dst e = v ∧ colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
                ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q = true))) := by
        intro c hc hmc
        rcases ih (j + 1) (by omega) v g c hmc with hinit | ⟨e, hjs, q, hqc, hside⟩
        · left; exact lt_of_lt_of_le hinit (colIntervalLoad_mono_parent αPerm load hnn v g hlt p c hc)
        · right
          refine ⟨e, by omega, q / 2, ?_, ?_⟩
          · have hτ : (αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)) =
                ((αPerm (shiftLo e)).1 >>> (ϱ - (j + 1 + stepOf e))) / 2 := by
              rw [show ϱ - (j + stepOf e) = (ϱ - (j + 1 + stepOf e)) + 1 by omega,
                Nat.shiftRight_add, Nat.shiftRight_succ, Nat.shiftRight_zero]
            have hdiv2 : ∀ n : ℕ, n / 2 = n >>> 1 := fun n => by rw [Nat.shiftRight_succ, Nat.shiftRight_zero]
            have hq2 : (q / 2 ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + 1 + stepOf e))) / 2) =
                (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + 1 + stepOf e)))) / 2 := by
              rw [hdiv2, hdiv2, hdiv2, ← Nat.shiftRight_xor_distrib]
            rw [hτ, hq2, hdiv2, ← Nat.shiftRight_add,
              Nat.add_comm 1 (stepOf e), Nat.shiftRight_add, hqc, ← hdiv2, hc]
          · have hup : ∀ u g', colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh u g' (j + 1 + stepOf e) q = true →
                colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh u g' (j + stepOf e) (q / 2) = true := by
              intro u g' hmq
              rw [colMark_iff src dst shiftHi shiftLo stepOf hstep αPerm load thresh u g' (by omega)]
              right; left; refine ⟨by omega, ?_⟩
              have hqsplit : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
              rcases hqsplit with h0 | h1
              · left; rwa [show j + stepOf e + 1 = j + 1 + stepOf e by omega, ← h0]
              · right; rwa [show j + stepOf e + 1 = j + 1 + stepOf e by omega, ← h1]
            rcases hside with ⟨hsrc, hmq⟩ | ⟨hdst, hmq⟩
            · exact Or.inl ⟨hsrc, hup _ _ hmq⟩
            · exact Or.inr ⟨hdst, hup _ _ hmq⟩
      rcases hch with h0 | h1
      · exact hch_case (2 * p) (by omega) h0
      · exact hch_case (2 * p + 1) (by omega) h1
    · exact Or.inr h3

private lemma colMark_card_rec_clean {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ) (hnn : ∀ v g i, 0 ≤ load v g i) (thresh : ℝ)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) (j : ℕ) (hj : j ≤ ϱ) :
    (Finset.univ.filter fun p : Fin (2 ^ j) =>
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p.1 = true).card ≤
    (Finset.univ.filter fun p : Fin (2 ^ j) =>
      colIntervalLoad H μ_hi ϱ αPerm load v g j p.1 > thresh).card +
    (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
      (Finset.univ.filter fun q : Fin (2 ^ (j + stepOf e)) =>
        colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
          ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q.1 = true).card) +
    (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
      (Finset.univ.filter fun q : Fin (2 ^ (j + stepOf e)) =>
        colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
          ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q.1 = true).card) := by
  let S_init := Finset.univ.filter fun p : Fin (2 ^ j) =>
    colIntervalLoad H μ_hi ϱ αPerm load v g j p.1 > thresh
  let mapP (e : Fin E) (q : Fin (2 ^ (j + stepOf e))) : Fin (2 ^ j) :=
    ⟨(((q.1 ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e) % 2 ^ j),
      Nat.mod_lt _ (by positivity)⟩
  let S_src := (Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ)).biUnion fun e =>
    (Finset.univ.filter fun q : Fin (2 ^ (j + stepOf e)) =>
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (dst e)
        ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q.1 = true).image (mapP e)
  let S_dst := (Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ)).biUnion fun e =>
    (Finset.univ.filter fun q : Fin (2 ^ (j + stepOf e)) =>
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh (src e)
        ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e) q.1 = true).image (mapP e)
  have hsub :
      (Finset.univ.filter fun p : Fin (2 ^ j) =>
        colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j p.1 = true) ⊆
      (S_init ∪ S_src) ∪ S_dst := by
    intro p hp
    rcases colMark_no_child_needed src dst shiftHi shiftLo stepOf hstep αPerm load hnn thresh v g hj p.1
        (Finset.mem_filter.mp hp).2 with hinit | ⟨e, hjs, q, hqp, hside⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩))
    · have hτlt : (αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)) < 2 ^ (j + stepOf e) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ ϱ = 2 ^ (ϱ - (j + stepOf e)) * 2 ^ (j + stepOf e) := by
          rw [← pow_add, Nat.sub_add_cancel hjs]
        exact Nat.div_lt_of_lt_mul (by linarith [(αPerm (shiftLo e)).2])
      have hqlt : q < 2 ^ (j + stepOf e) := by
        have h1 : q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e))) < 2 ^ (j + stepOf e) := by
          have hdiv := Nat.div_add_mod (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) (2 ^ stepOf e)
          rw [← Nat.shiftRight_eq_div_pow, hqp] at hdiv
          have hmod := Nat.mod_lt (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) (by positivity : 0 < 2 ^ stepOf e)
          have hmul : 2 ^ stepOf e * (p.1 + 1) ≤ 2 ^ stepOf e * 2 ^ j := Nat.mul_le_mul_left _ p.2
          rw [pow_add, mul_comm (2 ^ j)]; linarith
        have hback : q = (q ^^^ ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e)))) ^^^
            ((αPerm (shiftLo e)).1 >>> (ϱ - (j + stepOf e))) := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hback]; exact Nat.xor_lt_two_pow h1 hτlt
      have hmap_eq : mapP e ⟨q, hqlt⟩ = p := by ext; simp only [mapP, hqp, Nat.mod_eq_of_lt p.2]
      rcases hside with ⟨hsrc, hmq⟩ | ⟨hdst, hmq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc, hjs⟩,
            Finset.mem_image.mpr ⟨⟨q, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq⟩, hmap_eq⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst, hjs⟩,
            Finset.mem_image.mpr ⟨⟨q, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq⟩, hmap_eq⟩⟩)
  calc _ ≤ ((S_init ∪ S_src) ∪ S_dst).card := Finset.card_le_card hsub
    _ ≤ S_init.card + S_src.card + S_dst.card := by
        have h1 := Finset.card_union_le (S_init ∪ S_src) S_dst
        have h2 := Finset.card_union_le S_init S_src
        omega
    _ ≤ _ := by
        gcongr
        · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

private lemma sum_Emark_le_twelve {H E μ_hi ϱ : ℕ}
    (src dst : Fin E → Fin H) (shiftHi : Fin E → Fin (2 ^ μ_hi)) (stepOf : Fin E → ℕ)
    (hwt_deg : ∀ v : Fin H,
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹) ≤ 1 / 8)
    (xVal : Fin H → Fin (2 ^ μ_hi) → ℝ) (hx_nn : ∀ v g, 0 ≤ xVal v g)
    (Emark : Fin H → Fin (2 ^ μ_hi) → ℕ → ℝ)
    (hE_nn : ∀ v g j, 0 ≤ Emark v g j)
    (hE_le : ∀ v g j, Emark v g j ≤ (2 ^ j : ℝ))
    (hE_rec : ∀ v g (j : ℕ), j ≤ ϱ →
      Emark v g j ≤ 2 * (xVal v g) ^ 2 * ((2 ^ j : ℝ)⁻¹) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
          Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
          Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e))) :
    ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), Emark v g j.1 ≤
      12 * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), xVal v g := by
  let W (v : Fin H) (g : Fin (2 ^ μ_hi)) (s : ℕ) : ℝ :=
    ∑ k ∈ Finset.range (ϱ + 1 - s), min (Emark v g (s + k)) (2 ^ k : ℝ)
  have hW_nn : ∀ v g s, 0 ≤ W v g s := fun v g s =>
    Finset.sum_nonneg fun k _ => le_min (hE_nn v g (s + k)) (by positivity)
  let Wsc (v : Fin H) (s : Fin (ϱ + 1)) : ℝ :=
    ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) * ∑ g : Fin (2 ^ μ_hi), W v g s.1
  let Wtilde (v : Fin H) : ℝ :=
    (Finset.univ : Finset (Fin (ϱ + 1))).sup' ⟨⟨0, Nat.zero_lt_succ ϱ⟩, Finset.mem_univ _⟩ (Wsc v)
  have hWtilde_nn : ∀ v, 0 ≤ Wtilde v := fun v => by
    have h0 : Wsc v ⟨0, Nat.zero_lt_succ ϱ⟩ ≤ Wtilde v := Finset.le_sup' (Wsc v) (Finset.mem_univ _)
    have h0_nn : 0 ≤ Wsc v ⟨0, Nat.zero_lt_succ ϱ⟩ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hW_nn v g 0)
    linarith
  have hWg_le : ∀ v g (s : Fin (ϱ + 1)),
      W v g s.1 ≤ 4 * Real.sqrt 2 * xVal v g * ((2 : ℝ) ^ ((s.1 : ℝ) / 2))⁻¹ +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + stepOf e ≤ ϱ),
          W (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + stepOf e ≤ ϱ),
          W (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) := by
    intro v g s
    have hterm : ∀ k ∈ Finset.range (ϱ + 1 - s.1),
        min (Emark v g (s.1 + k)) (2 ^ k : ℝ) ≤
          min (2 * (xVal v g) ^ 2 * ((2 ^ s.1 : ℝ)⁻¹) * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) +
          (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + k + stepOf e ≤ ϱ),
            min (Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e)) (2 ^ k : ℝ)) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + k + stepOf e ≤ ϱ),
            min (Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e)) (2 ^ k : ℝ)) := by
      intro k hk
      have hrec := hE_rec v g (s.1 + k) (by have := Finset.mem_range.mp hk; omega)
      rw [pow_add, mul_inv, ← mul_assoc] at hrec
      have h1 := min_le_min_right (2 ^ k : ℝ) hrec
      have hterm0 : (0 : ℝ) ≤ 2 * (xVal v g) ^ 2 * ((2 ^ s.1 : ℝ)⁻¹) * ((2 ^ k : ℝ)⁻¹) := by positivity
      have hsum1_nn : (0 : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + k + stepOf e ≤ ϱ),
          Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e) :=
        Finset.sum_nonneg fun _ _ => hE_nn _ _ _
      have hsum2_nn : (0 : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + k + stepOf e ≤ ϱ),
          Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e) :=
        Finset.sum_nonneg fun _ _ => hE_nn _ _ _
      have h2 := min_add_le_add_min (add_nonneg hterm0 hsum1_nn) hsum2_nn (by positivity : (0 : ℝ) ≤ 2 ^ k)
      have h3 := min_add_le_add_min hterm0 hsum1_nn (by positivity : (0 : ℝ) ≤ 2 ^ k)
      have h4 := min_sum_le_sum_min (Finset.univ.filter (fun e => src e = v ∧ s.1 + k + stepOf e ≤ ϱ))
        (fun e => Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e))
        (2 ^ k : ℝ) (fun _ _ => hE_nn _ _ _) (by positivity)
      have h5 := min_sum_le_sum_min (Finset.univ.filter (fun e => dst e = v ∧ s.1 + k + stepOf e ≤ ϱ))
        (fun e => Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e))
        (2 ^ k : ℝ) (fun _ _ => hE_nn _ _ _) (by positivity)
      linarith
    have hfirst :
        ∑ k ∈ Finset.range (ϱ + 1 - s.1),
          min (2 * (xVal v g) ^ 2 * ((2 ^ s.1 : ℝ)⁻¹) * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤
        4 * Real.sqrt 2 * xVal v g * ((2 : ℝ) ^ ((s.1 : ℝ) / 2))⁻¹ := by
      have hle := sum_min_dyadic_le_four_sqrt (2 * (xVal v g) ^ 2 * ((2 ^ s.1 : ℝ)⁻¹)) (by positivity) (ϱ + 1 - s.1)
      have hsq : Real.sqrt (2 * (xVal v g) ^ 2 * ((2 ^ s.1 : ℝ)⁻¹)) =
          Real.sqrt 2 * xVal v g * ((2 : ℝ) ^ ((s.1 : ℝ) / 2))⁻¹ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (hx_nn v g), Real.sqrt_inv]
        congr 1; congr 1
        rw [← Real.rpow_natCast (2 : ℝ) s.1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hsq] at hle; linarith
    have hsec : ∀ (pred : Fin E → Prop) [DecidablePred pred] (other : Fin E → Fin H),
        ∑ k ∈ Finset.range (ϱ + 1 - s.1),
          ∑ e ∈ Finset.univ.filter (fun e => pred e ∧ s.1 + k + stepOf e ≤ ϱ),
            min (Emark (other e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e)) (2 ^ k : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e => pred e ∧ s.1 + stepOf e ≤ ϱ),
          W (other e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) := by
      intro pred _ other
      have hite : ∀ k ∈ Finset.range (ϱ + 1 - s.1),
          ∑ e ∈ Finset.univ.filter (fun e => pred e ∧ s.1 + k + stepOf e ≤ ϱ),
            min (Emark (other e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + k + stepOf e)) (2 ^ k : ℝ) =
          ∑ e ∈ Finset.univ.filter (fun e => pred e ∧ s.1 + stepOf e ≤ ϱ),
            if k < ϱ + 1 - (s.1 + stepOf e) then
              min (Emark (other e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e + k)) (2 ^ k : ℝ)
            else 0 := by
        intro k _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun e _ => by rw [Nat.add_right_comm])
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hle⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
        · rintro ⟨⟨hp, h1⟩, h2⟩; exact ⟨hp, by omega⟩
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have hs_le : s.1 + stepOf e ≤ ϱ := (Finset.mem_filter.mp he).2.2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hsum_all := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib] at hsum_all
    rw [hsec (fun e => src e = v) dst, hsec (fun e => dst e = v) src] at hsum_all
    linarith
  have hWtilde_rec : ∀ v : Fin H,
      Wtilde v ≤ (4 * Real.sqrt 2 * ∑ g : Fin (2 ^ μ_hi), xVal v g) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde (dst e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde (src e)) := by
    intro v; apply Finset.sup'_le; intro s _
    have hxor_sum : ∀ (u : Fin H) (sh : Fin (2 ^ μ_hi)) (s' : ℕ),
        ∑ g : Fin (2 ^ μ_hi), W u ⟨g.1 ^^^ sh.1, Nat.xor_lt_two_pow g.2 sh.2⟩ s' =
          ∑ g : Fin (2 ^ μ_hi), W u g s' := fun u sh s' =>
      Finset.sum_bij' (fun g _ => ⟨g.1 ^^^ sh.1, Nat.xor_lt_two_pow g.2 sh.2⟩)
        (fun g _ => ⟨g.1 ^^^ sh.1, Nat.xor_lt_two_pow g.2 sh.2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun g _ => by ext; simp) (fun g _ => by ext; simp) (fun _ _ => rfl)
    have hWedge : ∀ (e : Fin E) (u : Fin H), s.1 + stepOf e ≤ ϱ →
        ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) * ∑ g : Fin (2 ^ μ_hi),
          W u ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) ≤
        ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde u := by
      intro e u hse
      rw [hxor_sum]
      have hpow : ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) * (((2 : ℝ) ^ (((s.1 + stepOf e : ℕ) : ℝ) / 2))⁻¹) ≤
          ((2 : ℝ) ^ (stepOf e / 16))⁻¹ := by
        have hadd : (((s.1 + stepOf e : ℕ) : ℝ) / 2) = (s.1 : ℝ) / 2 + (stepOf e : ℝ) / 2 := by push_cast; ring
        rw [hadd, Real.rpow_add (by positivity), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
        apply inv_anti₀ (by positivity)
        rw [← Real.rpow_natCast (2 : ℝ) (stepOf e / 16)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h16R : ((stepOf e / 16 : ℕ) : ℝ) * 2 ≤ (stepOf e : ℝ) := by
          exact_mod_cast (by omega : stepOf e / 16 * 2 ≤ stepOf e)
        linarith
      have hle_wt : Wsc u ⟨s.1 + stepOf e, by omega⟩ ≤ Wtilde u := Finset.le_sup' (Wsc u) (Finset.mem_univ _)
      calc ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) * ∑ g : Fin (2 ^ μ_hi), W u g (s.1 + stepOf e)
          = (((2 : ℝ) ^ ((s.1 : ℝ) / 2)) * (((2 : ℝ) ^ (((s.1 + stepOf e : ℕ) : ℝ) / 2))⁻¹)) *
              Wsc u ⟨s.1 + stepOf e, by omega⟩ := by
            dsimp only [Wsc]; rw [mul_assoc, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde u :=
            mul_le_mul hpow hle_wt (mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hW_nn u g _)) (by positivity)
    have hsum_g : ∑ g : Fin (2 ^ μ_hi), W v g s.1 ≤
        (∑ g : Fin (2 ^ μ_hi), 4 * Real.sqrt 2 * xVal v g * ((2 : ℝ) ^ ((s.1 : ℝ) / 2))⁻¹) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + stepOf e ≤ ϱ),
          ∑ g : Fin (2 ^ μ_hi), W (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + stepOf e ≤ ϱ),
          ∑ g : Fin (2 ^ μ_hi), W (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun (g : Fin (2 ^ μ_hi)) _ => hWg_le v g s
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have hc1 : ∑ g : Fin (2 ^ μ_hi),
          ∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + stepOf e ≤ ϱ),
            W (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + stepOf e ≤ ϱ),
            ∑ g : Fin (2 ^ μ_hi),
              W (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) :=
        Finset.sum_comm
      have hc2 : ∑ g : Fin (2 ^ μ_hi),
          ∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + stepOf e ≤ ϱ),
            W (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) =
          ∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + stepOf e ≤ ϱ),
            ∑ g : Fin (2 ^ μ_hi),
              W (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e) :=
        Finset.sum_comm
      rw [hc1, hc2] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left hsum_g (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((s.1 : ℝ) / 2))
    rw [mul_add, mul_add] at hmul
    have hbase_eq : ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) *
        (∑ g : Fin (2 ^ μ_hi), 4 * Real.sqrt 2 * xVal v g * ((2 : ℝ) ^ ((s.1 : ℝ) / 2))⁻¹) =
        4 * Real.sqrt 2 * ∑ g : Fin (2 ^ μ_hi), xVal v g := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hne : ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) ≠ 0 := by positivity
      field_simp [hne]
    have hsrc_le : ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) *
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ s.1 + stepOf e ≤ ϱ),
          ∑ g : Fin (2 ^ μ_hi), W (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) ≤
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde (dst e) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun e he => hWedge e (dst e) (Finset.mem_filter.mp he).2.2)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
          (fun e _ _ => mul_nonneg (by positivity) (hWtilde_nn (dst e))))
    have hdst_le : ((2 : ℝ) ^ ((s.1 : ℝ) / 2)) *
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ s.1 + stepOf e ≤ ϱ),
          ∑ g : Fin (2 ^ μ_hi), W (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (s.1 + stepOf e)) ≤
        ∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wtilde (src e) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun e he => hWedge e (src e) (Finset.mem_filter.mp he).2.2)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
          (fun e _ _ => mul_nonneg (by positivity) (hWtilde_nn (src e))))
    dsimp only [Wsc]; linarith
  have hsum_Wtilde := sum_le_two_mul_base_of_contraction src dst
    (fun e => ((2 : ℝ) ^ (stepOf e / 16))⁻¹) (fun _ => by positivity) hwt_deg
    Wtilde (fun v => 4 * Real.sqrt 2 * ∑ g : Fin (2 ^ μ_hi), xVal v g) hWtilde_nn hWtilde_rec
  have hLHS_eq : ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), Emark v g j.1 =
      ∑ v : Fin H, Wsc v ⟨0, Nat.zero_lt_succ ϱ⟩ := by
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [Wsc, W]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, Nat.sub_zero, Nat.zero_add]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => Emark v g k) (ϱ + 1)]
    exact Finset.sum_congr rfl fun k _ => (min_eq_left (hE_le v g k)).symm
  have h8sq2 : (8 * Real.sqrt 2 : ℝ) ≤ 12 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hX_nn : 0 ≤ ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), xVal v g :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun g _ => hx_nn v g
  calc ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), Emark v g j.1
      = ∑ v : Fin H, Wsc v ⟨0, Nat.zero_lt_succ ϱ⟩ := hLHS_eq
    _ ≤ ∑ v : Fin H, Wtilde v := Finset.sum_le_sum fun v _ => Finset.le_sup' (Wsc v) (Finset.mem_univ _)
    _ ≤ 2 * ∑ v : Fin H, (4 * Real.sqrt 2 * ∑ g : Fin (2 ^ μ_hi), xVal v g) := hsum_Wtilde
    _ = (8 * Real.sqrt 2) * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), xVal v g := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 12 * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), xVal v g := mul_le_mul_of_nonneg_right h8sq2 hX_nn

private lemma expected_colMark_count_le {H E μ_hi ϱ Δ D_full : ℕ}
    (hϱ : 1 ≤ ϱ) (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool)
    (shiftHi : Fin E → Fin (2 ^ μ_hi)) (shiftLo : Fin E → Fin (2 ^ ϱ))
    (hActDeg : ∀ v : Fin H,
      (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ)
    (hFullDeg : ∀ v : Fin H,
      (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full)
    (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ)))
    (hcoll : ∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
      ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
        (αPerm α i₁).1 >>> (ϱ - j) = (αPerm α i₂).1 >>> (ϱ - j)).card : ℝ) /
        ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹)
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (hnn : ∀ v g i, 0 ≤ load v g i)
    (B A : ℝ) (hB : 0 < B) (hA : 2 ≤ A)
    (hload_le : ∀ v g i, load v g i ≤ B) :
    let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
    let totalMarked (α : Fin (2 ^ ϱ - 1)) : ℕ :=
      ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), ∑ p : Fin (2 ^ j.1),
        cond (colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0
    (∑ α : Fin (2 ^ ϱ - 1), (totalMarked α : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
      (12 / (A * B)) * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ i : Fin (2 ^ ϱ), load v g i := by
  intro stepOf totalMarked
  have hstep : ∀ e, 1 ≤ stepOf e := fun e => le_trans (by omega) (edgeStep_ge_64 hΔ hD (isTeth e))
  have hAB_pos : 0 < A * B := mul_pos (by linarith) hB
  have hden_pos : (0 : ℝ) < ((2 ^ ϱ - 1 : ℕ) : ℝ) := by
    have : 1 < 2 ^ ϱ := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast (by omega : 0 < 2 ^ ϱ - 1)
  let xVal (v : Fin H) (g : Fin (2 ^ μ_hi)) : ℝ := (∑ i : Fin (2 ^ ϱ), load v g i) / (A * B)
  let Nmark (α : Fin (2 ^ ϱ - 1)) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j : ℕ) : ℝ :=
    ((Finset.univ.filter fun p : Fin (2 ^ j) =>
      colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j p.1 = true).card : ℝ)
  let Emark (v : Fin H) (g : Fin (2 ^ μ_hi)) (j : ℕ) : ℝ :=
    (∑ α : Fin (2 ^ ϱ - 1), Nmark α v g j) / ((2 ^ ϱ - 1 : ℕ) : ℝ)
  have hE_rec : ∀ v g (j : ℕ), j ≤ ϱ →
      Emark v g j ≤ 2 * (xVal v g) ^ 2 * ((2 ^ j : ℝ)⁻¹) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
          Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
          Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) := by
    intro v g j hj
    have havg : Emark v g j ≤
        (∑ α : Fin (2 ^ ϱ - 1),
          ((Finset.univ.filter fun p : Fin (2 ^ j) =>
            colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ)) /
          ((2 ^ ϱ - 1 : ℕ) : ℝ) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
          Emark (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
          Emark (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) := by
      dsimp only [Emark]
      have hpt : ∀ α : Fin (2 ^ ϱ - 1), Nmark α v g j ≤
          ((Finset.univ.filter fun p : Fin (2 ^ j) =>
            colIntervalLoad H μ_hi ϱ (fun i => αPerm α i) load v g j p.1 > A * B).card : ℝ) +
          (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
            Nmark α (dst e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
            Nmark α (src e) ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩ (j + stepOf e)) := by
        intro α
        have hnat := colMark_card_rec_clean src dst shiftHi shiftLo stepOf hstep (fun i => αPerm α i) load hnn (A * B) v g j hj
        dsimp only [Nmark]; exact_mod_cast hnat
      calc (∑ α : Fin (2 ^ ϱ - 1), Nmark α v g j) / ((2 ^ ϱ - 1 : ℕ) : ℝ)
          ≤ (∑ α : Fin (2 ^ ϱ - 1), _) / ((2 ^ ϱ - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun α _ => hpt α) (le_of_lt hden_pos)
        _ = _ := by
            simp only [Finset.sum_add_distrib, add_div]
            congr 1; congr 1
            · rw [Finset.sum_comm, Finset.sum_div]
            · rw [Finset.sum_comm, Finset.sum_div]
    linarith [expected_initMark_le hϱ αPerm hcoll load hnn B A hB hA hload_le v g j hj]
  have hE_le : ∀ v g k, Emark v g k ≤ (2 ^ k : ℝ) := fun v g k => by
    dsimp only [Emark]; rw [div_le_iff₀ hden_pos]
    calc ∑ α : Fin (2 ^ ϱ - 1), Nmark α v g k
        ≤ ∑ _α : Fin (2 ^ ϱ - 1), (2 ^ k : ℝ) := Finset.sum_le_sum fun α _ => by
          dsimp only [Nmark]; exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
      _ = (2 ^ k : ℝ) * ((2 ^ ϱ - 1 : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcond_eq : ∀ α v g (j : Fin (ϱ + 1)),
      ((∑ p : Fin (2 ^ j.1),
        cond (colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0 : ℕ) : ℝ) =
      Nmark α v g j.1 := fun α v g j => by
    dsimp only [Nmark]; congr 1
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ => by
      cases colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j.1 p.1 <;> rfl
  have hLHS : (∑ α : Fin (2 ^ ϱ - 1), (totalMarked α : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) =
      ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), Emark v g j.1 := by
    dsimp only [totalMarked, Emark]
    simp only [Nat.cast_sum, hcond_eq]
    rw [Finset.sum_comm]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hLHS]
  calc ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ j : Fin (ϱ + 1), Emark v g j.1
      ≤ 12 * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), xVal v g :=
        sum_Emark_le_twelve src dst shiftHi stepOf
          (fun v => sum_incident_edge_weight_le hΔ hD src dst isTeth hActDeg hFullDeg v)
          xVal (fun v g => div_nonneg (Finset.sum_nonneg fun i _ => hnn v g i) (le_of_lt hAB_pos))
          Emark (fun v g j => div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hden_pos))
          hE_le hE_rec
    _ = (12 / (A * B)) * ∑ v : Fin H, ∑ g : Fin (2 ^ μ_hi), ∑ i : Fin (2 ^ ϱ), load v g i := by
        simp only [xVal, ← Finset.sum_div]; ring

/-! # Section 4: Step 2 base partition, `O(log r)`-local `baseExp`, and expected bad-base load -/

private def baseExpInit (H μ ϱ fExp : ℕ) (B : ℝ)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (v : Fin H) : ℕ :=
  let muV : ℝ := (∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)
  ((List.range (ϱ + 1)).reverse.find? fun e =>
    decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B)).getD fExp

private def baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
    (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
  let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
    (fun e => eCur (dst e) + stepOf e / 2)
  (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
    (fun e => eCur (src e) + stepOf e / 2)

private def baseExp (H E μ ϱ fExp : ℕ) (src dst : Fin E → Fin H)
    (stepOf : Fin E → ℕ) (B : ℝ) (load : Fin H → Fin (2 ^ μ) → ℝ) : Fin H → ℕ :=
  Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) (baseExpInit H μ ϱ fExp B load)

private def baseSubLoad (H μ ϱ : ℕ)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
    (load : Fin H → Fin (2 ^ μ) → ℝ)
    (v : Fin H) (j p : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
    load v x

private def baseMarkTable (H E μ ϱ : ℕ)
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
    (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ) : ℕ → ℕ → Fin H → ℕ → Bool :=
  Nat.rec
    (fun _ v p => decide (baseSubLoad H μ ϱ θPerm load v ϱ p > thresh))
    (fun rem prev r' v p =>
      if r' ≤ rem then prev r' v p
      else
        let j := ϱ - (rem + 1)
        decide (baseSubLoad H μ ϱ θPerm load v j p > thresh) ||
        prev rem v (2 * p) || prev rem v (2 * p + 1) ||
        (List.finRange E).any fun e =>
          let s := stepOf e
          if 1 ≤ s ∧ s ≤ rem + 1 then
            let τs := (θPerm (shift e)).1 >>> (ϱ - (j + s))
            (List.range (2 ^ s)).any fun q =>
              let p' := ((p <<< s) ^^^ q) ^^^ τs
              (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
              (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
          else false)

private def baseMark (H E μ ϱ : ℕ)
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
    (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
    (v : Fin H) (j p : ℕ) : Bool :=
  baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh ϱ (ϱ - j) v p

private lemma finset_fold_min_spec {α : Type*} (S : Finset α) (init : ℕ) (f : α → ℕ) :
    S.fold min init f ≤ init ∧
    (∀ x ∈ S, S.fold min init f ≤ f x) ∧
    (S.fold min init f = init ∨ ∃ x ∈ S, S.fold min init f = f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases ih with ⟨hinit, hmem, hor⟩
    refine ⟨le_trans (min_le_right _ _) hinit, fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hmem x hxs)
    · rcases min_choice (f a) (s.fold min init f) with h | h
      · rw [h]; exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩
      · rw [h]; rcases hor with h0 | ⟨x, hxs, hfx⟩
        · exact Or.inl h0
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

private lemma baseExpInit_spec {H μ ϱ fExp : ℕ} (hfϱ : fExp ≤ ϱ) (B : ℝ) (hB : 0 < B)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B) (v : Fin H) :
    let e₀ := baseExpInit H μ ϱ fExp B load v
    let muV : ℝ := (∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)
    fExp ≤ e₀ ∧ e₀ ≤ ϱ ∧
    ((2 ^ e₀ : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B ∧
    ((2 ^ e₀ : ℕ) : ℝ)⁻¹ ≤ ((2 ^ ϱ : ℕ) : ℝ)⁻¹ + 2 * muV / (((2 ^ fExp : ℕ) : ℝ) * B) := by
  intro e₀ muV
  have hmu_le : muV ≤ B := by
    dsimp only [muV]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ μ)]
    calc ∑ x : Fin (2 ^ μ), load v x
        ≤ ∑ _x : Fin (2 ^ μ), B := Finset.sum_le_sum fun x _ => (hload v x).2
      _ = B * (2 ^ μ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmu_nn : 0 ≤ muV := div_nonneg (Finset.sum_nonneg fun x _ => (hload v x).1) (by positivity)
  set pred : ℕ → Bool := fun e => decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B)
  have hpf : pred fExp = true := by
    simp only [pred, decide_eq_true_eq]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_left hmu_le (by positivity)⟩
  have hne : (List.range (ϱ + 1)).reverse.find? pred ≠ none := by
    intro hn
    have hmem : fExp ∈ (List.range (ϱ + 1)).reverse :=
      List.mem_reverse.mpr (List.mem_range.mpr (by omega))
    have := List.find?_eq_none.mp hn fExp hmem
    rw [hpf] at this; exact absurd rfl this
  obtain ⟨e, heFind⟩ := Option.ne_none_iff_exists'.mp hne
  have he_eq : e₀ = e := by
    dsimp only [e₀]; unfold baseExpInit
    change ((List.range (ϱ + 1)).reverse.find? pred).getD fExp = e
    rw [heFind]; rfl
  rw [he_eq]
  have hmem_e : e ∈ List.range (ϱ + 1) := List.mem_reverse.mp (List.mem_of_find?_eq_some heFind)
  have he_le : e ≤ ϱ := Nat.lt_succ_iff.mp (List.mem_range.mp hmem_e)
  have hp_e : fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B := by
    have := List.find?_some heFind
    simpa [pred] using this
  refine ⟨hp_e.1, he_le, hp_e.2, ?_⟩
  by_cases htop : e = ϱ
  · subst htop
    have hnn : 0 ≤ 2 * muV / (((2 ^ fExp : ℕ) : ℝ) * B) := by positivity
    linarith
  · have hlt : e < ϱ := by omega
    have hnext_f : pred (e + 1) = false := by
      obtain ⟨_, xs, ys, hcat, hxs⟩ := List.find?_eq_some_iff_append.mp heFind
      have hlen_rev : (List.range (ϱ + 1)).reverse.length = ϱ + 1 := by simp
      have hget_rev : ∀ k ≤ ϱ, (List.range (ϱ + 1)).reverse[k]? = some (ϱ - k) := by
        intro k hk
        rw [List.getElem?_reverse (by rw [List.length_range]; omega), List.length_range,
          List.getElem?_range (by omega)]
        congr 1
      have hlen_xs : xs.length = ϱ - e := by
        have hlt_xs : xs.length < ϱ + 1 := by
          have := congrArg List.length hcat
          simp only [List.length_append, List.length_cons, List.length_reverse, List.length_range] at this; omega
        have hget := congrArg (fun l => l[xs.length]?) hcat
        rw [hget_rev xs.length (by omega)] at hget
        simp at hget; omega
      have hget := congrArg (fun l => l[ϱ - (e + 1)]?) hcat
      rw [hget_rev (ϱ - (e + 1)) (by omega), show ϱ - (ϱ - (e + 1)) = e + 1 by omega,
        List.getElem?_append_left (by omega)] at hget
      have hf := hxs (e + 1) (List.mem_of_getElem? hget.symm)
      simpa using hf
    have hgt : ((2 ^ fExp : ℕ) : ℝ) * B < ((2 ^ (e + 1) : ℕ) : ℝ) * muV := by
      by_contra hle; push Not at hle
      have ht : pred (e + 1) = true := by
        simp only [pred, decide_eq_true_eq]; exact ⟨by omega, hle⟩
      rw [hnext_f] at ht; exact Bool.false_ne_true ht
    have hinv_le : ((2 ^ e : ℕ) : ℝ)⁻¹ ≤ 2 * muV / (((2 ^ fExp : ℕ) : ℝ) * B) := by
      have hFB : (0 : ℝ) < ((2 ^ fExp : ℕ) : ℝ) * B := by positivity
      have h2e : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hFB, inv_mul_le_iff₀ h2e]
      have hpow : ((2 ^ (e + 1) : ℕ) : ℝ) * muV = ((2 ^ e : ℕ) : ℝ) * (2 * muV) := by push_cast; ring
      linarith
    have hnn : (0 : ℝ) ≤ ((2 ^ ϱ : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma baseExpStep_spec {H E : ℕ} (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
    (eCur : Fin H → ℕ) (v : Fin H) :
    baseExpStep H E src dst stepOf eCur v ≤ eCur v ∧
    (∀ e : Fin E, src e = v → baseExpStep H E src dst stepOf eCur v ≤ eCur (dst e) + stepOf e / 2) ∧
    (∀ e : Fin E, dst e = v → baseExpStep H E src dst stepOf eCur v ≤ eCur (src e) + stepOf e / 2) ∧
    (baseExpStep H E src dst stepOf eCur v = eCur v ∨
      (∃ e : Fin E, src e = v ∧ baseExpStep H E src dst stepOf eCur v = eCur (dst e) + stepOf e / 2) ∨
      (∃ e : Fin E, dst e = v ∧ baseExpStep H E src dst stepOf eCur v = eCur (src e) + stepOf e / 2)) := by
  unfold baseExpStep
  set s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v) (fun e => eCur (dst e) + stepOf e / 2)
  have h1 := finset_fold_min_spec (Finset.univ.filter fun e : Fin E => src e = v) (eCur v) (fun e => eCur (dst e) + stepOf e / 2)
  have h2 := finset_fold_min_spec (Finset.univ.filter fun e : Fin E => dst e = v) s1 (fun e => eCur (src e) + stepOf e / 2)
  refine ⟨le_trans h2.1 h1.1,
    fun e he => le_trans h2.1 (h1.2.1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)),
    fun e he => h2.2.1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), ?_⟩
  rcases h2.2.2 with heq | ⟨e, he, hfe⟩
  · rw [heq]; rcases h1.2.2 with h0 | ⟨e, he, hfe⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨e, (Finset.mem_filter.mp he).2, hfe⟩)
  · exact Or.inr (Or.inr ⟨e, (Finset.mem_filter.mp he).2, hfe⟩)

private lemma baseExp_spec {H E μ ϱ fExp : ℕ} (hfϱ : fExp ≤ ϱ)
    (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ) (hstep64 : ∀ e, 64 ≤ stepOf e)
    (B : ℝ) (hB : 0 < B) (load : Fin H → Fin (2 ^ μ) → ℝ)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B) :
    let eV := baseExp H E μ ϱ fExp src dst stepOf B load
    (∀ v, fExp ≤ eV v ∧ eV v ≤ baseExpInit H μ ϱ fExp B load v ∧ eV v ≤ ϱ) ∧
    (∀ v, baseExpStep H E src dst stepOf eV v = eV v) ∧
    (∀ e : Fin E, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧ eV (dst e) ≤ eV (src e) + stepOf e / 2) := by
  let eIter (t : ℕ) : Fin H → ℕ :=
    Nat.iterate (baseExpStep H E src dst stepOf) t (baseExpInit H μ ϱ fExp B load)
  have hmono_step : ∀ (f₁ f₂ : Fin H → ℕ), (∀ v, f₁ v ≤ f₂ v) →
      ∀ v, baseExpStep H E src dst stepOf f₁ v ≤ baseExpStep H E src dst stepOf f₂ v := by
    intro f₁ f₂ hle v
    have h1 := baseExpStep_spec src dst stepOf f₁ v
    have h2 := baseExpStep_spec src dst stepOf f₂ v
    rcases h2.2.2.2 with heq | ⟨e, he, hfe⟩ | ⟨e, he, hfe⟩
    · rw [heq]; exact le_trans h1.1 (hle v)
    · rw [hfe]; exact le_trans (h1.2.1 e he) (Nat.add_le_add_right (hle (dst e)) _)
    · rw [hfe]; exact le_trans (h1.2.2.1 e he) (Nat.add_le_add_right (hle (src e)) _)
  have hbounds : ∀ t v, fExp ≤ eIter t v ∧ eIter t v ≤ baseExpInit H μ ϱ fExp B load v ∧ eIter t v ≤ ϱ := by
    intro t
    induction t with
    | zero =>
      intro v; have h0 := baseExpInit_spec hfϱ B hB load hload v
      exact ⟨h0.1, le_rfl, h0.2.1⟩
    | succ t ih =>
      intro v
      have hst := baseExpStep_spec src dst stepOf (eIter t) v
      have heq : eIter (t + 1) v = baseExpStep H E src dst stepOf (eIter t) v := by
        dsimp only [eIter]; rw [Function.iterate_succ_apply']
      rw [heq]
      refine ⟨?_, le_trans hst.1 (ih v).2.1, le_trans hst.1 (ih v).2.2⟩
      rcases hst.2.2.2 with h0 | ⟨e, _, hfe⟩ | ⟨e, _, hfe⟩
      · rw [h0]; exact (ih v).1
      · rw [hfe]; have := (ih (dst e)).1; omega
      · rw [hfe]; have := (ih (src e)).1; omega
  have hfix_or_big : ∀ t v, eIter (t + 1) v = eIter t v ∨ 32 * (t + 1) ≤ eIter (t + 1) v := by
    intro t
    induction t with
    | zero =>
      intro v
      have heq : eIter 1 v = baseExpStep H E src dst stepOf (eIter 0) v := rfl
      have hst := baseExpStep_spec src dst stepOf (eIter 0) v
      rw [heq]
      rcases hst.2.2.2 with h0 | ⟨e, _, hfe⟩ | ⟨e, _, hfe⟩
      · exact Or.inl h0
      · right; rw [hfe]; have := hstep64 e; omega
      · right; rw [hfe]; have := hstep64 e; omega
    | succ t ih =>
      intro v
      have heq2 : eIter (t + 2) v = baseExpStep H E src dst stepOf (eIter (t + 1)) v := by
        dsimp only [eIter]; rw [Function.iterate_succ_apply']
      have heq1 : eIter (t + 1) v = baseExpStep H E src dst stepOf (eIter t) v := by
        dsimp only [eIter]; rw [Function.iterate_succ_apply']
      have hst2 := baseExpStep_spec src dst stepOf (eIter (t + 1)) v
      have hst1 := baseExpStep_spec src dst stepOf (eIter t) v
      rw [heq2]
      rcases hst2.2.2.2 with h0 | ⟨e, he, hfe⟩ | ⟨e, he, hfe⟩
      · exact Or.inl h0
      · by_cases hu : eIter (t + 1) (dst e) = eIter t (dst e)
        · left; apply le_antisymm hst2.1
          rw [hfe, hu, heq1]; exact hst1.2.1 e he
        · right
          have hbig := (ih (dst e)).resolve_left hu
          have := hstep64 e; rw [hfe]; omega
      · by_cases hu : eIter (t + 1) (src e) = eIter t (src e)
        · left; apply le_antisymm hst2.1
          rw [hfe, hu, heq1]; exact hst1.2.2.1 e he
        · right
          have hbig := (ih (src e)).resolve_left hu
          have := hstep64 e; rw [hfe]; omega
  have hfixed : ∀ v, baseExpStep H E src dst stepOf (eIter (ϱ + 1)) v = eIter (ϱ + 1) v := by
    intro v
    have heq : baseExpStep H E src dst stepOf (eIter (ϱ + 1)) v = eIter ((ϱ + 1) + 1) v :=
      congrFun (Function.iterate_succ_apply' (baseExpStep H E src dst stepOf) (ϱ + 1)
        (baseExpInit H μ ϱ fExp B load)).symm v
    rw [heq]
    rcases hfix_or_big (ϱ + 1) v with h0 | hbig
    · exact h0
    · have := (hbounds ((ϱ + 1) + 1) v).2.2; omega
  refine ⟨hbounds (ϱ + 1), hfixed, fun e => ?_⟩
  have h1 := baseExpStep_spec src dst stepOf (eIter (ϱ + 1)) (src e)
  have h2 := baseExpStep_spec src dst stepOf (eIter (ϱ + 1)) (dst e)
  change eIter (ϱ + 1) (src e) ≤ eIter (ϱ + 1) (dst e) + stepOf e / 2 ∧
    eIter (ϱ + 1) (dst e) ≤ eIter (ϱ + 1) (src e) + stepOf e / 2
  exact ⟨by rw [← hfixed (src e)]; exact h1.2.1 e rfl, by rw [← hfixed (dst e)]; exact h2.2.2.1 e rfl⟩

private lemma sum_inv_baseLen_le {H E μ ϱ Δ D_full fExp : ℕ}
    (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full) (hfϱ : fExp ≤ ϱ)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool)
    (hActDeg : ∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ)
    (hFullDeg : ∀ v, (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (B σ : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hσ : (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * B) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ) :
    let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
    let eV := baseExp H E μ ϱ fExp src dst stepOf B load
    ∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ) ≤
      (2 * σ + 4 * ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x) / (((2 ^ fExp : ℕ) : ℝ) * B) := by
  intro stepOf eV
  have hstep64 : ∀ e, 64 ≤ stepOf e := fun e => edgeStep_ge_64 hΔ hD (isTeth e)
  have hspec := baseExp_spec hfϱ src dst stepOf hstep64 B hB load hload
  let f (v : Fin H) : ℝ := ((2 ^ eV v : ℕ) : ℝ)⁻¹
  let b (v : Fin H) : ℝ := ((2 ^ ϱ : ℕ) : ℝ)⁻¹ +
    2 * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) / (((2 ^ fExp : ℕ) : ℝ) * B)
  have hf_rec : ∀ v : Fin H, f v ≤ b v +
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (dst e)) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (src e)) := by
    intro v
    have hinit_le := (baseExpInit_spec hfϱ B hB load hload v).2.2.2
    have hstep_v := baseExpStep_spec src dst stepOf eV v
    have hfix_v := hspec.2.1 v
    have hdiv_le : ∀ e : Fin E, ((2 : ℝ) ^ (stepOf e / 2))⁻¹ ≤ ((2 : ℝ) ^ (stepOf e / 16))⁻¹ := fun e => by
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hne1 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (dst e) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hne2 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (src e) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hb_nn : 0 ≤ b v := add_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (Finset.sum_nonneg fun x _ => (hload v x).1) (by positivity))) (by positivity))
    -- Either `eV v = baseExpInit v` or `eV v` came from an incident edge
    by_cases heq0 : eV v = baseExpInit H μ ϱ fExp B load v
    · have hfv : f v ≤ b v := by dsimp only [f]; rw [heq0]; exact hinit_le
      linarith
    · -- Wait: `baseExpStep` is a fixed point, so `eV v` could equal `eV v`; instead use induction on `t`!
      -- Even simpler: prove `f_t(v) ≤ b(v) + ∑_{e ∋ v} wt e * f_{t-1}(other)` is NOT needed,
      -- just note `eIter t` satisfies `f_t(v) ≤ b(v) + ∑_{e ∋ v} wt e * f_t(other)`? Wait: if `eV v = eV v`,
      -- `hstep_v` returns `Or.inl rfl`, which doesn't tell us which neighbor gave `eV v`!
      -- Instead, check directly: since `eV v < baseExpInit v`, let `t` be the LAST step where `eIter (t+1) v < eIter t v`!
      -- Wait: at that `t`, `eV v = eIter (t+1) v = eIter t u + stepOf e / 2 ≥ eV u + stepOf e / 2`!!
      have hlt0 : eV v < baseExpInit H μ ϱ fExp B load v := lt_of_le_of_ne (hspec.1 v).2.1 heq0
      have hex_edge : (∃ e : Fin E, src e = v ∧ eV (dst e) + stepOf e / 2 ≤ eV v) ∨
          (∃ e : Fin E, dst e = v ∧ eV (src e) + stepOf e / 2 ≤ eV v) := by
        let eIter (t : ℕ) := Nat.iterate (baseExpStep H E src dst stepOf) t (baseExpInit H μ ϱ fExp B load)
        have hdrop : ∀ t, eIter t v < eIter 0 v →
            (∃ e : Fin E, src e = v ∧ eIter t (dst e) + stepOf e / 2 ≤ eIter t v) ∨
            (∃ e : Fin E, dst e = v ∧ eIter t (src e) + stepOf e / 2 ≤ eIter t v) := by
          intro t
          induction t with
          | zero => intro h; omega
          | succ t ih =>
            intro hlt
            have heq : eIter (t + 1) v = baseExpStep H E src dst stepOf (eIter t) v := by
              dsimp only [eIter]; rw [Function.iterate_succ_apply']
            have hmono : ∀ u, eIter (t + 1) u ≤ eIter t u := fun u => by
              dsimp only [eIter]; rw [Function.iterate_succ_apply']; exact (baseExpStep_spec src dst stepOf (eIter t) u).1
            have hst := baseExpStep_spec src dst stepOf (eIter t) v
            rcases hst.2.2.2 with hsame | ⟨e, he, hfe⟩ | ⟨e, he, hfe⟩
            · have hlt' : eIter t v < eIter 0 v := by rwa [heq, hsame] at hlt
              rcases ih hlt' with ⟨e, he, hle⟩ | ⟨e, he, hle⟩
              · exact Or.inl ⟨e, he, by rw [heq, hsame]; exact le_trans (Nat.add_le_add_right (hmono (dst e)) _) hle⟩
              · exact Or.inr ⟨e, he, by rw [heq, hsame]; exact le_trans (Nat.add_le_add_right (hmono (src e)) _) hle⟩
            · exact Or.inl ⟨e, he, by rw [heq, hfe]; exact Nat.add_le_add_right (hmono (dst e)) _⟩
            · exact Or.inr ⟨e, he, by rw [heq, hfe]; exact Nat.add_le_add_right (hmono (src e)) _⟩
        exact hdrop (ϱ + 1) hlt0
      rcases hex_edge with ⟨e, he, hle⟩ | ⟨e, he, hle⟩
      · have hfv : f v ≤ ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (dst e) := by
          dsimp only [f]
          have hpow_le : ((2 ^ (eV (dst e) + stepOf e / 2) : ℕ) : ℝ) ≤ ((2 ^ eV v : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hle
          have hinv := inv_anti₀ (by positivity) hpow_le
          have hsplit : ((2 ^ (eV (dst e) + stepOf e / 2) : ℕ) : ℝ)⁻¹ =
              ((2 : ℝ) ^ (stepOf e / 2))⁻¹ * ((2 ^ eV (dst e) : ℕ) : ℝ)⁻¹ := by
            push_cast [pow_add]; rw [mul_inv, mul_comm]
          rw [hsplit] at hinv
          exact le_trans hinv (mul_le_mul_of_nonneg_right (hdiv_le e) (by positivity))
        have hmem : e ∈ Finset.univ.filter (fun e => src e = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        have hsingle := Finset.single_le_sum (f := fun e => ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (dst e))
          (fun _ _ => by positivity) hmem
        linarith
      · have hfv : f v ≤ ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (src e) := by
          dsimp only [f]
          have hpow_le : ((2 ^ (eV (src e) + stepOf e / 2) : ℕ) : ℝ) ≤ ((2 ^ eV v : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) hle
          have hinv := inv_anti₀ (by positivity) hpow_le
          have hsplit : ((2 ^ (eV (src e) + stepOf e / 2) : ℕ) : ℝ)⁻¹ =
              ((2 : ℝ) ^ (stepOf e / 2))⁻¹ * ((2 ^ eV (src e) : ℕ) : ℝ)⁻¹ := by
            push_cast [pow_add]; rw [mul_inv, mul_comm]
          rw [hsplit] at hinv
          exact le_trans hinv (mul_le_mul_of_nonneg_right (hdiv_le e) (by positivity))
        have hmem : e ∈ Finset.univ.filter (fun e => dst e = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        have hsingle := Finset.single_le_sum (f := fun e => ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * f (src e))
          (fun _ _ => by positivity) hmem
        linarith
  have hsum_f := sum_le_two_mul_base_of_contraction src dst
    (fun e => ((2 : ℝ) ^ (stepOf e / 16))⁻¹) (fun _ => by positivity)
    (fun v => sum_incident_edge_weight_le hΔ hD src dst isTeth hActDeg hFullDeg v)
    f b (fun _ => by positivity) hf_rec
  have hFB_pos : (0 : ℝ) < ((2 ^ fExp : ℕ) : ℝ) * B := by positivity
  have h2μ_ne : (2 ^ μ : ℝ) ≠ 0 := by positivity
  have hsum_b : (2 ^ μ : ℝ) * ∑ v : Fin H, b v =
      (H : ℝ) * (2 ^ μ : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) +
      2 * (∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x) / (((2 ^ fExp : ℕ) : ℝ) * B) := by
    dsimp only [b]; rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, mul_div_assoc]
      field_simp [h2μ_ne, ne_of_gt hFB_pos]
  have hσ_term : (H : ℝ) * (2 ^ μ : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ / (((2 ^ fExp : ℕ) : ℝ) * B) := by
    rw [le_div_iff₀ hFB_pos]
    calc (H : ℝ) * (2 ^ μ : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) * (((2 ^ fExp : ℕ) : ℝ) * B)
        = (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * B) / ((2 ^ ϱ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ σ := hσ
  calc ∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)
      = (2 ^ μ : ℝ) * ∑ v : Fin H, f v := by simp only [f, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ (2 ^ μ : ℝ) * (2 * ∑ v : Fin H, b v) := mul_le_mul_of_nonneg_left hsum_f (by positivity)
    _ = 2 * ((2 ^ μ : ℝ) * ∑ v : Fin H, b v) := by ring
    _ = 2 * ((H : ℝ) * (2 ^ μ : ℝ) / ((2 ^ ϱ : ℕ) : ℝ)) +
        4 * (∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x) / (((2 ^ fExp : ℕ) : ℝ) * B) := by rw [hsum_b]; ring
    _ ≤ 2 * (σ / (((2 ^ fExp : ℕ) : ℝ) * B)) +
        4 * (∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x) / (((2 ^ fExp : ℕ) : ℝ) * B) := by linarith
    _ = (2 * σ + 4 * ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x) / (((2 ^ fExp : ℕ) : ℝ) * B) := by ring

private lemma capE_sum_le {H E μ ϱ Δ D_full fExp K₁ : ℕ}
    (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full) (hfϱ : fExp ≤ ϱ)
    (hK1 : Δ * 2 ^ (edgeStep Δ D_full false / 2) ≤ K₁) (hK1_pos : 1 ≤ K₁)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
    (load : Fin H → Fin (2 ^ μ) → ℝ) (edgeW : Fin E → Fin (2 ^ μ) → ℝ)
    (B : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hedge_le : ∀ v x,
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), edgeW e x) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩) ≤ load v x)
    (hActDeg : ∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) (v : Fin H) :
    let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
    let eV := baseExp H E μ ϱ fExp src dst stepOf B load
    let sV (u : Fin H) : ℕ := 2 ^ eV u
    let capE (e : Fin E) : ℝ :=
      ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) +
      (((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ)
    (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) +
    (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) ≤ 2 * ((2 ^ fExp : ℕ) : ℝ) * B := by
  intro stepOf eV sV capE
  have hstep64 : ∀ e, 64 ≤ stepOf e := fun e => edgeStep_ge_64 hΔ hD (isTeth e)
  have hspec := baseExp_spec hfϱ src dst stepOf hstep64 B hB load hload
  have hdiv_mul : ∀ (e : Fin E), src e = v ∨ dst e = v →
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) = (sV v : ℝ) := by
    intro e hv
    have hdvd : min (sV (src e)) (sV (dst e)) ∣ sV v := by
      rcases hv with h | h <;> rw [← h]
      · rcases min_choice (sV (src e)) (sV (dst e)) with hm | hm
        · rw [hm]
        · rw [hm]; exact Nat.pow_dvd_pow 2 (by
            have hle : 2 ^ eV (dst e) ≤ 2 ^ eV (src e) := by
              change sV (dst e) ≤ sV (src e); rw [← hm]; exact min_le_left _ _
            exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle)
      · rcases min_choice (sV (src e)) (sV (dst e)) with hm | hm
        · rw [hm]; exact Nat.pow_dvd_pow 2 (by
            have hle : 2 ^ eV (src e) ≤ 2 ^ eV (dst e) := by
              change sV (src e) ≤ sV (dst e); rw [← hm]; exact min_le_right _ _
            exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle)
        · rw [hm]
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hratio_le : ∀ (e : Fin E), isTeth e = false → (src e = v ∨ dst e = v) →
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) ≤ (2 ^ (edgeStep Δ D_full false / 2) : ℝ) := by
    intro e ht hv
    have hs_eq : stepOf e = edgeStep Δ D_full false := by simp [stepOf, ht]
    have hsm := hspec.2.2 e
    have hpow_le : sV v / min (sV (src e)) (sV (dst e)) ≤ 2 ^ (edgeStep Δ D_full false / 2) := by
      have hmin_eq : min (sV (src e)) (sV (dst e)) = 2 ^ min (eV (src e)) (eV (dst e)) := by
        dsimp only [sV]
        rcases le_total (eV (src e)) (eV (dst e)) with hle | hle
        · rw [min_eq_left hle, min_eq_left (Nat.pow_le_pow_right (by omega) hle)]
        · rw [min_eq_right hle, min_eq_right (Nat.pow_le_pow_right (by omega) hle)]
      rw [hmin_eq]
      have hge : min (eV (src e)) (eV (dst e)) ≤ eV v := by
        rcases hv with h | h <;> rw [← h]; exact min_le_left _ _; exact min_le_right _ _
      rw [show sV v = 2 ^ eV v from rfl, Nat.pow_div hge (by omega)]
      apply Nat.pow_le_pow_right (by omega)
      have hsm' : eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧ eV (dst e) ≤ eV (src e) + stepOf e / 2 := hsm
      rcases hv with h | h <;> rw [← h] <;> omega
    exact_mod_cast hpow_le
  have hterm1 :
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ)) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ)) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B := by
    have hxor : ∀ (e : Fin E), ∑ x : Fin (2 ^ μ), edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩ =
        ∑ x : Fin (2 ^ μ), edgeW e x := fun e =>
      Finset.sum_bij' (fun x _ => ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩)
        (fun x _ => ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun x _ => by ext; simp) (fun x _ => by ext; simp) (fun _ _ => rfl)
    have hsum_w :
        (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), ∑ x : Fin (2 ^ μ), edgeW e x) +
        (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v), ∑ x : Fin (2 ^ μ), edgeW e x) ≤
        ∑ x : Fin (2 ^ μ), load v x := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun (x : Fin (2 ^ μ)) _ => hedge_le v x
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)] at h1
      simpa only [hxor] using h1
    have hinit := (baseExpInit_spec hfϱ B hB load hload v).2.2.1
    have hsv_le : (sV v : ℝ) ≤ ((2 ^ baseExpInit H μ ϱ fExp B load v : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (hspec.1 v).2.1
    have hmu_nn : 0 ≤ (∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ => (hload v x).1) (by positivity)
    calc (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
            ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ)) +
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
            ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ))
        = (((∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), ∑ x : Fin (2 ^ μ), edgeW e x) +
            (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v), ∑ x : Fin (2 ^ μ), edgeW e x)) /
            (2 ^ μ : ℝ)) * (sV v : ℝ) := by
          simp_rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      _ ≤ ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) * (sV v : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_w (by positivity)) (by positivity)
      _ ≤ ((2 ^ baseExpInit H μ ϱ fExp B load v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsv_le hmu_nn
      _ ≤ ((2 ^ fExp : ℕ) : ℝ) * B := hinit
  have hterm2 :
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B := by
    have hK1R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
    have hFB_K_nn : 0 ≤ (((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ) := by positivity
    have hs1 : ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ)) ≤
        ((Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card : ℝ) *
          ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) := by
      calc _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
              ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) :=
            Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right
              (hratio_le e (Finset.mem_filter.mp he).2.1 (Or.inl (Finset.mem_filter.mp he).2.2)) hFB_K_nn
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ)) ≤
        ((Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card : ℝ) *
          ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) := by
      calc _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
              ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) :=
            Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right
              (hratio_le e (Finset.mem_filter.mp he).2.1 (Or.inr (Finset.mem_filter.mp he).2.2)) hFB_K_nn
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdegR : ((Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card : ℝ) +
        ((Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast hActDeg v
    have hK1_le : (Δ : ℝ) * (2 ^ (edgeStep Δ D_full false / 2) : ℝ) ≤ (K₁ : ℝ) := by
      exact_mod_cast hK1
    have hmul : (Δ : ℝ) * ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) ≤
        ((2 ^ fExp : ℕ) : ℝ) * B := by
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hK1R]
      calc (Δ : ℝ) * (2 ^ (edgeStep Δ D_full false / 2) : ℝ) * (((2 ^ fExp : ℕ) : ℝ) * B)
          ≤ (K₁ : ℝ) * (((2 ^ fExp : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_right hK1_le (by positivity)
        _ = ((2 ^ fExp : ℕ) : ℝ) * B * (K₁ : ℝ) := by ring
    have hcomb : (((Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card : ℝ) +
        ((Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card : ℝ)) *
        ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) ≤
        (Δ : ℝ) * ((2 ^ (edgeStep Δ D_full false / 2) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) :=
      mul_le_mul_of_nonneg_right hdegR (by positivity)
    linarith
  have hsplit1 : ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e =
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ)) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    dsimp only [capE]; rw [mul_add]; congr 1
    rw [← mul_assoc, mul_comm ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ), mul_assoc,
      hdiv_mul e (Or.inl (Finset.mem_filter.mp he).2.2)]
  have hsplit2 : ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
      ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e =
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * (sV v : ℝ)) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * ((((2 ^ fExp : ℕ) : ℝ) * B) / (K₁ : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    dsimp only [capE]; rw [mul_add]; congr 1
    rw [← mul_assoc, mul_comm ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ), mul_assoc,
      hdiv_mul e (Or.inr (Finset.mem_filter.mp he).2.2)]
  rw [hsplit1, hsplit2]; linarith

/-! ## Section 4b: Bad-base marking recurrence and expected bad-base load bound -/

private lemma baseMarkTable_stable {H E μ ϱ : ℕ}
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
    (rem₁ rem₂ r' : ℕ) (h1 : r' ≤ rem₁) (h2 : rem₁ ≤ rem₂) (v : Fin H) (p : ℕ) :
    baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem₂ r' v p =
    baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem₁ r' v p := by
  induction rem₂ with
  | zero =>
    have h0 : rem₁ = 0 := by omega
    subst h0; rfl
  | succ rem ih =>
    by_cases hEq : rem₁ = rem + 1
    · subst hEq; rfl
    · have hle : rem₁ ≤ rem := by omega
      change (if r' ≤ rem then _ else _) = _
      rw [if_pos (by omega)]
      exact ih hle

private lemma baseMark_eq_table {H E μ ϱ : ℕ}
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
    {j : ℕ} (hj : j ≤ ϱ) (v : Fin H) (p : ℕ) :
    baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p =
    baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh (ϱ - j) (ϱ - j) v p := by
  unfold baseMark
  exact baseMarkTable_stable src dst shift stepOf θPerm load thresh (ϱ - j) ϱ (ϱ - j) le_rfl (by omega) v p

private lemma baseMark_iff {H E μ ϱ : ℕ}
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
    (v : Fin H) {j : ℕ} (hj : j ≤ ϱ) (p : ℕ) :
    baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p = true ↔
      baseSubLoad H μ ϱ θPerm load v j p > thresh ∨
      (j < ϱ ∧ (baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v (j + 1) (2 * p) = true ∨
                baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v (j + 1) (2 * p + 1) = true)) ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q = true) ∨
         (dst e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q = true))) := by
  rw [baseMark_eq_table src dst shift stepOf θPerm load thresh hj]
  cases hrem : ϱ - j with
  | zero =>
    have hjEq : j = ϱ := by omega
    subst hjEq
    have h0 : baseMarkTable H E μ j src dst shift stepOf θPerm load thresh 0 0 v p =
        decide (baseSubLoad H μ j θPerm load v j p > thresh) := rfl
    rw [h0]
    simp only [decide_eq_true_eq, lt_self_iff_false, false_and, false_or]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨e, hjs, _⟩)
      · exact h
      · have := hstep e; omega
  | succ rem =>
    have hjlt : j < ϱ := by omega
    have hrem_eq : ϱ - (rem + 1) = j := by omega
    have hsucc : baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh (rem + 1) (rem + 1) v p =
        (decide (baseSubLoad H μ ϱ θPerm load v j p > thresh) ||
        baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem rem v (2 * p) ||
        baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem rem v (2 * p + 1) ||
        (List.finRange E).any fun e =>
          let s := stepOf e
          if 1 ≤ s ∧ s ≤ rem + 1 then
            let τs := (θPerm (shift e)).1 >>> (ϱ - (j + s))
            (List.range (2 ^ s)).any fun q =>
              let p' := ((p <<< s) ^^^ q) ^^^ τs
              (decide (src e = v) && baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - s) (dst e) p') ||
              (decide (dst e = v) && baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - s) (src e) p')
          else false) := by
      show (if rem + 1 ≤ rem then _ else _) = _
      rw [if_neg (by omega), hrem_eq]; rfl
    rw [hsucc]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
    have hchild : ∀ c,
        baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem rem v c =
        baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v (j + 1) c := fun c => by
      rw [baseMark_eq_table src dst shift stepOf θPerm load thresh (by omega : j + 1 ≤ ϱ)]
      have : ϱ - (j + 1) = rem := by omega
      rw [this]
    rw [hchild (2 * p), hchild (2 * p + 1)]
    have hedg : (∃ e : Fin E, (if 1 ≤ stepOf e ∧ stepOf e ≤ rem + 1 then
        (List.range (2 ^ stepOf e)).any (fun q =>
          let p' := ((p <<< stepOf e) ^^^ q) ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))
          (decide (src e = v) && baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - stepOf e) (dst e) p') ||
          (decide (dst e = v) && baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - stepOf e) (src e) p'))
        else false) = true) ↔
        (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
          (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
          ((src e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q = true) ∨
           (dst e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q = true))) := by
      constructor
      · rintro ⟨e, he⟩
        have hs1 : 1 ≤ stepOf e := hstep e
        split_ifs at he with hcond
        · have hjs : j + stepOf e ≤ ϱ := by omega
          simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at he
          rcases he with ⟨r, hr, hside⟩
          set τs := (θPerm (shift e)).1 >>> (ϱ - (j + stepOf e))
          set q := ((p <<< stepOf e) ^^^ r) ^^^ τs
          have hqp : (q ^^^ τs) >>> stepOf e = p := by
            dsimp only [q]
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.shiftRight_xor_distrib,
              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hr,
              Nat.xor_zero, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]
          have htbl : ∀ u p',
              baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - stepOf e) u p' =
              baseMark H E μ ϱ src dst shift stepOf θPerm load thresh u (j + stepOf e) p' := fun u p' => by
            rw [baseMark_eq_table src dst shift stepOf θPerm load thresh hjs]
            have hrEq : ϱ - (j + stepOf e) = rem + 1 - stepOf e := by omega
            rw [hrEq]
            exact baseMarkTable_stable src dst shift stepOf θPerm load thresh
              (rem + 1 - stepOf e) rem (rem + 1 - stepOf e) le_rfl (by omega) u p'
          rw [htbl, htbl] at hside
          exact ⟨e, hjs, q, hqp, hside⟩
      · rintro ⟨e, hjs, q, hqp, hside⟩
        refine ⟨e, ?_⟩
        have hs1 : 1 ≤ stepOf e := hstep e
        rw [if_pos (by omega)]
        simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        set τs := (θPerm (shift e)).1 >>> (ϱ - (j + stepOf e))
        set r := (q ^^^ τs) % 2 ^ stepOf e
        refine ⟨r, Nat.mod_lt _ (by positivity), ?_⟩
        have hqEq : ((p <<< stepOf e) ^^^ r) ^^^ τs = q := by
          have h1 : (p <<< stepOf e) ^^^ r = q ^^^ τs := by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
            by_cases hb : b < stepOf e
            · simp [hb, show ¬ stepOf e ≤ b by omega]
            · have hge : stepOf e ≤ b := by omega
              simp [hb, hge, ← hqp, Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
          rw [h1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have htbl : ∀ u p',
            baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh rem (rem + 1 - stepOf e) u p' =
            baseMark H E μ ϱ src dst shift stepOf θPerm load thresh u (j + stepOf e) p' := fun u p' => by
          rw [baseMark_eq_table src dst shift stepOf θPerm load thresh hjs]
          have hrEq : ϱ - (j + stepOf e) = rem + 1 - stepOf e := by omega
          rw [hrEq]
          exact baseMarkTable_stable src dst shift stepOf θPerm load thresh
            (rem + 1 - stepOf e) rem (rem + 1 - stepOf e) le_rfl (by omega) u p'
        rw [hqEq, htbl, htbl]; exact hside
    rw [hedg]
    constructor
    · rintro (((h1 | h2) | h3) | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hjlt, Or.inl h2⟩)
      · exact Or.inr (Or.inl ⟨hjlt, Or.inr h3⟩)
      · exact Or.inr (Or.inr h4)
    · rintro (h1 | ⟨_, h2 | h3⟩ | h4)
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4

private lemma baseSubLoad_mono_parent {H μ ϱ : ℕ}
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ)
    (hnn : ∀ v x, 0 ≤ load v x) (v : Fin H) {j : ℕ} (hj : j < ϱ) (p c : ℕ) (hc : c / 2 = p) :
    baseSubLoad H μ ϱ θPerm load v (j + 1) c ≤ baseSubLoad H μ ϱ θPerm load v j p := by
  unfold baseSubLoad
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [show ϱ - j = (ϱ - (j + 1)) + 1 by omega, Nat.shiftRight_add,
      Nat.shiftRight_succ, Nat.shiftRight_zero, hx, hc]
  · intro x _ _; exact hnn v x

private lemma baseMark_no_child_needed {H E μ ϱ : ℕ}
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ) (hnn : ∀ v x, 0 ≤ load v x)
    (thresh : ℝ) (v : Fin H) {j : ℕ} (hj : j ≤ ϱ) (p : ℕ) :
    baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p = true →
      baseSubLoad H μ ϱ θPerm load v j p > thresh ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q = true) ∨
         (dst e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q = true))) := by
  suffices h : ∀ (rem j : ℕ), j + rem = ϱ → ∀ v p,
      baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p = true →
      baseSubLoad H μ ϱ θPerm load v j p > thresh ∨
      (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
        (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
        ((src e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q = true) ∨
         (dst e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q = true))) by
    exact h (ϱ - j) j (by omega) v p
  intro rem
  induction rem with
  | zero =>
    intro j hj' v p hmk
    rw [baseMark_iff src dst shift stepOf hstep θPerm load thresh v (by omega)] at hmk
    rcases hmk with h1 | ⟨hlt, _⟩ | h3
    · exact Or.inl h1
    · omega
    · exact Or.inr h3
  | succ rem ih =>
    intro j hj' v p hmk
    rw [baseMark_iff src dst shift stepOf hstep θPerm load thresh v (by omega)] at hmk
    rcases hmk with h1 | ⟨hlt, hch⟩ | h3
    · exact Or.inl h1
    · have hch_case : ∀ c, c / 2 = p →
          baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v (j + 1) c = true →
          baseSubLoad H μ ϱ θPerm load v j p > thresh ∨
          (∃ (e : Fin E) (_ : j + stepOf e ≤ ϱ) (q : ℕ),
            (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e = p ∧
            ((src e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q = true) ∨
             (dst e = v ∧ baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q = true))) := by
        intro c hc hmc
        rcases ih (j + 1) (by omega) v c hmc with hinit | ⟨e, hjs, q, hqc, hside⟩
        · left; exact lt_of_lt_of_le hinit (baseSubLoad_mono_parent θPerm load hnn v hlt p c hc)
        · right
          refine ⟨e, by omega, q / 2, ?_, ?_⟩
          · have hτ : (θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)) =
                ((θPerm (shift e)).1 >>> (ϱ - (j + 1 + stepOf e))) / 2 := by
              rw [show ϱ - (j + stepOf e) = (ϱ - (j + 1 + stepOf e)) + 1 by omega,
                Nat.shiftRight_add, Nat.shiftRight_succ, Nat.shiftRight_zero]
            have hdiv2 : ∀ n : ℕ, n / 2 = n >>> 1 := fun n => by rw [Nat.shiftRight_succ, Nat.shiftRight_zero]
            have hq2 : (q / 2 ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + 1 + stepOf e))) / 2) =
                (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + 1 + stepOf e)))) / 2 := by
              rw [hdiv2, hdiv2, hdiv2, ← Nat.shiftRight_xor_distrib]
            rw [hτ, hq2, hdiv2, ← Nat.shiftRight_add,
              Nat.add_comm 1 (stepOf e), Nat.shiftRight_add, hqc, ← hdiv2, hc]
          · have hup : ∀ u, baseMark H E μ ϱ src dst shift stepOf θPerm load thresh u (j + 1 + stepOf e) q = true →
                baseMark H E μ ϱ src dst shift stepOf θPerm load thresh u (j + stepOf e) (q / 2) = true := by
              intro u hmq
              rw [baseMark_iff src dst shift stepOf hstep θPerm load thresh u (by omega)]
              right; left; refine ⟨by omega, ?_⟩
              have hqsplit : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
              rcases hqsplit with h0 | h1
              · left; rwa [show j + stepOf e + 1 = j + 1 + stepOf e by omega, ← h0]
              · right; rwa [show j + stepOf e + 1 = j + 1 + stepOf e by omega, ← h1]
            rcases hside with ⟨hsrc, hmq⟩ | ⟨hdst, hmq⟩
            · exact Or.inl ⟨hsrc, hup _ hmq⟩
            · exact Or.inr ⟨hdst, hup _ hmq⟩
      rcases hch with h0 | h1
      · exact hch_case (2 * p) (by omega) h0
      · exact hch_case (2 * p + 1) (by omega) h1
    · exact Or.inr h3

private lemma baseMark_card_rec {H E μ ϱ : ℕ} (hϱμ : ϱ ≤ μ)
    (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ) (hstep : ∀ e, 1 ≤ stepOf e)
    (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ)) (load : Fin H → Fin (2 ^ μ) → ℝ) (hnn : ∀ v x, 0 ≤ load v x)
    (thresh : ℝ) (v : Fin H) (j : ℕ) (hj : j ≤ ϱ) :
    (Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
      baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p.1 = true).card ≤
    (Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
      baseSubLoad H μ ϱ θPerm load v j p.1 > thresh).card +
    (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
      (Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
        baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q.1 = true).card) +
    (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
      (Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
        baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q.1 = true).card) := by
  let S_init := Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
    baseSubLoad H μ ϱ θPerm load v j p.1 > thresh
  let mapP (e : Fin E) (q : Fin (2 ^ (μ - ϱ + (j + stepOf e)))) : Fin (2 ^ (μ - ϱ + j)) :=
    ⟨(((q.1 ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) >>> stepOf e) % 2 ^ (μ - ϱ + j)),
      Nat.mod_lt _ (by positivity)⟩
  let S_src := (Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ)).biUnion fun e =>
    (Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
      baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (dst e) (j + stepOf e) q.1 = true).image (mapP e)
  let S_dst := (Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ)).biUnion fun e =>
    (Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
      baseMark H E μ ϱ src dst shift stepOf θPerm load thresh (src e) (j + stepOf e) q.1 = true).image (mapP e)
  have hsub :
      (Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
        baseMark H E μ ϱ src dst shift stepOf θPerm load thresh v j p.1 = true) ⊆
      (S_init ∪ S_src) ∪ S_dst := by
    intro p hp
    rcases baseMark_no_child_needed src dst shift stepOf hstep θPerm load hnn thresh v hj p.1
        (Finset.mem_filter.mp hp).2 with hinit | ⟨e, hjs, q, hqp, hside⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩))
    · have hτlt : (θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)) < 2 ^ (μ - ϱ + (j + stepOf e)) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ μ = 2 ^ (ϱ - (j + stepOf e)) * 2 ^ (μ - ϱ + (j + stepOf e)) := by
          rw [← pow_add]; congr 1; omega
        exact Nat.div_lt_of_lt_mul (by linarith [(θPerm (shift e)).2])
      have hqlt : q < 2 ^ (μ - ϱ + (j + stepOf e)) := by
        have h1 : q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e))) < 2 ^ (μ - ϱ + (j + stepOf e)) := by
          have hdiv := Nat.div_add_mod (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) (2 ^ stepOf e)
          rw [← Nat.shiftRight_eq_div_pow, hqp] at hdiv
          have hmod := Nat.mod_lt (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) (by positivity : 0 < 2 ^ stepOf e)
          have hmul : 2 ^ stepOf e * (p.1 + 1) ≤ 2 ^ stepOf e * 2 ^ (μ - ϱ + j) := Nat.mul_le_mul_left _ p.2
          have hpow : 2 ^ (μ - ϱ + (j + stepOf e)) = 2 ^ stepOf e * 2 ^ (μ - ϱ + j) := by
            rw [← pow_add]; congr 1; omega
          linarith
        have hback : q = (q ^^^ ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e)))) ^^^
            ((θPerm (shift e)).1 >>> (ϱ - (j + stepOf e))) := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hback]; exact Nat.xor_lt_two_pow h1 hτlt
      have hmap_eq : mapP e ⟨q, hqlt⟩ = p := by ext; simp only [mapP, hqp, Nat.mod_eq_of_lt p.2]
      rcases hside with ⟨hsrc, hmq⟩ | ⟨hdst, hmq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc, hjs⟩,
            Finset.mem_image.mpr ⟨⟨q, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq⟩, hmap_eq⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst, hjs⟩,
            Finset.mem_image.mpr ⟨⟨q, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq⟩, hmap_eq⟩⟩)
  calc _ ≤ ((S_init ∪ S_src) ∪ S_dst).card := Finset.card_le_card hsub
    _ ≤ S_init.card + S_src.card + S_dst.card := by
        have h1 := Finset.card_union_le (S_init ∪ S_src) S_dst
        have h2 := Finset.card_union_le S_init S_src; omega
    _ ≤ _ := by
        gcongr
        · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        · exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

/-- Numeric helper: `∑_{t=0}^{N-1} 2^{t/8} * min(3/(2F), 2^{-t}) ≤ 23 * F^{-7/8}` for `F ≥ 2`. -/
private lemma sum_pow_eighth_min_le (F : ℕ) (hF : 2 ≤ F) (N : ℕ) :
    ∑ t ∈ Finset.range N, (2 : ℝ) ^ ((t : ℝ) / 8) * min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) ≤
      23 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  let r1 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 8)
  let r2 : ℝ := (2 : ℝ) ^ (-(7 : ℝ) / 8)
  have hr1_lo : (109 : ℝ) / 100 ≤ r1 := by
    dsimp only [r1]
    have hpow : ((109 : ℝ) / 100) ^ (8 : ℕ) ≤ 2 := by norm_num
    have h8 : ((109 : ℝ) / 100) ^ (8 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  have hr1_hi : r1 ≤ (11 : ℝ) / 10 := by
    dsimp only [r1]
    have h8 : ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) ≤ ((11 : ℝ) / 10) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  have hr2_hi : r2 ≤ (11 : ℝ) / 20 := by
    dsimp only [r2]
    have hpow : (1 : ℝ) / 128 ≤ ((11 : ℝ) / 20) ^ (8 : ℕ) := by norm_num
    have h8 : ((2 : ℝ) ^ (-(7 : ℝ) / 8)) ^ (8 : ℕ) ≤ ((11 : ℝ) / 20) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(7 : ℝ) / 8)) 8, ← Real.rpow_mul (by positivity)]
      have hmul8 : (-(7 : ℝ) / 8) * ((8 : ℕ) : ℝ) = -7 := by norm_num
      rw [hmul8, Real.rpow_neg (by positivity), show (2 : ℝ) ^ (7 : ℝ) = 128 by norm_num]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  set t₀ : ℕ := Nat.log 2 F
  have ht0_le : (2 ^ t₀ : ℝ) ≤ (F : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : F ≠ 0)
  have ht0_gt : (F : ℝ) < (2 ^ (t₀ + 1) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) F
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun t => t ≤ t₀)]
  have hpart1 :
      ∑ t ∈ (Finset.range N).filter (fun t => t ≤ t₀),
        (2 : ℝ) ^ ((t : ℝ) / 8) * min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) ≤
      (55 / 3 : ℝ) * ((F : ℝ) ^ (-(7 : ℝ) / 8)) := by
    have hsub : (Finset.range N).filter (fun t => t ≤ t₀) ⊆ Finset.range (t₀ + 1) := by
      intro t ht; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega)
    have hpow_r1 : ∀ t : ℕ, (2 : ℝ) ^ ((t : ℝ) / 8) = r1 ^ t := fun t => by
      dsimp only [r1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hgeo : ∑ t ∈ Finset.range (t₀ + 1), r1 ^ t = (r1 ^ (t₀ + 1) - 1) / (r1 - 1) := by
      rw [geom_sum_eq (ne_of_gt (by linarith : 1 < r1))]
    have hr1_t0 : r1 ^ (t₀ + 1) ≤ (11 / 10 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [pow_succ, mul_comm]
      have h1 : r1 ^ t₀ ≤ (F : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [← hpow_r1 t₀, show ((t₀ : ℝ) / 8) = (t₀ : ℝ) * ((1 : ℝ) / 8) by ring,
          Real.rpow_mul (by positivity), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) ht0_le (by norm_num)
      exact mul_le_mul hr1_hi h1 (by positivity) (by norm_num)
    have hsum_le : ∑ t ∈ Finset.range (t₀ + 1), r1 ^ t ≤ (110 / 9 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [hgeo, div_le_iff₀ (by linarith : 0 < r1 - 1)]
      have h1 : r1 ^ (t₀ + 1) - 1 ≤ (11 / 10 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8) := by linarith
      have h2 : (11 / 10 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8) ≤ (110 / 9 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8) * (r1 - 1) := by
        nlinarith [Real.rpow_pos_of_pos hFpos ((1 : ℝ) / 8)]
      linarith
    have hFsplit : (F : ℝ) ^ ((1 : ℝ) / 8) / (F : ℝ) = (F : ℝ) ^ (-(7 : ℝ) / 8) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (F : ℝ), ← Real.rpow_add hFpos]; congr 1; ring
    calc ∑ t ∈ (Finset.range N).filter (fun t => t ≤ t₀),
            (2 : ℝ) ^ ((t : ℝ) / 8) * min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹)
        ≤ ∑ t ∈ (Finset.range N).filter (fun t => t ≤ t₀), (2 : ℝ) ^ ((t : ℝ) / 8) * (3 / (2 * (F : ℝ))) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ ∑ t ∈ Finset.range (t₀ + 1), (2 : ℝ) ^ ((t : ℝ) / 8) * (3 / (2 * (F : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (3 / (2 * (F : ℝ))) * ∑ t ∈ Finset.range (t₀ + 1), r1 ^ t := by
          simp_rw [hpow_r1, ← Finset.sum_mul, mul_comm]
      _ ≤ (3 / (2 * (F : ℝ))) * ((110 / 9 : ℝ) * (F : ℝ) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (55 / 3 : ℝ) * ((F : ℝ) ^ ((1 : ℝ) / 8) / (F : ℝ)) := by ring
      _ = (55 / 3 : ℝ) * ((F : ℝ) ^ (-(7 : ℝ) / 8)) := by rw [hFsplit]
  have hpart2 :
      ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀),
        (2 : ℝ) ^ ((t : ℝ) / 8) * min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) ≤
      (20 / 9 : ℝ) * ((F : ℝ) ^ (-(7 : ℝ) / 8)) := by
    have hterm : ∀ t : ℕ, (2 : ℝ) ^ ((t : ℝ) / 8) * ((2 ^ t : ℝ)⁻¹) = r2 ^ t := fun t => by
      dsimp only [r2]
      rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_neg (by positivity),
        ← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hshift : ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀), r2 ^ t ≤
        r2 ^ (t₀ + 1) * ∑ k ∈ Finset.range N, r2 ^ k := by
      rw [Finset.mul_sum]
      calc ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀), r2 ^ t
          = ∑ k ∈ (Finset.range N).filter (fun k => k + (t₀ + 1) < N), r2 ^ (t₀ + 1) * r2 ^ k := by
            refine Finset.sum_bij'
              (fun t _ => t - (t₀ + 1)) (fun k _ => k + (t₀ + 1))
              (fun t ht => by
                have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
                have h2 := (Finset.mem_filter.mp ht).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
              (fun k hk => by
                have h2 := (Finset.mem_filter.mp hk).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
              (fun t ht => by have := (Finset.mem_filter.mp ht).2; omega)
              (fun k _ => by omega)
              (fun t ht => by
                have h2 := (Finset.mem_filter.mp ht).2
                rw [← pow_add, show t₀ + 1 + (t - (t₀ + 1)) = t by omega])
        _ ≤ ∑ k ∈ Finset.range N, r2 ^ (t₀ + 1) * r2 ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hgeo2 : ∑ k ∈ Finset.range N, r2 ^ k ≤ (20 / 9 : ℝ) := by
      have h1 : r2 < 1 := by linarith
      rw [geom_sum_eq (ne_of_lt h1)]
      have hnum : 1 - r2 ^ N ≤ 1 := by
        have h0 : 0 ≤ r2 ^ N := by positivity
        linarith
      have hden : (9 / 20 : ℝ) ≤ 1 - r2 := by linarith
      have hneg : (r2 ^ N - 1) / (r2 - 1) = (1 - r2 ^ N) / (1 - r2) := by
        have hne : 1 - r2 ≠ 0 := by linarith
        have hne' : r2 - 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [hneg, div_le_iff₀ (by linarith : 0 < 1 - r2)]
      nlinarith
    have hr2_t0 : r2 ^ (t₀ + 1) ≤ (F : ℝ) ^ (-(7 : ℝ) / 8) := by
      dsimp only [r2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(7 : ℝ) / 8) * ((t₀ + 1 : ℕ) : ℝ) = ((t₀ + 1 : ℕ) : ℝ) * (-(7 : ℝ) / 8) by ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [show (-(7 : ℝ) / 8) = -((7 : ℝ) / 8) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hFpos)]
      apply inv_anti₀ (by positivity)
      exact Real.rpow_le_rpow (le_of_lt hFpos) (le_of_lt ht0_gt) (by norm_num)
    calc ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀),
            (2 : ℝ) ^ ((t : ℝ) / 8) * min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹)
        ≤ ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀), (2 : ℝ) ^ ((t : ℝ) / 8) * ((2 ^ t : ℝ)⁻¹) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ∑ t ∈ (Finset.range N).filter (fun t => ¬t ≤ t₀), r2 ^ t := Finset.sum_congr rfl fun t _ => hterm t
      _ ≤ r2 ^ (t₀ + 1) * ∑ k ∈ Finset.range N, r2 ^ k := hshift
      _ ≤ (F : ℝ) ^ (-(7 : ℝ) / 8) * (20 / 9 : ℝ) :=
          mul_le_mul hr2_t0 hgeo2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (20 / 9 : ℝ) * ((F : ℝ) ^ (-(7 : ℝ) / 8)) := by ring
  have hFr_nn : (0 : ℝ) ≤ (F : ℝ) ^ (-(7 : ℝ) / 8) := by positivity
  linarith

/-- Expected total load of initially heavy bases (`load > 2 F B`) is `≤ (3 / F) * M`. -/
private lemma expected_heavyBaseLoad_le {H μ ϱ fExp numH : ℕ}
    (hϱμ : ϱ ≤ μ) (hf1 : 1 ≤ fExp) (hfϱ : fExp ≤ ϱ) (hnumH : 1 ≤ numH)
    (eV : Fin H → ℕ) (heV : ∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hmean_le : ∀ v, ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B)
    (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)))
    (hVk : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :
    let F : ℕ := 2 ^ fExp
    let heavyLoad (idx : Fin numH) : ℝ :=
      ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
        if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 > 2 * (F : ℝ) * B
        then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 else 0
    (∑ idx : Fin numH, heavyLoad idx) / (numH : ℝ) ≤
      (3 / (F : ℝ)) * ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x := by
  intro F heavyLoad
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hFB_pos : (0 : ℝ) < (F : ℝ) * B := mul_pos hFpos hB
  have hnumR : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH
  have hperV : ∀ v : Fin H,
      (∑ idx : Fin numH, ∑ p : Fin (2 ^ (μ - eV v)),
        if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 > 2 * (F : ℝ) * B
        then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 else 0) / (numH : ℝ) ≤
      (3 / (F : ℝ)) * ∑ x : Fin (2 ^ μ), load v x := by
    intro v
    set k := μ - eV v
    have hk_lo : μ - ϱ ≤ k := by have := (heV v).2; omega
    have hk_hi : k < μ := by have := (heV v).1; omega
    have hμk : μ - k = eV v := by have := (heV v).2; omega
    have hϱj : ϱ - (ϱ - eV v) = eV v := by have := (heV v).2; omega
    have hmean_eq : ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x =
        ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) := by
      have hpow : (2 ^ μ : ℝ) = (2 ^ k : ℝ) * ((2 ^ eV v : ℕ) : ℝ) := by
        push_cast; rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp
    have hmean_fb : ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x ≤ (F : ℝ) * B := by
      rw [hmean_eq]; exact hmean_le v
    have hpt : ∀ (idx : Fin numH) (p : Fin (2 ^ k)),
        (if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 > 2 * (F : ℝ) * B
          then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 else 0) ≤
        (2 / ((F : ℝ) * B)) *
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2 := by
      intro idx p
      have hsubEq : baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x := by
        unfold baseSubLoad; rw [hϱj, hμk]
      rw [hsubEq]
      set L := ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x
      set m := ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x
      split_ifs with hgt
      · have hdiff1 : (F : ℝ) * B ≤ L - m := by linarith
        have hdiff2 : L / 2 ≤ L - m := by linarith
        have hsq : ((F : ℝ) * B) * (L / 2) ≤ (L - m) ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hFB_pos]; linarith
      · positivity
    have hVk_v := hVk (load v) k hk_lo hk_hi
    have hratio : 1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 3 / 2 := by
      have hle : (2 ^ (μ - k) : ℝ) ≤ (2 ^ ϱ : ℝ) := by
        rw [hμk]; exact pow_le_pow_right₀ (by norm_num) (heV v).2
      have h2r : (0 : ℝ) < 2 * (2 ^ ϱ : ℝ) := by positivity
      have hdiv : (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2r]; linarith
      linarith
    have hsq_le : ∑ x : Fin (2 ^ μ), (load v x) ^ 2 ≤ B * ∑ x : Fin (2 ^ μ), load v x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by nlinarith [(hload v x).1, (hload v x).2]
    have hsum_nn : 0 ≤ ∑ x : Fin (2 ^ μ), (load v x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    calc (∑ idx : Fin numH, ∑ p : Fin (2 ^ k),
            if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 > 2 * (F : ℝ) * B
            then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (ϱ - eV v) p.1 else 0) / (numH : ℝ)
        ≤ (∑ idx : Fin numH, ∑ p : Fin (2 ^ k),
            (2 / ((F : ℝ) * B)) *
              ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
                ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2) / (numH : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun p _ => hpt idx p) (le_of_lt hnumR)
      _ = (2 / ((F : ℝ) * B)) *
            ((∑ idx : Fin numH, ∑ p : Fin (2 ^ k),
              ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
                ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2) / (numH : ℝ)) := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ (2 / ((F : ℝ) * B)) * ((1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (load v x) ^ 2) :=
          mul_le_mul_of_nonneg_left hVk_v (by positivity)
      _ ≤ (2 / ((F : ℝ) * B)) * ((3 / 2 : ℝ) * (B * ∑ x : Fin (2 ^ μ), load v x)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hratio hsq_le hsum_nn (by norm_num)
      _ = (3 / (F : ℝ)) * ∑ x : Fin (2 ^ μ), load v x := by field_simp [ne_of_gt hB, ne_of_gt hFpos]
  dsimp only [heavyLoad]
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => hperV v

/-- Expected initial mark count at `(v, jV v + t)` is bounded by `min(3/(2F), 2^{-t}) * (2^μ / 2^{eV v})`. -/
private lemma expected_baseInitMark_le {H μ ϱ fExp numH : ℕ}
    (hϱμ : ϱ ≤ μ) (hf1 : 1 ≤ fExp) (_hfϱ : fExp ≤ ϱ) (hnumH : 1 ≤ numH)
    (eV : Fin H → ℕ) (heV : ∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hmean_le : ∀ v, ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B)
    (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)))
    (hMix : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1),
          ∑ x' ∈ (Finset.univ.filter
            (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = y.1)).erase x,
            g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)
    (v : Fin H) (t : ℕ) (ht : t ≤ eV v) :
    let F : ℕ := 2 ^ fExp
    let j : ℕ := ϱ - eV v + t
    (∑ idx : Fin numH,
      ((Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
        baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ)) / (numH : ℝ) ≤
      min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
  intro F j
  have hF2 : (2 : ℝ) ≤ (F : ℝ) := by
    have : 2 ≤ F := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hf1)
    exact_mod_cast this
  have hFpos : (0 : ℝ) < (F : ℝ) := by linarith
  have hFB_pos : (0 : ℝ) < (F : ℝ) * B := mul_pos hFpos hB
  have hnumR : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH
  have h2F_pos : (0 : ℝ) < 2 * (F : ℝ) * B := by linarith
  by_cases htop : t = eV v
  · -- Leaf level (`j = ϱ`): every leaf has load `≤ B ≤ 2 F B`, so count = 0!
    have hjϱ : j = ϱ := by dsimp only [j]; have := (heV v).2; omega
    have hzero : ∀ idx : Fin numH,
        (Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
          baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card = 0 := by
      intro idx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      push Not
      have hleB : baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 ≤ B := by
        have hsub0 : ϱ - j = 0 := by omega
        unfold baseSubLoad; rw [hsub0]
        simp only [Nat.shiftRight_zero]
        by_cases hlt : p.1 < 2 ^ μ
        · set x₀ := (θPerm idx).symm ⟨p.1, hlt⟩
          rw [Finset.sum_eq_single x₀]
          · exact (hload v x₀).2
          · intro x hx hne
            have hEq := (Finset.mem_filter.mp hx).2
            exact absurd ((θPerm idx).injective (Fin.ext (by simp [x₀, hEq]))) hne
          · intro hm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, by simp [x₀]⟩) hm
        · have hempty : Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 = p.1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _; exact ne_of_lt (lt_of_lt_of_le (θPerm idx x).2 (not_lt.mp hlt))
          rw [hempty, Finset.sum_empty]; exact le_of_lt hB
      nlinarith
    simp only [hzero, Nat.cast_zero, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  · have ht_lt : t < eV v := by omega
    set k : ℕ := μ - ϱ + j
    have hk_eq : k = μ - eV v + t := by dsimp only [k, j]; have := (heV v).2; omega
    have hk_lo : μ - ϱ ≤ k := by omega
    have hk_hi : k < μ := by have := (heV v).2; omega
    have hμk : μ - k = eV v - t := by have := (heV v).2; omega
    have hϱj : ϱ - j = eV v - t := by dsimp only [j]; have := (heV v).2; omega
    have hsum_le_sv : ∑ x : Fin (2 ^ μ), load v x ≤ ((F : ℝ) * B) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
      have hm := hmean_le v
      have h2ev : (0 : ℝ) < ((2 ^ eV v : ℕ) : ℝ) := by positivity
      have h2μ : (0 : ℝ) < (2 ^ μ : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ h2ev]
      calc (∑ x : Fin (2 ^ μ), load v x) * ((2 ^ eV v : ℕ) : ℝ)
          = ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) * (2 ^ μ : ℝ) := by
            field_simp [ne_of_gt h2μ]
        _ ≤ ((F : ℝ) * B) * (2 ^ μ : ℝ) := mul_le_mul_of_nonneg_right hm (le_of_lt h2μ)
    rw [min_mul_of_nonneg _ _ (by positivity)]
    apply le_min
    · -- Bound 1 via `V_k` (`≤ (3 / (2 * F)) * (2^μ / sV v)`)
      have hmean_fb : ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x ≤ (F : ℝ) * B := by
        have hpow_le : ((2 ^ eV v : ℕ) : ℝ) ≤ (2 ^ μ : ℝ) / (2 ^ k : ℝ) * (2 ^ t : ℝ) := by
          have hpow : (2 ^ μ : ℝ) = (2 ^ k : ℝ) * ((2 ^ (eV v - t) : ℕ) : ℝ) := by
            push_cast; rw [← pow_add]; congr 1; omega
          rw [hpow, mul_div_cancel_left₀ _ (by positivity)]
          push_cast; rw [← pow_add, Nat.sub_add_cancel ht]
        have h1 : (2 ^ k : ℝ)⁻¹ * ∑ x : Fin (2 ^ μ), load v x ≤
            ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) := by
          have hpow : (2 ^ μ : ℝ) = (2 ^ k : ℝ) * ((2 ^ (eV v - t) : ℕ) : ℝ) := by
            push_cast; rw [← pow_add]; congr 1; omega
          have hle_pow : ((2 ^ (eV v - t) : ℕ) : ℝ) ≤ ((2 ^ eV v : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
          have hsnn : 0 ≤ ∑ x : Fin (2 ^ μ), load v x := Finset.sum_nonneg fun x _ => (hload v x).1
          rw [hpow]
          have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
          have h2d : ((2 ^ (eV v - t) : ℕ) : ℝ) ≠ 0 := by positivity
          calc (2 ^ k : ℝ)⁻¹ * ∑ x : Fin (2 ^ μ), load v x
              = ((2 ^ (eV v - t) : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / ((2 ^ k : ℝ) * ((2 ^ (eV v - t) : ℕ) : ℝ))) := by
                field_simp [h2k, h2d]
            _ ≤ ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / ((2 ^ k : ℝ) * ((2 ^ (eV v - t) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hle_pow (div_nonneg hsnn (by positivity))
        exact le_trans h1 (hmean_le v)
      have hpt : ∀ idx : Fin numH,
          ((Finset.univ.filter fun p : Fin (2 ^ k) =>
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ) ≤
          (((F : ℝ) * B) ^ 2)⁻¹ * ∑ p : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2 := by
        intro idx
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        simp only [Nat.cast_one]
        calc ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) =>
                baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B), (1 : ℝ)
            ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) =>
                baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B),
                (((F : ℝ) * B) ^ 2)⁻¹ *
                  ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
                    ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2 := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hgt : baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B :=
                (Finset.mem_filter.mp hp).2
              unfold baseSubLoad at hgt; rw [hϱj, ← hμk] at hgt
              rw [inv_mul_eq_div, one_le_div (by positivity)]
              nlinarith
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have hVk := (hMix (load v) k hk_lo hk_hi).1
      have hratio : 1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 3 / 2 := by
        have hle : (2 ^ (μ - k) : ℝ) ≤ (2 ^ ϱ : ℝ) := by
          rw [hμk]; exact pow_le_pow_right₀ (by norm_num) (le_trans (Nat.sub_le _ _) (heV v).2)
        have h2r : (0 : ℝ) < 2 * (2 ^ ϱ : ℝ) := by positivity
        have hdiv : (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 1 / 2 := by rw [div_le_iff₀ h2r]; linarith
        linarith
      have hsq_le : ∑ x : Fin (2 ^ μ), (load v x) ^ 2 ≤ B * ∑ x : Fin (2 ^ μ), load v x := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => by nlinarith [(hload v x).1, (hload v x).2]
      calc (∑ idx : Fin numH, ((Finset.univ.filter fun p : Fin (2 ^ k) =>
              baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ)) / (numH : ℝ)
          ≤ (∑ idx : Fin numH, (((F : ℝ) * B) ^ 2)⁻¹ * ∑ p : Fin (2 ^ k),
              ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
                ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2) / (numH : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hpt idx) (le_of_lt hnumR)
        _ = (((F : ℝ) * B) ^ 2)⁻¹ *
              ((∑ idx : Fin numH, ∑ p : Fin (2 ^ k),
                ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1), load v x) -
                  ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), load v x) ^ 2) / (numH : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (((F : ℝ) * B) ^ 2)⁻¹ * ((1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (load v x) ^ 2) :=
            mul_le_mul_of_nonneg_left hVk (by positivity)
        _ ≤ (((F : ℝ) * B) ^ 2)⁻¹ * ((3 / 2 : ℝ) * (B * ∑ x : Fin (2 ^ μ), load v x)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hratio hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        _ ≤ (((F : ℝ) * B) ^ 2)⁻¹ * ((3 / 2 : ℝ) * (B * (((F : ℝ) * B) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le_sv (le_of_lt hB)) (by norm_num)
        _ = (3 / (2 * (F : ℝ))) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hFpos, ne_of_gt hB]
    · -- Bound 2 via `U_k` (`≤ 2^{-t} * (2^μ / sV v)`)
      let g (x : Fin (2 ^ μ)) : ℝ := load v x / (2 * (F : ℝ) * B)
      have hg_nn : ∀ x, 0 ≤ g x := fun x => div_nonneg (hload v x).1 (le_of_lt h2F_pos)
      have hg_half : ∀ x, g x ≤ 1 / 2 := fun x => by
        dsimp only [g]; rw [div_le_iff₀ h2F_pos]; nlinarith [(hload v x).2]
      have hpt : ∀ idx : Fin numH,
          ((Finset.univ.filter fun p : Fin (2 ^ k) =>
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ) ≤
          2 * ∑ p : Fin (2 ^ k),
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1),
              ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = p.1)).erase x,
                g x * g x' := by
        intro idx
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        simp only [Nat.cast_one]
        calc ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) =>
                baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B), (1 : ℝ)
            ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) =>
                baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B),
                2 * ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1),
                  ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = p.1)).erase x,
                    g x * g x' := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hgt : baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B :=
                (Finset.mem_filter.mp hp).2
              unfold baseSubLoad at hgt; rw [hϱj, ← hμk] at hgt
              set bkt := Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1)
              set S := ∑ x ∈ bkt, g x
              have hS1 : 1 < S := by dsimp only [S, g]; rw [← Finset.sum_div, one_lt_div h2F_pos]; exact hgt
              have hsq : S ^ 2 = (∑ x ∈ bkt, (g x) ^ 2) + ∑ x ∈ bkt, ∑ x' ∈ bkt.erase x, g x * g x' := by
                dsimp only [S]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [← Finset.add_sum_erase bkt (fun x' => g x * g x') hx, sq]
              have hdiag : ∑ x ∈ bkt, (g x) ^ 2 ≤ (1 / 2 : ℝ) * S := by
                dsimp only [S]; rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun x _ => by nlinarith [hg_nn x, hg_half x]
              nlinarith
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun p =>
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
                Finset.sum_nonneg fun x' _ => mul_nonneg (hg_nn x) (hg_nn x'))
      have hUk := (hMix g k hk_lo hk_hi).2
      have hsum_g : ∑ x : Fin (2 ^ μ), g x ≤ (1 / 2 : ℝ) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
        dsimp only [g]; rw [← Finset.sum_div, div_le_iff₀ h2F_pos]
        calc ∑ x : Fin (2 ^ μ), load v x
            ≤ ((F : ℝ) * B) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := hsum_le_sv
          _ = (1 / 2 : ℝ) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) * (2 * (F : ℝ) * B) := by ring
      have hsum_g_nn : 0 ≤ ∑ x : Fin (2 ^ μ), g x := Finset.sum_nonneg fun x _ => hg_nn x
      have hterm1 : 2 * (((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2) ≤
          (1 / 2 : ℝ) * ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
        have hpow : (2 ^ k : ℝ) = ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) * (2 ^ t : ℝ) := by
          have h2ev : ((2 ^ eV v : ℕ) : ℝ) ≠ 0 := by positivity
          rw [eq_comm, div_mul_eq_mul_div, div_eq_iff h2ev]
          push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
        have hsq : (∑ x : Fin (2 ^ μ), g x) ^ 2 ≤ ((1 / 2 : ℝ) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hsum_g_nn hsum_g 2
        calc 2 * (((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2)
            ≤ 2 * (((2 ^ k : ℝ)⁻¹) * ((1 / 2 : ℝ) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) * ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
              rw [hpow]; field_simp
      have hterm2 : 2 * (((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) ≤
          (1 / 2 : ℝ) * ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
        have hg2 : ∑ x : Fin (2 ^ μ), (g x) ^ 2 ≤ (1 / 2 : ℝ) * ∑ x : Fin (2 ^ μ), g x := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => by nlinarith [hg_nn x, hg_half x]
        have hratio : (2 ^ (μ - k) : ℝ) / (2 ^ ϱ : ℝ) ≤ ((2 ^ t : ℝ)⁻¹) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ ϱ), inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ t)]
          rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
        calc 2 * (((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)
            = ((2 ^ (μ - k) : ℝ) / (2 ^ ϱ : ℝ)) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by ring
          _ ≤ ((2 ^ t : ℝ)⁻¹) * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)))) :=
              mul_le_mul hratio (le_trans hg2 (mul_le_mul_of_nonneg_left hsum_g (by norm_num)))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ ≤ (1 / 2 : ℝ) * ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
              have hnn : 0 ≤ ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by positivity
              linarith
      calc (∑ idx : Fin numH, ((Finset.univ.filter fun p : Fin (2 ^ k) =>
              baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ)) / (numH : ℝ)
          ≤ (∑ idx : Fin numH, 2 * ∑ p : Fin (2 ^ k),
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1),
                ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = p.1)).erase x,
                  g x * g x') / (numH : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hpt idx) (le_of_lt hnumR)
        _ = 2 * ((∑ idx : Fin numH, ∑ p : Fin (2 ^ k),
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = p.1),
                ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = p.1)).erase x,
                  g x * g x') / (numH : ℝ)) := by rw [← Finset.mul_sum]; ring
        _ ≤ 2 * (((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
              ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :=
            mul_le_mul_of_nonneg_left hUk (by norm_num)
        _ = 2 * (((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2) +
              2 * (((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) := by ring
        _ ≤ (2 ^ t : ℝ)⁻¹ * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by linarith

/-- Expected count of marked bases across all positions is `≤ 46 * F^{-7/8} * ∑ (2^μ / sV v)`. -/
private lemma expected_markedBaseCount_le {H E μ ϱ Δ D_full fExp numH : ℕ}
    (hϱμ : ϱ ≤ μ) (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full) (hf1 : 1 ≤ fExp) (hfϱ : fExp ≤ ϱ) (hnumH : 1 ≤ numH)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
    (hActDeg : ∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ)
    (hFullDeg : ∀ v, (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)))
    (hMix : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1),
          ∑ x' ∈ (Finset.univ.filter
            (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = y.1)).erase x,
            g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :
    let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
    let F : ℕ := 2 ^ fExp
    let eV := baseExp H E μ ϱ fExp src dst stepOf B load
    (∑ idx : Fin numH, ∑ v : Fin H,
      ((Finset.univ.filter fun p : Fin (2 ^ (μ - eV v)) =>
        baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (ϱ - eV v) p.1 = true).card : ℝ)) /
      (numH : ℝ) ≤
      (46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ) := by
  intro stepOf F eV
  have hstep64 : ∀ e, 64 ≤ stepOf e := fun e => edgeStep_ge_64 hΔ hD (isTeth e)
  have hstep1 : ∀ e, 1 ≤ stepOf e := fun e => le_trans (by omega) (hstep64 e)
  have hspec := baseExp_spec hfϱ src dst stepOf hstep64 B hB load hload
  have hmean_le : ∀ v, ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B := fun v => by
    have h0 := (baseExpInit_spec hfϱ B hB load hload v).2.2.1
    have hle : ((2 ^ eV v : ℕ) : ℝ) ≤ ((2 ^ baseExpInit H μ ϱ fExp B load v : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (hspec.1 v).2.1
    exact le_trans (mul_le_mul_of_nonneg_right hle
      (div_nonneg (Finset.sum_nonneg fun x _ => (hload v x).1) (by positivity))) h0
  have hnumR : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH
  have hF2 : 2 ≤ F := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hf1)
  let Em (v : Fin H) (j : ℕ) : ℝ :=
    (∑ idx : Fin numH,
      ((Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
        baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v j p.1 = true).card : ℝ)) /
      (numH : ℝ)
  have hEm_nn : ∀ v j, 0 ≤ Em v j := fun v j =>
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hnumR)
  let Wb (v : Fin H) : ℝ :=
    ∑ t ∈ Finset.range (eV v + 1), (2 : ℝ) ^ ((t : ℝ) / 8) * Em v (ϱ - eV v + t)
  have hWb_nn : ∀ v, 0 ≤ Wb v := fun v =>
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hEm_nn v _)
  have hEm_rec : ∀ v t, t ≤ eV v →
      Em v (ϱ - eV v + t) ≤
        min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
          Em (dst e) (ϱ - eV v + t + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
          Em (src e) (ϱ - eV v + t + stepOf e)) := by
    intro v t ht
    set j := ϱ - eV v + t
    have hj : j ≤ ϱ := by have hvle : eV v ≤ ϱ := (hspec.1 v).2.2; dsimp only [j]; omega
    have hinit := expected_baseInitMark_le hϱμ hf1 hfϱ hnumH eV (fun u => ⟨(hspec.1 u).1, (hspec.1 u).2.2⟩)
      load B hB hload hmean_le θPerm hMix v t ht
    have havg : Em v j ≤
        (∑ idx : Fin numH,
          ((Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ)) / (numH : ℝ) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ), Em (dst e) (j + stepOf e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ), Em (src e) (j + stepOf e)) := by
      dsimp only [Em]
      have hpt : ∀ idx : Fin numH,
          ((Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
            baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v j p.1 = true).card : ℝ) ≤
          ((Finset.univ.filter fun p : Fin (2 ^ (μ - ϱ + j)) =>
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v j p.1 > 2 * (F : ℝ) * B).card : ℝ) +
          (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ j + stepOf e ≤ ϱ),
            ((Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
              baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) (dst e) (j + stepOf e) q.1 = true).card : ℝ)) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ j + stepOf e ≤ ϱ),
            ((Finset.univ.filter fun q : Fin (2 ^ (μ - ϱ + (j + stepOf e))) =>
              baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) (src e) (j + stepOf e) q.1 = true).card : ℝ)) := by
        intro idx
        exact_mod_cast baseMark_card_rec hϱμ src dst shift stepOf hstep1 (fun x => θPerm idx x) load (fun u x => (hload u x).1) (2 * (F : ℝ) * B) v j hj
      calc _ ≤ (∑ idx : Fin numH, _) / (numH : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hpt idx) (le_of_lt hnumR)
        _ = _ := by
            simp only [Finset.sum_add_distrib, add_div]
            congr 1; congr 1
            · rw [Finset.sum_comm, Finset.sum_div]
            · rw [Finset.sum_comm, Finset.sum_div]
    linarith
  have hWb_rec : ∀ v : Fin H,
      Wb v ≤ (23 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))) +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wb (dst e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wb (src e)) := by
    intro v
    have hshift_edge : ∀ (pred : Fin E → Prop) [DecidablePred pred] (other : Fin E → Fin H),
        (∀ e, pred e → eV (other e) ≤ eV v + stepOf e / 2 ∧ eV v ≤ eV (other e) + stepOf e / 2) →
        ∑ t ∈ Finset.range (eV v + 1),
          (2 : ℝ) ^ ((t : ℝ) / 8) *
            (∑ e ∈ Finset.univ.filter (fun e => pred e ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
              Em (other e) (ϱ - eV v + t + stepOf e)) ≤
        ∑ e ∈ Finset.univ.filter pred, ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * Wb (other e) := by
      intro pred _ other hsm
      have hcomm :
          ∑ t ∈ Finset.range (eV v + 1),
            (2 : ℝ) ^ ((t : ℝ) / 8) *
              (∑ e ∈ Finset.univ.filter (fun e => pred e ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
                Em (other e) (ϱ - eV v + t + stepOf e)) =
          ∑ e ∈ Finset.univ.filter pred,
            ∑ t ∈ (Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ),
              (2 : ℝ) ^ ((t : ℝ) / 8) * Em (other e) (ϱ - eV v + t + stepOf e) := by
        simp_rw [Finset.mul_sum]
        have hite : ∀ t ∈ Finset.range (eV v + 1),
            ∑ e ∈ Finset.univ.filter (fun e => pred e ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
              (2 : ℝ) ^ ((t : ℝ) / 8) * Em (other e) (ϱ - eV v + t + stepOf e) =
            ∑ e ∈ Finset.univ.filter pred,
              if ϱ - eV v + t + stepOf e ≤ ϱ then
                (2 : ℝ) ^ ((t : ℝ) / 8) * Em (other e) (ϱ - eV v + t + stepOf e) else 0 := fun t _ => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e; simp
        rw [Finset.sum_congr rfl hite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_filter]
      rw [hcomm]
      refine Finset.sum_le_sum fun e he => ?_
      have hpe : pred e := (Finset.mem_filter.mp he).2
      have hsm_e := hsm e hpe
      have hv_le := (hspec.1 v).2.2
      have hu_le := (hspec.1 (other e)).2.2
      have h2_16 : ∀ t, ϱ - eV v + t + stepOf e ≤ ϱ →
          let t' := t + stepOf e + eV (other e) - eV v
          t' < eV (other e) + 1 ∧ ϱ - eV (other e) + t' = ϱ - eV v + t + stepOf e ∧
          (2 : ℝ) ^ ((t : ℝ) / 8) ≤ ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * (2 : ℝ) ^ ((t' : ℝ) / 8) := by
        intro t hle t'
        have hv_le' : eV v ≤ ϱ := hv_le
        have hu_le' : eV (other e) ≤ ϱ := hu_le
        have hgap : stepOf e / 2 + t ≤ t' := by dsimp only [t']; omega
        refine ⟨by dsimp only [t']; omega, by dsimp only [t']; omega, ?_⟩
        rw [← Real.rpow_natCast (2 : ℝ) (stepOf e / 16), ← Real.rpow_neg (by positivity),
          ← Real.rpow_add (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h16R : ((stepOf e / 16 : ℕ) : ℝ) * 8 + (t : ℝ) ≤ (t' : ℝ) := by
          exact_mod_cast (by omega : stepOf e / 16 * 8 + t ≤ t')
        linarith
      dsimp only [Wb]; rw [Finset.mul_sum]
      calc ∑ t ∈ (Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ),
              (2 : ℝ) ^ ((t : ℝ) / 8) * Em (other e) (ϱ - eV v + t + stepOf e)
          ≤ ∑ t ∈ (Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ),
              ((2 : ℝ) ^ (stepOf e / 16))⁻¹ *
                ((2 : ℝ) ^ (((t + stepOf e + eV (other e) - eV v : ℕ) : ℝ) / 8) *
                  Em (other e) (ϱ - eV (other e) + (t + stepOf e + eV (other e) - eV v))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hle := (Finset.mem_filter.mp ht).2
            have hg := h2_16 t hle
            rw [← mul_assoc, hg.2.1]
            exact mul_le_mul_of_nonneg_right hg.2.2 (hEm_nn _ _)
        _ ≤ ∑ t' ∈ Finset.range (eV (other e) + 1),
              ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * ((2 : ℝ) ^ ((t' : ℝ) / 8) * Em (other e) (ϱ - eV (other e) + t')) := by
            let mapT (t : ℕ) : ℕ := t + stepOf e + eV (other e) - eV v
            have hinj : ∀ t₁ ∈ (Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ),
                ∀ t₂ ∈ (Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ),
                mapT t₁ = mapT t₂ → t₁ = t₂ := by
              intro t₁ _ t₂ _ hEq
              dsimp only [mapT] at hEq; omega
            have hsub_img : ((Finset.range (eV v + 1)).filter (fun t => ϱ - eV v + t + stepOf e ≤ ϱ)).image mapT ⊆
                Finset.range (eV (other e) + 1) := by
              intro t' ht'
              rcases Finset.mem_image.mp ht' with ⟨t, ht, rfl⟩
              exact Finset.mem_range.mpr (h2_16 t (Finset.mem_filter.mp ht).2).1
            have heq_img := (Finset.sum_image (f := fun (t' : ℕ) =>
              ((2 : ℝ) ^ (stepOf e / 16))⁻¹ * ((2 : ℝ) ^ ((t' : ℝ) / 8) * Em (other e) (ϱ - eV (other e) + t'))) hinj).symm
            rw [heq_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (by positivity) (hEm_nn _ _))
    have hmul_sum : Wb v ≤
        (∑ t ∈ Finset.range (eV v + 1),
          (2 : ℝ) ^ ((t : ℝ) / 8) * (min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)))) +
        (∑ t ∈ Finset.range (eV v + 1),
          (2 : ℝ) ^ ((t : ℝ) / 8) *
            (∑ e ∈ Finset.univ.filter (fun e => src e = v ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
              Em (dst e) (ϱ - eV v + t + stepOf e))) +
        (∑ t ∈ Finset.range (eV v + 1),
          (2 : ℝ) ^ ((t : ℝ) / 8) *
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v ∧ ϱ - eV v + t + stepOf e ≤ ϱ),
              Em (src e) (ϱ - eV v + t + stepOf e))) := by
      dsimp only [Wb]
      calc ∑ t ∈ Finset.range (eV v + 1), (2 : ℝ) ^ ((t : ℝ) / 8) * Em v (ϱ - eV v + t)
          ≤ ∑ t ∈ Finset.range (eV v + 1), (2 : ℝ) ^ ((t : ℝ) / 8) * _ :=
            Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
              (hEm_rec v t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) (by positivity)
        _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ t ∈ Finset.range (eV v + 1),
        (2 : ℝ) ^ ((t : ℝ) / 8) * (min (3 / (2 * (F : ℝ))) ((2 ^ t : ℝ)⁻¹) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))) ≤
        23 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_pow_eighth_min_le F hF2 (eV v + 1)) (by positivity)
    have hsrc_bd := hshift_edge (fun e => src e = v) dst (fun e he => by
      have h := hspec.2.2 e; rw [he] at h; exact ⟨h.2, h.1⟩)
    have hdst_bd := hshift_edge (fun e => dst e = v) src (fun e he => by
      have h := hspec.2.2 e; rw [he] at h; exact ⟨h.1, h.2⟩)
    linarith
  have hsum_Wb := sum_le_two_mul_base_of_contraction src dst
    (fun e => ((2 : ℝ) ^ (stepOf e / 16))⁻¹) (fun _ => by positivity)
    (fun v => sum_incident_edge_weight_le hΔ hD src dst isTeth hActDeg hFullDeg v)
    Wb (fun v => 23 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)))
    hWb_nn hWb_rec
  have hLHS_eq :
      (∑ idx : Fin numH, ∑ v : Fin H,
        ((Finset.univ.filter fun p : Fin (2 ^ (μ - eV v)) =>
          baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (ϱ - eV v) p.1 = true).card : ℝ)) /
        (numH : ℝ) = ∑ v : Fin H, Em v (ϱ - eV v) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [Em]
    have hv_le : eV v ≤ ϱ := (hspec.1 v).2.2
    have hexp : μ - ϱ + (ϱ - eV v) = μ - eV v := by omega
    congr 1; refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    refine Finset.card_bij'
      (fun p _ => ⟨p.1, by rw [hexp]; exact p.2⟩)
      (fun p _ => ⟨p.1, by rw [← hexp]; exact p.2⟩)
      (fun p hp => by simpa [Finset.mem_filter] using hp)
      (fun p hp => by simpa [Finset.mem_filter] using hp)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hEm_le_Wb : ∀ v : Fin H, Em v (ϱ - eV v) ≤ Wb v := fun v => by
    dsimp only [Wb]
    have hmem : 0 ∈ Finset.range (eV v + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have h0 := Finset.single_le_sum (s := Finset.range (eV v + 1))
      (f := fun (t : ℕ) => (2 : ℝ) ^ ((t : ℝ) / 8) * Em v (ϱ - eV v + t))
      (fun t _ => mul_nonneg (by positivity) (hEm_nn v _)) hmem
    simpa using h0
  calc _ = ∑ v : Fin H, Em v (ϱ - eV v) := hLHS_eq
    _ ≤ ∑ v : Fin H, Wb v := Finset.sum_le_sum fun v _ => hEm_le_Wb v
    _ ≤ 2 * ∑ v : Fin H, (23 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * ((2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ))) := hsum_Wb
    _ = (46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; ring

/-- Expected total count of overflowing active contacts is `≤ (3 K₁² / (2 F² B)) * M`. -/
private lemma expected_contactOverflow_le {H E μ ϱ fExp K₁ numH : ℕ}
    (hϱμ : ϱ ≤ μ) (hf1 : 1 ≤ fExp) (_hfϱ : fExp ≤ ϱ) (hK1_pos : 1 ≤ K₁) (hnumH : 1 ≤ numH)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
    (eV : Fin H → ℕ) (heV : ∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ)
    (load : Fin H → Fin (2 ^ μ) → ℝ) (edgeW : Fin E → Fin (2 ^ μ) → ℝ) (B : ℝ) (hB : 0 < B)
    (_hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hedge : ∀ e x, 0 ≤ edgeW e x ∧ edgeW e x ≤ B)
    (hedge_le : ∀ v x,
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), edgeW e x) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩) ≤ load v x)
    (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)))
    (hVk : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :
    let F : ℕ := 2 ^ fExp
    let sV (v : Fin H) : ℕ := 2 ^ eV v
    let capE (e : Fin E) : ℝ :=
      ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
        ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) + ((F : ℝ) * B) / (K₁ : ℝ)
    (∑ idx : Fin numH, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
      ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
        (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          (θPerm idx x).1 >>> min (eV (src e)) (eV (dst e)) = c.1), edgeW e x) > capE e).card : ℝ)) /
      (numH : ℝ) ≤
      (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x := by
  intro F sV capE
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hK1R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hnumR : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH
  have hthresh_pos : (0 : ℝ) < ((F : ℝ) * B) / (K₁ : ℝ) := by positivity
  have hperE : ∀ e : Fin E,
      (∑ idx : Fin numH,
        ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
          (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
            (θPerm idx x).1 >>> min (eV (src e)) (eV (dst e)) = c.1), edgeW e x) > capE e).card : ℝ)) /
        (numH : ℝ) ≤
      (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * ∑ x : Fin (2 ^ μ), edgeW e x := by
    intro e
    set eMin := min (eV (src e)) (eV (dst e))
    set k := μ - eMin
    have heMin_lo : fExp ≤ eMin := le_min (heV (src e)).1 (heV (dst e)).1
    have heMin_hi : eMin ≤ ϱ := le_trans (min_le_left _ _) (heV (src e)).2
    have hk_lo : μ - ϱ ≤ k := by omega
    have hk_hi : k < μ := by omega
    have hμk : μ - k = eMin := by omega
    have hmin_sV : min (sV (src e)) (sV (dst e)) = 2 ^ eMin := by
      dsimp only [sV, eMin]
      rcases le_total (eV (src e)) (eV (dst e)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (Nat.pow_le_pow_right (by omega) hle)]
      · rw [min_eq_right hle, min_eq_right (Nat.pow_le_pow_right (by omega) hle)]
    have hmean_eq : ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) * ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) =
        ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), edgeW e x := by
      rw [hmin_sV]
      have hpow : (2 ^ μ : ℝ) = (2 ^ k : ℝ) * ((2 ^ eMin : ℕ) : ℝ) := by
        push_cast; rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp
    have hpt : ∀ idx : Fin numH,
        ((Finset.univ.filter fun c : Fin (2 ^ k) =>
          (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMin = c.1), edgeW e x) > capE e).card : ℝ) ≤
        ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ * ∑ c : Fin (2 ^ k),
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = c.1), edgeW e x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), edgeW e x) ^ 2 := by
      intro idx
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_one]
      calc _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin (2 ^ k) =>
              (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMin = c.1), edgeW e x) > capE e),
              ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ *
                ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = c.1), edgeW e x) -
                  ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), edgeW e x) ^ 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hgt := (Finset.mem_filter.mp hc).2
            dsimp only [capE] at hgt; rw [hmean_eq, ← hμk] at hgt
            rw [inv_mul_eq_div, one_le_div (by positivity)]
            nlinarith
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hVk_e := hVk (edgeW e) k hk_lo hk_hi
    have hratio : 1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 3 / 2 := by
      have hle : (2 ^ (μ - k) : ℝ) ≤ (2 ^ ϱ : ℝ) := by rw [hμk]; exact pow_le_pow_right₀ (by norm_num) heMin_hi
      have h2r : (0 : ℝ) < 2 * (2 ^ ϱ : ℝ) := by positivity
      have hdiv : (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ)) ≤ 1 / 2 := by rw [div_le_iff₀ h2r]; linarith
      linarith
    have hsq_le : ∑ x : Fin (2 ^ μ), (edgeW e x) ^ 2 ≤ B * ∑ x : Fin (2 ^ μ), edgeW e x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => by nlinarith [(hedge e x).1, (hedge e x).2]
    calc _ ≤ (∑ idx : Fin numH, ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ * ∑ c : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = c.1), edgeW e x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), edgeW e x) ^ 2) / (numH : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hpt idx) (le_of_lt hnumR)
      _ = ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ *
            ((∑ idx : Fin numH, ∑ c : Fin (2 ^ k),
              ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = c.1), edgeW e x) -
                ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), edgeW e x) ^ 2) / (numH : ℝ)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ * ((1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (edgeW e x) ^ 2) :=
          mul_le_mul_of_nonneg_left hVk_e (by positivity)
      _ ≤ ((((F : ℝ) * B) / (K₁ : ℝ)) ^ 2)⁻¹ * ((3 / 2 : ℝ) * (B * ∑ x : Fin (2 ^ μ), edgeW e x)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hratio hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * ∑ x : Fin (2 ^ μ), edgeW e x := by
          field_simp [ne_of_gt hFpos, ne_of_gt hB, ne_of_gt hK1R]
  have hsum_edge_le : ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false), ∑ x : Fin (2 ^ μ), edgeW e x ≤
      ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x := by
    have hpart : ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
        ∑ x : Fin (2 ^ μ), edgeW e x =
        ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false), ∑ x : Fin (2 ^ μ), edgeW e x := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => isTeth e = false))
        (t := Finset.univ) (g := src) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e; simp
    rw [← hpart]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn2 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩ :=
      Finset.sum_nonneg fun e _ => (hedge e _).1
    linarith [hedge_le v x]
  rw [Finset.sum_comm, Finset.sum_div]
  calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
          (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * ∑ x : Fin (2 ^ μ), edgeW e x :=
        Finset.sum_le_sum fun e _ => hperE e
    _ = (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) *
          ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false), ∑ x : Fin (2 ^ μ), edgeW e x := by
        rw [← Finset.mul_sum]
    _ ≤ (3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x :=
        mul_le_mul_of_nonneg_left hsum_edge_le (by positivity)

/-- Full Step 2 expected bad-base load bound combining heavy bases, marked bases, and contact overflows. -/
private lemma expected_badBaseLoad_le {H E μ ϱ Δ D_full fExp K₁ numH : ℕ}
    (hϱμ : ϱ ≤ μ) (hΔ : 1 ≤ Δ) (hD : Δ ≤ D_full) (hf1 : 1 ≤ fExp) (hfϱ : fExp ≤ ϱ)
    (hK1_pos : 1 ≤ K₁) (hnumH : 1 ≤ numH)
    (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
    (load : Fin H → Fin (2 ^ μ) → ℝ) (edgeW : Fin E → Fin (2 ^ μ) → ℝ) (B σ : ℝ) (hB : 0 < B)
    (hload : ∀ v x, 0 ≤ load v x ∧ load v x ≤ B)
    (hedge : ∀ e x, 0 ≤ edgeW e x ∧ edgeW e x ≤ B)
    (hedge_le : ∀ v x,
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), edgeW e x) +
      (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
        edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩) ≤ load v x)
    (hActDeg : ∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ)
    (hFullDeg : ∀ v, (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full)
    (hσ : (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * B) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ)
    (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)))
    (hMix : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (μ - k) = y.1),
          ∑ x' ∈ (Finset.univ.filter
            (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> (μ - k) = y.1)).erase x,
            g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :
    let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
    let F : ℕ := 2 ^ fExp
    let M : ℝ := ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x
    let eV : Fin H → ℕ := baseExp H E μ ϱ fExp src dst stepOf B load
    let sV (v : Fin H) : ℕ := 2 ^ eV v
    let jV (v : Fin H) : ℕ := ϱ - eV v
    let capE (e : Fin E) : ℝ :=
      ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
        ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) + ((F : ℝ) * B) / (K₁ : ℝ)
    let contactOver (idx : Fin numH) (e : Fin E) (c : ℕ) : Prop :=
      let eMin := min (eV (src e)) (eV (dst e))
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMin = c), edgeW e x) > capE e
    let isBad (idx : Fin numH) (v : Fin H) (p : ℕ) : Prop :=
      baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p = true ∨
      ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e))))),
        isTeth e = false ∧ contactOver idx e c.1 ∧
        let eMin := min (eV (src e)) (eV (dst e))
        ((src e = v ∧ c.1 >>> (eV v - eMin) = p) ∨
         (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shift e)).1 >>> eMin)) >>> (eV v - eMin) = p))
    let badLoad (idx : Fin numH) : ℝ :=
      ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
        @ite ℝ (isBad idx v p.1) (Classical.propDecidable _)
          (baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1) 0
    (∑ idx : Fin numH, badLoad idx) / (numH : ℝ) ≤
      (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) * (M + σ) := by
  intro stepOf F M eV sV jV capE contactOver isBad badLoad
  have hstep64 : ∀ e, 64 ≤ stepOf e := fun e => edgeStep_ge_64 hΔ hD (isTeth e)
  have hspec := baseExp_spec hfϱ src dst stepOf hstep64 B hB load hload
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hnumR : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => (hload v x).1
  have hσ_nn : 0 ≤ σ := le_trans (by positivity) hσ
  have hmean_le : ∀ v, ((2 ^ eV v : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) ≤
      ((2 ^ fExp : ℕ) : ℝ) * B := fun v => by
    have h0 := (baseExpInit_spec hfϱ B hB load hload v).2.2.1
    have hle : ((2 ^ eV v : ℕ) : ℝ) ≤ ((2 ^ baseExpInit H μ ϱ fExp B load v : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (hspec.1 v).2.1
    exact le_trans (mul_le_mul_of_nonneg_right hle
      (div_nonneg (Finset.sum_nonneg fun x _ => (hload v x).1) (by positivity))) h0
  -- Pointwise bound on `badLoad idx` via heavy + marked + 2 * contact-overflow!
  have hpt : ∀ idx : Fin numH, badLoad idx ≤
      (∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
        if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 > 2 * (F : ℝ) * B
        then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 else 0) +
      (2 * (F : ℝ) * B) * (∑ v : Fin H,
        ((Finset.univ.filter fun p : Fin (2 ^ (μ - eV v)) =>
          baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true).card : ℝ)) +
      (4 * (F : ℝ) * B) * (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
        ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
          contactOver idx e c.1).card : ℝ)) := by
    intro idx
    let S_cont (v : Fin H) : Finset (Fin (2 ^ (μ - eV v))) :=
      Finset.univ.filter fun p =>
        ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e))))),
          isTeth e = false ∧ contactOver idx e c.1 ∧
          let eMin := min (eV (src e)) (eV (dst e))
          ((src e = v ∧ c.1 >>> (eV v - eMin) = p.1) ∨
           (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shift e)).1 >>> eMin)) >>> (eV v - eMin) = p.1))
    have hcont_card : ∑ v : Fin H, (S_cont v).card ≤
        2 * ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
          (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
            contactOver idx e c.1).card := by
      let S_src (v : Fin H) := (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).biUnion fun e =>
        (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
          contactOver idx e c.1).image
          (fun c => (⟨c.1 >>> (eV v - min (eV (src e)) (eV (dst e))) % 2 ^ (μ - eV v),
            Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (μ - eV v))))
      let S_dst (v : Fin H) := (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).biUnion fun e =>
        (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
          contactOver idx e c.1).image
          (fun c => (⟨(c.1 ^^^ ((θPerm idx (shift e)).1 >>> min (eV (src e)) (eV (dst e)))) >>>
            (eV v - min (eV (src e)) (eV (dst e))) % 2 ^ (μ - eV v),
            Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (μ - eV v))))
      have hsub_v : ∀ v : Fin H, S_cont v ⊆ S_src v ∪ S_dst v := by
        intro v p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨e, c, ht, hov, hside⟩
        rcases hside with ⟨hs, heq⟩ | ⟨hd, heq⟩
        · apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hs⟩,
            Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov⟩, ?_⟩⟩
          ext; simp only [heq, Nat.mod_eq_of_lt p.2]
        · apply Finset.mem_union_right; apply Finset.mem_biUnion.mpr
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hd⟩,
            Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov⟩, ?_⟩⟩
          ext; simp only [heq, Nat.mod_eq_of_lt p.2]
      have hle_v : ∀ v : Fin H, (S_cont v).card ≤
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
            (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card) +
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
            (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card) := fun v =>
        le_trans (Finset.card_le_card (hsub_v v)) (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le))))
      have hfib_src : ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
          (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card =
          ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
            (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => isTeth e = false))
          (t := Finset.univ) (g := src) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp
      have hfib_dst : ∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
          (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card =
          ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
            (Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) => contactOver idx e c.1).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => isTeth e = false))
          (t := Finset.univ) (g := dst) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp
      calc ∑ v : Fin H, (S_cont v).card
          ≤ ∑ v : Fin H, ((∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), _) +
              (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v), _)) :=
            Finset.sum_le_sum fun v _ => hle_v v
        _ = (∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), _) +
            (∑ v : Fin H, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v), _) :=
            Finset.sum_add_distrib
        _ = 2 * ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false), _ := by rw [hfib_src, hfib_dst]; ring
    have hpt_vp : ∀ (v : Fin H) (p : Fin (2 ^ (μ - eV v))),
        @ite ℝ (isBad idx v p.1) (Classical.propDecidable _)
          (baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1) 0 ≤
        (if baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 > 2 * (F : ℝ) * B
          then baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 else 0) +
        (if baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true
          then 2 * (F : ℝ) * B else 0) +
        (if p ∈ S_cont v then 2 * (F : ℝ) * B else 0) := by
      intro v p
      set L := baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1
      have hL_nn : 0 ≤ L := Finset.sum_nonneg fun x _ => (hload v x).1
      by_cases hbad : isBad idx v p.1
      · rw [if_pos hbad]
        by_cases hgt : L > 2 * (F : ℝ) * B
        · rw [if_pos hgt]
          have h1 : (0 : ℝ) ≤ if baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
          have h2 : (0 : ℝ) ≤ if p ∈ S_cont v then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
          linarith
        · rw [if_neg hgt]; push Not at hgt
          rcases hbad with hmk | hcont
          · rw [if_pos hmk]
            have h2 : (0 : ℝ) ≤ if p ∈ S_cont v then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
            linarith
          · have hmem : p ∈ S_cont v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcont⟩
            rw [if_pos hmem]
            have h1 : (0 : ℝ) ≤ if baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
            linarith
      · rw [if_neg hbad]
        have h0 : (0 : ℝ) ≤ if L > 2 * (F : ℝ) * B then L else 0 := by split_ifs <;> linarith
        have h1 : (0 : ℝ) ≤ if baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
        have h2 : (0 : ℝ) ≤ if p ∈ S_cont v then 2 * (F : ℝ) * B else 0 := by split_ifs <;> positivity
        linarith
    have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun (v : Fin H) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (p : Fin (2 ^ (μ - eV v))) _ => hpt_vp v p
    simp only [Finset.sum_add_distrib] at hsum_all
    have hmk_eq : ∀ v : Fin H,
        ∑ p : Fin (2 ^ (μ - eV v)),
          (if baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true
            then 2 * (F : ℝ) * B else 0) =
        (2 * (F : ℝ) * B) *
          ((Finset.univ.filter fun p : Fin (2 ^ (μ - eV v)) =>
            baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true).card : ℝ) := fun v => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcont_eq : ∀ v : Fin H,
        ∑ p : Fin (2 ^ (μ - eV v)), (if p ∈ S_cont v then 2 * (F : ℝ) * B else 0) =
        (2 * (F : ℝ) * B) * ((S_cont v).card : ℝ) := fun v => by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hmk_eq, hcont_eq, ← Finset.mul_sum] at hsum_all
    have hcontR : (∑ v : Fin H, ((S_cont v).card : ℝ)) ≤
        2 * ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
          ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
            contactOver idx e c.1).card : ℝ) := by exact_mod_cast hcont_card
    have hmul_cont : (2 * (F : ℝ) * B) * (∑ v : Fin H, ((S_cont v).card : ℝ)) ≤
        (4 * (F : ℝ) * B) * (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
          ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
            contactOver idx e c.1).card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hcontR (by positivity : (0 : ℝ) ≤ 2 * (F : ℝ) * B)
      linarith
    dsimp only [badLoad]; linarith
  have h1 := expected_heavyBaseLoad_le hϱμ hf1 hfϱ hnumH eV (fun v => ⟨(hspec.1 v).1, (hspec.1 v).2.2⟩)
    load B hB hload hmean_le θPerm (fun g k h1 h2 => (hMix g k h1 h2).1)
  have h2 := expected_markedBaseCount_le hϱμ hΔ hD hf1 hfϱ hnumH src dst isTeth shift hActDeg hFullDeg
    load B hB hload θPerm hMix
  have h2_inv := sum_inv_baseLen_le hΔ hD hfϱ src dst isTeth hActDeg hFullDeg load B σ hB hload hσ
  have h3 := expected_contactOverflow_le hϱμ hf1 hfϱ hK1_pos hnumH src dst isTeth shift eV
    (fun v => ⟨(hspec.1 v).1, (hspec.1 v).2.2⟩) load edgeW B hB hload hedge hedge_le θPerm
    (fun g k h1 h2 => (hMix g k h1 h2).1)
  have havg : (∑ idx : Fin numH, badLoad idx) / (numH : ℝ) ≤
      (3 / (F : ℝ)) * M +
      (2 * (F : ℝ) * B) * ((46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ((2 * σ + 4 * M) / ((F : ℝ) * B))) +
      (4 * (F : ℝ) * B) * ((3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * M) := by
    have hsum := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := Finset.univ) fun (idx : Fin numH) _ => hpt idx) (le_of_lt hnumR)
    simp only [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc] at hsum
    have h2_comb : (2 * (F : ℝ) * B) * ((∑ idx : Fin numH, ∑ v : Fin H,
        ((Finset.univ.filter fun p : Fin (2 ^ (μ - eV v)) =>
          baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p.1 = true).card : ℝ)) /
        (numH : ℝ)) ≤
        (2 * (F : ℝ) * B) * ((46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ((2 * σ + 4 * M) / ((F : ℝ) * B))) :=
      mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h2_inv (by positivity))) (by positivity)
    have h3_comb : (4 * (F : ℝ) * B) * ((∑ idx : Fin numH, ∑ e ∈ Finset.univ.filter (fun e => isTeth e = false),
        ((Finset.univ.filter fun c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e)))) =>
          contactOver idx e c.1).card : ℝ)) / (numH : ℝ)) ≤
        (4 * (F : ℝ) * B) * ((3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * M) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h2_simp : (2 * (F : ℝ) * B) * ((46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ((2 * σ + 4 * M) / ((F : ℝ) * B))) ≤
      368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * (M + σ) := by
    have hFB_ne : (F : ℝ) * B ≠ 0 := by positivity
    have heq : (2 * (F : ℝ) * B) * ((46 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) * ((2 * σ + 4 * M) / ((F : ℝ) * B))) =
        92 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) * (2 * σ + 4 * M) := by field_simp [hFB_ne]; ring
    rw [heq]
    have hFr : (0 : ℝ) ≤ (F : ℝ) ^ (-(7 : ℝ) / 8) := by positivity
    nlinarith
  have h3_simp : (4 * (F : ℝ) * B) * ((3 * ((K₁ : ℝ) ^ 2) / (2 * ((F : ℝ) ^ 2) * B)) * M) =
      (6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) * M := by field_simp [ne_of_gt hFpos, ne_of_gt hB]; ring
  have h1_le : (3 / (F : ℝ)) * M ≤ (3 / (F : ℝ)) * (M + σ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3_le : (6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) * M ≤ (6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) * (M + σ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end SimpleOmega94.HalvingColonies

open SimpleOmega94 SimpleOmega94.HalvingColonies in
theorem solution :
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    let colIntervalLoad (H μ_hi ϱ : ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
        load v g i
    let colMarkTable (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
      Nat.rec
        (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
        (fun rem prev r' v g p =>
          if r' ≤ rem then prev r' v g p
          else
            let j := ϱ - (rem + 1)
            decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
            prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let g' : Fin (2 ^ μ_hi) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
              else false)
    let colMark (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
      colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p
    let colDepth (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
          ((αPerm i).1 >>> (ϱ - j))).getD ϱ
    let baseExpInit (H μ ϱ fExp : ℕ) (B : ℝ)
        (load : Fin H → Fin (2 ^ μ) → ℝ) (v : Fin H) : ℕ :=
      let muV : ℝ := (∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)
      ((List.range (ϱ + 1)).reverse.find? fun e =>
        decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B)).getD fExp
    let baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    let baseExp (H E μ ϱ fExp : ℕ) (src dst : Fin E → Fin H)
        (stepOf : Fin E → ℕ) (B : ℝ) (load : Fin H → Fin (2 ^ μ) → ℝ) : Fin H → ℕ :=
      Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) (baseExpInit H μ ϱ fExp B load)
    let baseSubLoad (H μ ϱ : ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ)
        (v : Fin H) (j p : ℕ) : ℝ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
        load v x
    let baseMarkTable (H E μ ϱ : ℕ)
        (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ) : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (baseSubLoad H μ ϱ θPerm load v ϱ p > thresh))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (baseSubLoad H μ ϱ θPerm load v j p > thresh) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := (θPerm (shift e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    let baseMark (H E μ ϱ : ℕ)
        (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
        (v : Fin H) (j p : ℕ) : Bool :=
      baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh ϱ (ϱ - j) v p
    (∀ a : ℝ, 0 ≤ a → ∀ N : ℕ,
      ∑ k ∈ Finset.range N, min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤ 4 * Real.sqrt a) ∧
    (∀ {H E : ℕ} (src dst : Fin E → Fin H) (wt : Fin E → ℝ),
      (∀ e, 0 ≤ wt e) →
      (∀ v, (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e) ≤ 1 / 8) →
      ∀ (f base : Fin H → ℝ), (∀ v, 0 ≤ f v) →
      (∀ v, f v ≤ base v +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * f (dst e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * f (src e))) →
      ∑ v : Fin H, f v ≤ 2 * ∑ v : Fin H, base v) ∧
    (∀ {H E Δ D_full : ℕ}, 1 ≤ Δ → Δ ≤ D_full →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool),
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        ∀ v : Fin H,
          (∑ e ∈ Finset.univ.filter (fun e => src e = v),
            ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v),
            ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) ≤ 1 / 8) ∧
    (∀ (Y L : ℕ) (hY : 0 < Y) (M : Fin Y → Fin Y → ℕ),
      (∀ a : Fin Y, ∑ j : Fin Y, M a j ≤ L) →
      (∀ j : Fin Y, ∑ a : Fin Y, M a j ≤ L) →
      (∀ l : Fin L, Function.Bijective (bvnDecomp Y hY L M l)) ∧
      (∀ a j : Fin Y,
        M a j ≤ (Finset.univ.filter fun l : Fin L => bvnDecomp Y hY L M l a = j).card)) ∧
    (∀ {H E μ ϱ Δ D_full : ℕ},
      1 ≤ ϱ → ϱ ≤ μ → 1 ≤ Δ → Δ ≤ D_full →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool)
        (shiftHi : Fin E → Fin (2 ^ (μ - ϱ))) (shiftLo : Fin E → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℝ)
        (B A : ℝ),
        0 < B → 2 ≤ A →
        (∀ v g i, 0 ≤ load v g i ∧ load v g i ≤ B) →
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        ∀ (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ))),
          (∀ α (i₁ i₂ : Fin (2 ^ ϱ)),
            (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
              (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
          (∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
            ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
              (αPerm α i₁).1 >>> (ϱ - j) = (αPerm α i₂).1 >>> (ϱ - j)).card : ℝ) /
              ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹) →
          let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
          let totalMarked (α : Fin (2 ^ ϱ - 1)) : ℕ :=
            ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ j : Fin (ϱ + 1),
              ∑ p : Fin (2 ^ j.1),
                cond (colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf
                  (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0
          let colCount (α : Fin (2 ^ ϱ - 1)) : ℕ :=
            ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
              (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
                let j := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g i
                (j, (αPerm α i).1 >>> (ϱ - j))).card
          (∀ α v g i,
            let j := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g i
            j ≤ ϱ ∧
            colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j
              ((αPerm α i).1 >>> (ϱ - j)) = false ∧
            colIntervalLoad H (μ - ϱ) ϱ (fun i => αPerm α i) load v g j ((αPerm α i).1 >>> (ϱ - j)) ≤ A * B ∧
            ∀ j' < j, colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j'
              ((αPerm α i).1 >>> (ϱ - j')) = true) ∧
          (∀ α e g i,
            let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
            let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
            let j₁ := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) (src e) g i
            let j₂ := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) (dst e) g' i'
            j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e) ∧
          (∀ α, colCount α ≤ H * 2 ^ (μ - ϱ) + totalMarked α) ∧
          (∑ α : Fin (2 ^ ϱ - 1), (totalMarked α : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
            (12 / (A * B)) * ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), load v g i) ∧
    (∀ {H E μ ϱ Δ D_full fExp K₁ numH : ℕ},
      1 ≤ ϱ → ϱ ≤ μ → 1 ≤ Δ → Δ ≤ D_full →
      1 ≤ fExp → fExp ≤ ϱ →
      Δ * 2 ^ (edgeStep Δ D_full false / 2) ≤ K₁ → 1 ≤ K₁ → 1 ≤ numH →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (edgeW : Fin E → Fin (2 ^ μ) → ℝ)
        (B σ : ℝ),
        0 < B →
        (∀ v x, 0 ≤ load v x ∧ load v x ≤ B) →
        (∀ e x, 0 ≤ edgeW e x ∧ edgeW e x ≤ B) →
        (∀ v x,
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), edgeW e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
            edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩) ≤ load v x) →
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * B) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ))),
          (∀ idx (x y : Fin (2 ^ μ)),
            (θPerm idx ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 =
              (θPerm idx x).1 ^^^ (θPerm idx y).1) →
          (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
            let d : ℕ := μ - k
            let Vk (idx : Fin numH) : ℝ :=
              ∑ y : Fin (2 ^ k),
                ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> d = y.1), g x) -
                  ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2
            let Uk (idx : Fin numH) : ℝ :=
              ∑ y : Fin (2 ^ k),
                ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> d = y.1),
                  ∑ x' ∈ (Finset.univ.filter
                    (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> d = y.1)).erase x,
                    g x * g x'
            (∑ idx : Fin numH, Vk idx) / (numH : ℝ) ≤
              (1 + (2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
            (∑ idx : Fin numH, Uk idx) / (numH : ℝ) ≤
              ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
                ((2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) →
          let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
          let F : ℕ := 2 ^ fExp
          let M : ℝ := ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x
          let eV : Fin H → ℕ := baseExp H E μ ϱ fExp src dst stepOf B load
          let sV (v : Fin H) : ℕ := 2 ^ eV v
          let jV (v : Fin H) : ℕ := ϱ - eV v
          let capE (e : Fin E) : ℝ :=
            ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
              ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) +
              ((F : ℝ) * B) / (K₁ : ℝ)
          let contactOver (idx : Fin numH) (e : Fin E) (c : ℕ) : Prop :=
            let eMin := min (eV (src e)) (eV (dst e))
            (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMin = c),
              edgeW e x) > capE e
          let isBad (idx : Fin numH) (v : Fin H) (p : ℕ) : Prop :=
            baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p = true ∨
            ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e))))),
              isTeth e = false ∧ contactOver idx e c.1 ∧
              let eMin := min (eV (src e)) (eV (dst e))
              ((src e = v ∧ c.1 >>> (eV v - eMin) = p) ∨
               (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shift e)).1 >>> eMin)) >>> (eV v - eMin) = p))
          let badLoad (idx : Fin numH) : ℝ :=
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
              @ite ℝ (isBad idx v p.1) (Classical.propDecidable _)
                (baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1) 0
          (∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
          (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧ eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
          (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤ (2 * σ + 4 * M) / ((F : ℝ) * B) ∧
          (∀ v : Fin H,
            (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
              ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) +
            (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
              ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) ≤ 2 * (F : ℝ) * B) ∧
          (∀ idx v (p : Fin (2 ^ (μ - eV v))), ¬isBad idx v p.1 →
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 ≤ 2 * (F : ℝ) * B) ∧
          (∑ idx : Fin numH, badLoad idx) / (numH : ℝ) ≤
            (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) *
              (M + σ)) := by
  intro edgeStepL bvnPadL bvnDecodePermL bvnIsValidPermL bvnFirstCodeL bvnStepL bvnDecompL
    colIntervalLoadL colMarkTableL colMarkL colDepthL
    baseExpInitL baseExpStepL baseExpL baseSubLoadL baseMarkTableL baseMarkL
  have h1 : edgeStepL = HalvingColonies.edgeStep := by funext _ _ b; cases b <;> rfl
  have h2 : bvnDecompL = HalvingColonies.bvnDecomp := by funext _ _ _ _ _; rfl
  have h3 : colIntervalLoadL = HalvingColonies.colIntervalLoad := by funext _ _ _ _ _ _ _ _ _; rfl
  have h4 : colMarkL = HalvingColonies.colMark := by funext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  have h5 : colDepthL = HalvingColonies.colDepth := by funext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  have h6 : baseExpL = HalvingColonies.baseExp := by funext _ _ _ _ _ _ _ _ _ _; rfl
  have h7 : baseSubLoadL = HalvingColonies.baseSubLoad := by funext _ _ _ _ _ _ _ _; rfl
  have h8 : baseMarkL = HalvingColonies.baseMark := by funext _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨sum_min_dyadic_le_four_sqrt,
    fun src dst wt => sum_le_two_mul_base_of_contraction src dst wt,
    fun hΔ hD src dst isTeth => sum_incident_edge_weight_le hΔ hD src dst isTeth,
    fun Y L hY M => bvnDecomp_spec hY M, ?_, ?_⟩
  · intro H E μ ϱ Δ D_full hϱ hϱμ hΔ hD src dst isTeth shiftHi shiftLo load B A hB hA hload
      hActDeg hFullDeg αPerm hα_xor hcoll
    have hstep : ∀ e, 1 ≤ HalvingColonies.edgeStep Δ D_full (isTeth e) :=
      fun e => le_trans (by omega) (edgeStep_ge_64 hΔ hD (isTeth e))
    have hleaf : ∀ v g i, load v g i ≤ A * B := fun v g i => by nlinarith [(hload v g i).2]
    refine ⟨fun α => (colDepth_spec src dst shiftHi shiftLo _ hstep (αPerm α) (hα_xor α) load (A * B) hleaf).1,
      fun α => (colDepth_spec src dst shiftHi shiftLo _ hstep (αPerm α) (hα_xor α) load (A * B) hleaf).2,
      fun α => ?_,
      expected_colMark_count_le hϱ hΔ hD src dst isTeth shiftHi shiftLo hActDeg hFullDeg αPerm hcoll
        load (fun v g i => (hload v g i).1) B A hB hA (fun v g i => (hload v g i).2)⟩
    have hper : ∀ (v : Fin H) (g : Fin (2 ^ (μ - ϱ))),
        (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
          let j := HalvingColonies.colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo
            (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun i => αPerm α i) load (A * B) v g i
          (j, (αPerm α i).1 >>> (ϱ - j))).card ≤
        1 + ∑ j : Fin (ϱ + 1), ∑ p : Fin (2 ^ j.1),
          cond (HalvingColonies.colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo
            (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0 := by
      intro v g
      set mk : ℕ → ℕ → Bool := HalvingColonies.colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo
        (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun i => αPerm α i) load (A * B) v g
      have hmk_leaf : ∀ p < 2 ^ ϱ, mk ϱ p = false := fun p hp => by
        set i := (αPerm α).symm ⟨p, hp⟩
        by_contra hne
        have ht := Bool.eq_true_of_not_eq_false hne
        have hmk_iff := (colMark_iff src dst shiftHi shiftLo _ hstep (fun i => αPerm α i) load (A * B) v g le_rfl p).mp ht
        rcases hmk_iff with hinit | ⟨hlt, _⟩ | ⟨e, hjs, _⟩
        · have hload_eq : HalvingColonies.colIntervalLoad H (μ - ϱ) ϱ (fun i => αPerm α i) load v g ϱ p = load v g i := by
            unfold HalvingColonies.colIntervalLoad
            simp only [Nat.sub_self, Nat.shiftRight_zero]
            rw [Finset.sum_eq_single i]
            · intro x hx hxi
              exact absurd ((αPerm α).injective (Fin.ext (by simp [i, (Finset.mem_filter.mp hx).2]))) hxi
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [i]⟩) hm
          linarith [hleaf v g i]
        · omega
        · have := hstep e; omega
      have htree := dyadic_unmarked_le_one_add_marked ϱ mk hmk_leaf
      have himg_eq :
          (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
            let j := HalvingColonies.colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo
              (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun i => αPerm α i) load (A * B) v g i
            (j, (αPerm α i).1 >>> (ϱ - j))) =
          (Finset.univ.image fun x : Fin (2 ^ ϱ) =>
            let d := ((List.range (ϱ + 1)).find? fun j => !mk j (x.1 >>> (ϱ - j))).getD ϱ
            (d, x.1 >>> (ϱ - d))) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨αPerm α i, rfl⟩
        · rintro ⟨x, rfl⟩; refine ⟨(αPerm α).symm x, ?_⟩
          simp [HalvingColonies.colDepth, mk]
      rw [himg_eq]; exact htree
    calc _ ≤ ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
            (1 + ∑ j : Fin (ϱ + 1), ∑ p : Fin (2 ^ j.1),
              cond (HalvingColonies.colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo
                (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun g _ => hper v g
      _ = H * 2 ^ (μ - ϱ) + _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  · intro H E μ ϱ Δ D_full fExp K₁ numH hϱ hϱμ hΔ hD hf1 hfϱ hK1 hK1_pos hnumH
      src dst isTeth shift load edgeW B σ hB hload hedge hedge_le hActDeg hFullDeg hσ θPerm _hθ_xor hMix
    have hstep64 : ∀ e, 64 ≤ HalvingColonies.edgeStep Δ D_full (isTeth e) :=
      fun e => edgeStep_ge_64 hΔ hD (isTeth e)
    have hstep1 : ∀ e, 1 ≤ HalvingColonies.edgeStep Δ D_full (isTeth e) :=
      fun e => le_trans (by omega) (hstep64 e)
    have hspec := baseExp_spec hfϱ src dst (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e))
      hstep64 B hB load hload
    refine ⟨fun v => ⟨(hspec.1 v).1, (hspec.1 v).2.2⟩, hspec.2.2,
      sum_inv_baseLen_le hΔ hD hfϱ src dst isTeth hActDeg hFullDeg load B σ hB hload hσ,
      fun v => capE_sum_le hΔ hD hfϱ hK1 hK1_pos src dst isTeth shift load edgeW B hB hload hedge_le hActDeg v,
      fun idx v p hgood => ?_,
      expected_badBaseLoad_le hϱμ hΔ hD hf1 hfϱ hK1_pos hnumH src dst isTeth shift load edgeW B σ
        hB hload hedge hedge_le hActDeg hFullDeg hσ θPerm hMix⟩
    by_contra hgt; push Not at hgt
    have hmk : HalvingColonies.baseMark H E μ ϱ src dst shift
        (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) (fun x => θPerm idx x) load
        (2 * ((2 ^ fExp : ℕ) : ℝ) * B) v (ϱ - HalvingColonies.baseExp H E μ ϱ fExp src dst
          (fun e => HalvingColonies.edgeStep Δ D_full (isTeth e)) B load v) p.1 = true :=
      (baseMark_iff src dst shift _ hstep1 (fun x => θPerm idx x) load _ v (Nat.sub_le _ _) p.1).mpr (Or.inl hgt)
    exact hgood (Or.inl hmk)
