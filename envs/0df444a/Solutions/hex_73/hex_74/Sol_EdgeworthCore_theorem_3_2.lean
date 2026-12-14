-- Prove2me | solution 1 for EdgeworthCore.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T23:49:20.815866+00:00
-- url     : https://prove2.me/submissions/4054ccb8-a628-4043-becb-fa5b8758a186

import Mathlib
import Definitions.hex_c2.hex_cb.Def_EdgeworthCore_Model

open EdgeworthCore
open scoped BigOperators

private lemma bundle_sum_apply_3_2 {ι : Type*} {ℓ : ℕ} (s : Finset ι) (f : ι → Bundle ℓ) (a : Fin ℓ) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma orthant_convex_3_2 (ℓ : ℕ) : Convex ℝ (orthant ℓ) := by
  intro x hx y hy a b ha hb _ k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

private lemma tradeSet_convex_3_2 {h ℓ : ℕ} (E : Economy (Fin h) ℓ)
    (hconc : ∀ i, ConcaveOn ℝ (orthant ℓ) (E.u i))
    (x : Fin h → Bundle ℓ) (η : ℝ) (i : Fin h) :
    Convex ℝ (tradeSet E x η i) := by
  intro z1 hz1 z2 hz2 a b ha hb hab
  have hsum : a • z1 + b • z2 + E.ω i = a • (z1 + E.ω i) + b • (z2 + E.ω i) := by
    have hω : E.ω i = a • E.ω i + b • E.ω i := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hω]
    simp only [smul_add]
    abel
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact orthant_convex_3_2 ℓ hz1.1 hz2.1 ha hb hab
  · rw [hsum]
    have h1 := (hconc i).2 hz1.1 hz2.1 ha hb hab
    have h2 : E.u i (x i) + η = a * (E.u i (x i) + η) + b * (E.u i (x i) + η) := by
      have : (a + b) * (E.u i (x i) + η) = E.u i (x i) + η := by rw [hab, one_mul]
      linarith
    have h3 : a * (E.u i (x i) + η) + b * (E.u i (x i) + η) ≤
        a * E.u i (z1 + E.ω i) + b * E.u i (z2 + E.ω i) :=
      add_le_add (mul_le_mul_of_nonneg_left hz1.2 ha) (mul_le_mul_of_nonneg_left hz2.2 hb)
    simpa [smul_eq_mul] using h2.le.trans (h3.trans h1)

private lemma fderivWithin_nonneg_of_strictMono_3_2 {ℓ : ℕ} {u : Bundle ℓ → ℝ}
    (hdiff : ContDiffOn ℝ 1 u (orthant ℓ))
    (hmono : StrictlyMonotone u)
    {x v : Bundle ℓ} (hx : x ∈ orthant ℓ) (hv : v ∈ orthant ℓ) :
    0 ≤ fderivWithin ℝ u (orthant ℓ) x v := by
  let γ : ℝ → Bundle ℓ := fun t => x + t • v
  have hγ_maps : Set.MapsTo γ (Set.Ici (0 : ℝ)) (orthant ℓ) := by
    intro t ht a
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (hx a) (mul_nonneg ht (hv a))
  have hγ_deriv : HasDerivWithinAt γ v (Set.Ici (0 : ℝ)) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).smul_const v
    simpa [γ] using h1.const_add x
  have hu_diff : DifferentiableWithinAt ℝ u (orthant ℓ) x :=
    hdiff.differentiableOn (by norm_num) x hx
  have hu_fderiv : HasFDerivWithinAt u (fderivWithin ℝ u (orthant ℓ) x) (orthant ℓ) (γ 0) := by
    simpa [γ] using hu_diff.hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (u ∘ γ) (fderivWithin ℝ u (orthant ℓ) x v) (Set.Ici (0 : ℝ)) 0 :=
    hu_fderiv.comp_hasDerivWithinAt 0 hγ_deriv hγ_maps
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ * (u (γ t) - u (γ 0)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderivWithin ℝ u (orthant ℓ) x v)) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ⟨le_of_lt ht, ne_of_gt ht⟩))
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, div_eq_inv_mul]
  have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ t⁻¹ * (u (γ t) - u (γ 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0]
    refine mul_nonneg (inv_nonneg.mpr ht_pos.le) ?_
    have hle : u x ≤ u (γ t) := by
      by_cases heq : x = γ t
      · rw [heq]
      · exact (hmono x hx (γ t) (hγ_maps ht_pos.le) (fun a => by
          simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [mul_nonneg ht_pos.le (hv a)]) heq).le
    linarith
  exact ge_of_tendsto htend hnonneg

private lemma norm_total_endowment_lt_two_gamma_3_2 {h ℓ : ℕ} (hh2 : 2 ≤ h) (E : Economy (Fin h) ℓ)
    (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε) :
    ‖∑ i : Fin h, E.ω i‖ < 2 * Real.sqrt (2 * (lam * (ℓ : ℝ) * (ε / (h : ℝ)) + 1) / α) := by
  classical
  have hh : 0 < h := by omega
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  set δ : ℝ := ε / (h : ℝ) with hδ_def
  set γ : ℝ := Real.sqrt (2 * (lam * (ℓ : ℝ) * δ + 1) / α) with hγ_def
  have hδ_pos : 0 < δ := div_pos hε hh_pos_r
  have hlamℓδ_nonneg : 0 ≤ lam * (ℓ : ℝ) * δ :=
    mul_nonneg (mul_nonneg hE.lam_nonneg (Nat.cast_nonneg ℓ)) hδ_pos.le
  have hrad_pos : 0 < 2 * (lam * (ℓ : ℝ) * δ + 1) / α := div_pos (by linarith) hE.alpha_pos
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hγ_sq : γ ^ 2 = 2 * (lam * (ℓ : ℝ) * δ + 1) / α := Real.sq_sqrt hrad_pos.le
  have hγ_le_r : γ ≤ r := by
    have hr_sq : γ ^ 2 ≤ r ^ 2 := by
      rw [hγ_sq, div_le_iff₀ hE.alpha_pos]
      have hrad := hE.radius
      rw [Fintype.card_fin] at hrad
      have heq : 2 * (lam * (ℓ : ℝ) * δ + 1) = 2 * ε * lam * (ℓ : ℝ) / (h : ℝ) + 2 := by
        simp only [hδ_def]
        ring
      linarith
    nlinarith [hγ_pos, hE.r_nonneg]
  let i0 : Fin h := ⟨0, hh⟩
  let i1 : Fin h := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro heq
    have := congrArg Fin.val heq
    norm_num [i0, i1] at this
  let W : Bundle ℓ := ∑ i : Fin h, E.ω i
  have hfeas : ∀ b : Bundle ℓ, b ∈ orthant ℓ → (∀ a : Fin ℓ, b a ≤ W a) →
      0 ≤ E.u i0 b ∧ E.u i0 b < 1 := by
    intro b hb hle
    let alloc : Fin h → Bundle ℓ := fun i =>
      if i = i0 then b else if i = i1 then W - b else 0
    have halloc : IsAllocation E alloc := by
      refine ⟨?_, ?_⟩
      · intro i
        by_cases h0 : i = i0
        · simpa [alloc, h0] using hb
        · by_cases h1 : i = i1
          · subst h1
            simp only [alloc, hi01.symm, ↓reduceIte]
            intro a
            simp only [PiLp.sub_apply]
            linarith [hle a]
          · simp only [alloc, h0, h1, ↓reduceIte]
            intro a
            simp
      · have hsum : ∑ i : Fin h, alloc i = b + (W - b) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
            Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
          rw [← Finset.add_sum_erase _ _ hi1_mem]
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, alloc i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [alloc, hne0, hne1]
          simp [alloc, hi01.symm, hrest]
        rw [hsum]
        simp [W]
    have hnorm := hE.normalized alloc halloc i0
    simpa [alloc] using hnorm
  have hω_le_W : ∀ a : Fin ℓ, E.ω i0 a ≤ W a := by
    intro a
    change E.ω i0 a ≤ (∑ i : Fin h, E.ω i) a
    rw [bundle_sum_apply_3_2]
    exact Finset.single_le_sum (fun i _ => E.ω_mem i a) (Finset.mem_univ i0)
  have hW_sub_orth : W - E.ω i0 ∈ orthant ℓ := by
    intro a
    simp only [PiLp.sub_apply]
    linarith [hω_le_W a]
  have hω_lt : ‖E.ω i0‖ < γ := by
    by_contra hge
    push Not at hge
    have hnorm_pos : 0 < ‖E.ω i0‖ := lt_of_lt_of_le hγ_pos hge
    let t : ℝ := γ / ‖E.ω i0‖
    have ht_pos : 0 < t := div_pos hγ_pos hnorm_pos
    have ht_le1 : t ≤ 1 := (div_le_one hnorm_pos).mpr hge
    let b : Bundle ℓ := (1 - t) • E.ω i0
    have hb_orth : b ∈ orthant ℓ := by
      intro a
      simp only [b, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (E.ω_mem i0 a)
    have hb_le_W : ∀ a : Fin ℓ, b a ≤ W a := by
      intro a
      simp only [b, PiLp.smul_apply, smul_eq_mul]
      have h1 : (1 - t) * E.ω i0 a ≤ E.ω i0 a := by nlinarith [E.ω_mem i0 a]
      exact h1.trans (hω_le_W a)
    have hb_sub : b - E.ω i0 = (-t) • E.ω i0 := by
      simp only [b, sub_smul, one_smul]
      abel_nf
      simp [neg_smul]
    have hb_dist : ‖b - E.ω i0‖ = γ := by
      rw [hb_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp only [t]
      exact div_mul_cancel₀ γ hnorm_pos.ne'
    have hω_ball : E.ω i0 ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ :=
      ⟨Metric.mem_closedBall_self hE.r_nonneg, E.ω_mem i0⟩
    have hb_ball : b ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ := by
      refine ⟨?_, hb_orth⟩
      rw [Metric.mem_closedBall, dist_eq_norm, hb_dist]
      exact hγ_le_r
    have hsc := hE.strongConcave i0 (E.ω i0) hω_ball b hb_ball
    have hderiv_nonpos : fderivWithin ℝ (E.u i0) (orthant ℓ) (E.ω i0) (b - E.ω i0) ≤ 0 := by
      rw [hb_sub, map_smul, smul_eq_mul]
      have hnn := fderivWithin_nonneg_of_strictMono_3_2 (hE.contDiff i0) (hE.strictMono i0)
        (E.ω_mem i0) (E.ω_mem i0)
      nlinarith
    have hb_u := hfeas b hb_orth hb_le_W
    have hω_u := hfeas (E.ω i0) (E.ω_mem i0) hω_le_W
    have hquad : α / 2 * ‖b - E.ω i0‖ ^ 2 = lam * (ℓ : ℝ) * δ + 1 := by
      rw [hb_dist, hγ_sq]
      field_simp [hE.alpha_pos.ne']
    linarith
  have hWsub_lt : ‖W - E.ω i0‖ < γ := by
    by_contra hge
    push Not at hge
    have hnorm_pos : 0 < ‖W - E.ω i0‖ := lt_of_lt_of_le hγ_pos hge
    let t : ℝ := γ / ‖W - E.ω i0‖
    have ht_pos : 0 < t := div_pos hγ_pos hnorm_pos
    have ht_le1 : t ≤ 1 := (div_le_one hnorm_pos).mpr hge
    let b : Bundle ℓ := E.ω i0 + t • (W - E.ω i0)
    have hb_orth : b ∈ orthant ℓ := by
      intro a
      simp only [b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (E.ω_mem i0 a) (mul_nonneg ht_pos.le (hW_sub_orth a))
    have hb_le_W : ∀ a : Fin ℓ, b a ≤ W a := by
      intro a
      simp only [b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      nlinarith [hω_le_W a]
    have hb_sub : E.ω i0 - b = (-t) • (W - E.ω i0) := by
      simp only [b]
      rw [neg_smul]
      abel
    have hb_dist : ‖E.ω i0 - b‖ = γ := by
      rw [hb_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp only [t]
      exact div_mul_cancel₀ γ hnorm_pos.ne'
    have hω_ball : E.ω i0 ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ :=
      ⟨Metric.mem_closedBall_self hE.r_nonneg, E.ω_mem i0⟩
    have hb_ball : b ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ := by
      refine ⟨?_, hb_orth⟩
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hb_dist]
      exact hγ_le_r
    have hsc := hE.strongConcave i0 b hb_ball (E.ω i0) hω_ball
    have hderiv_nonpos : fderivWithin ℝ (E.u i0) (orthant ℓ) b (E.ω i0 - b) ≤ 0 := by
      rw [hb_sub, map_smul, smul_eq_mul]
      have hnn := fderivWithin_nonneg_of_strictMono_3_2 (hE.contDiff i0) (hE.strictMono i0)
        hb_orth hW_sub_orth
      nlinarith
    have hb_u := hfeas b hb_orth hb_le_W
    have hω_u := hfeas (E.ω i0) (E.ω_mem i0) hω_le_W
    have hquad : α / 2 * ‖E.ω i0 - b‖ ^ 2 = lam * (ℓ : ℝ) * δ + 1 := by
      rw [hb_dist, hγ_sq]
      field_simp [hE.alpha_pos.ne']
    linarith
  have hdecomp : W = E.ω i0 + (W - E.ω i0) := by abel
  calc ‖W‖ = ‖E.ω i0 + (W - E.ω i0)‖ := by conv_lhs => rw [hdecomp]
    _ ≤ ‖E.ω i0‖ + ‖W - E.ω i0‖ := norm_add_le _ _
    _ < γ + γ := add_lt_add hω_lt hWsub_lt
    _ = 2 * γ := by ring

private lemma kappa_delta_four_fifths_gt {κ_r δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hδ_lt : 4 / 5 * δ < 2 * γ) (hκ_8 : 8 * γ ^ 2 ≤ κ_r * δ ^ 2) :
    2 * γ < κ_r * (4 / 5 * δ) := by
  have h1 : 8 * γ ^ 2 / δ ≤ κ_r * δ := (div_le_iff₀ hδ).mpr (by nlinarith)
  have h2 : 2 * γ * δ < 32 / 5 * γ ^ 2 := by nlinarith
  have h3 : 2 * γ < 32 / 5 * γ ^ 2 / δ := (lt_div_iff₀ hδ).mpr h2
  have h4 : 4 / 5 * (8 * γ ^ 2 / δ) = 32 / 5 * γ ^ 2 / δ := by ring
  linarith

private lemma not_mem_tradeSet_hull_four_fifths {h ℓ : ℕ} (hh : 0 < h) (hℓ : 0 < ℓ)
    (E : Economy (Fin h) ℓ) (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε)
    (x : Fin h → Bundle ℓ) (hx : IsAllocation E x) (n κ : ℕ) (hnκ : κ ≤ n)
    (hκ : 16 / α * (lam * (ℓ : ℝ) * (h : ℝ) / ε + (h : ℝ) ^ 2 / ε ^ 2) ≤ (κ : ℝ))
    (hcore : InKappaCore (replica E n) κ (replicate n x))
    (η : ℝ) (hη_pos : 0 < η) :
    (-(4 / 5 * (ε / (h : ℝ)))) • ones ℓ ∉ convexHull ℝ (⋃ i, tradeSet E x η i) := by
  classical
  intro hmem
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  set δ : ℝ := ε / (h : ℝ) with hδ_def
  set δ' : ℝ := 4 / 5 * δ with hδ'_def
  set γ : ℝ := Real.sqrt (2 * (lam * (ℓ : ℝ) * δ + 1) / α) with hγ_def
  have hδ_pos : 0 < δ := div_pos hε hh_pos_r
  have hδ'_pos : 0 < δ' := by linarith
  have hlamℓδ_nonneg : 0 ≤ lam * (ℓ : ℝ) * δ :=
    mul_nonneg (mul_nonneg hE.lam_nonneg (Nat.cast_nonneg ℓ)) hδ_pos.le
  have hrad_pos : 0 < 2 * (lam * (ℓ : ℝ) * δ + 1) / α := div_pos (by linarith) hE.alpha_pos
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hγ_sq : γ ^ 2 = 2 * (lam * (ℓ : ℝ) * δ + 1) / α := Real.sq_sqrt hrad_pos.le
  have hones_apply : ∀ a : Fin ℓ, (ones ℓ) a = 1 := fun _ => rfl
  -- Edge case h = 1
  by_cases hh1 : h = 1
  · let i0 : Fin h := ⟨0, hh⟩
    have hunion : (⋃ i : Fin h, tradeSet E x η i) = tradeSet E x η i0 := by
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        have hEq : i = i0 := by ext; omega
        rwa [← hEq]
      · intro hz; exact ⟨i0, hz⟩
    rw [hunion, (tradeSet_convex_3_2 E hE.concave x η i0).convexHull_eq] at hmem
    have hx_eq_ω : x i0 = E.ω i0 := by
      have hsum := hx.2
      have h1 : ∀ f : Fin h → Bundle ℓ, ∑ i : Fin h, f i = f i0 := by
        intro f
        rw [Finset.sum_eq_single i0]
        · intro j _ hj; exfalso; apply hj; ext; omega
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h1 x, h1 E.ω] at hsum
      exact hsum
    have hlt_u : E.u i0 ((-δ') • ones ℓ + E.ω i0) < E.u i0 (E.ω i0) := by
      refine hE.strictMono i0 ((-δ') • ones ℓ + E.ω i0) hmem.1 (E.ω i0) (E.ω_mem i0) ?_ ?_
      · intro a
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply]
        linarith
      · intro heq
        have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply] at hcoord
        linarith
    have h2 : E.u i0 (x i0) + η ≤ E.u i0 ((-δ') • ones ℓ + E.ω i0) := hmem.2
    rw [hx_eq_ω] at h2
    linarith
  -- Main case h ≥ 2
  have hh2 : 2 ≤ h := by omega
  have hW_lt : ‖∑ i : Fin h, E.ω i‖ < 2 * γ :=
    norm_total_endowment_lt_two_gamma_3_2 hh2 E α lam r ε hε hE
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w_pt, p_pt, hw0, hw1, hp_mem, hcomb⟩
  have hex_idx : ∀ k ∈ s, ∃ i : Fin h, p_pt k ∈ tradeSet E x η i := fun k hk =>
    Set.mem_iUnion.mp (hp_mem k hk)
  let i0 : Fin h := ⟨0, hh⟩
  let idx : ι → Fin h := fun k => if hk : k ∈ s then Classical.choose (hex_idx k hk) else i0
  have hidx_mem : ∀ k ∈ s, p_pt k ∈ tradeSet E x η (idx k) := by
    intro k hk
    simp only [idx, hk, ↓reduceDIte]
    exact Classical.choose_spec (hex_idx k hk)
  let s_of : Fin h → Finset ι := fun i => s.filter (fun k => idx k = i)
  let w : Fin h → ℝ := fun i => ∑ k ∈ s_of i, w_pt k
  let H₀ : Finset (Fin h) := Finset.univ.filter (fun i => 0 < w i)
  have hw_nonneg : ∀ i : Fin h, 0 ≤ w i := fun i =>
    Finset.sum_nonneg fun k hk => hw0 k (Finset.mem_filter.mp hk).1
  have hw_sum_H₀ : ∑ i ∈ H₀, w i = 1 := by
    have h1 : ∑ i ∈ H₀, w i = ∑ i : Fin h, w i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hw_nonneg i)
    rw [h1]
    have h2 : ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k = ∑ k ∈ s, w_pt k :=
      Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) w_pt
    rw [h2, hw1]
  let z : Fin h → Bundle ℓ := fun i => (w i)⁻¹ • ∑ k ∈ s_of i, w_pt k • p_pt k
  have hz_mem : ∀ i ∈ H₀, z i ∈ tradeSet E x η i := by
    intro i hi
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hconv := tradeSet_convex_3_2 E hE.concave x η i
    have hsum_w' : ∑ k ∈ s_of i, (w i)⁻¹ * w_pt k = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hwi_pos.ne'
    have hcm := hconv.sum_mem (t := s_of i) (w := fun k => (w i)⁻¹ * w_pt k) (z := p_pt)
      (fun k hk => mul_nonneg (inv_nonneg.mpr hwi_pos.le) (hw0 k (Finset.mem_filter.mp hk).1))
      hsum_w'
      (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        rw [← hk'.2]
        exact hidx_mem k hk'.1)
    have hzeq : ∑ k ∈ s_of i, ((w i)⁻¹ * w_pt k) • p_pt k = z i := by
      simp only [z, Finset.smul_sum, mul_smul]
    rwa [hzeq] at hcm
  have hz_comb : ∑ i ∈ H₀, w i • z i = (-δ') • ones ℓ := by
    have h1 : ∀ i ∈ H₀, w i • z i = ∑ k ∈ s_of i, w_pt k • p_pt k := by
      intro i hi
      have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
      simp only [z, smul_inv_smul₀ hwi_pos.ne']
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ i ∈ H₀, ∑ k ∈ s_of i, w_pt k • p_pt k =
        ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k • p_pt k := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hwi0 : w i = 0 := le_antisymm hi (hw_nonneg i)
      refine Finset.sum_eq_zero fun k hk => ?_
      have hwk0 : w_pt k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hw0 j (Finset.mem_filter.mp hj).1)).mp
          hwi0 k hk
      simp [hwk0]
    rw [h2]
    have h3 : ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k • p_pt k = ∑ k ∈ s, w_pt k • p_pt k :=
      Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k))
        (fun k => w_pt k • p_pt k)
    rw [h3]
    simpa [Finset.centerMass, hw1] using hcomb
  -- Bound δ' < 2 * γ, hence δ < (5 / 2) * γ
  have hδ'_lt_2γ : δ' < 2 * γ := by
    let a0 : Fin ℓ := ⟨0, hℓ⟩
    have hcoord := congrArg (fun v : Bundle ℓ => v a0) hz_comb
    rw [bundle_sum_apply_3_2] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul, hones_apply, mul_one] at hcoord
    have hge : -(∑ j : Fin h, E.ω j) a0 ≤ ∑ i ∈ H₀, w i * z i a0 := by
      calc -(∑ j : Fin h, E.ω j) a0
          = ∑ i ∈ H₀, w i * (-(∑ j : Fin h, E.ω j) a0) := by
            rw [← Finset.sum_mul, hw_sum_H₀, one_mul]
        _ ≤ ∑ i ∈ H₀, w i * z i a0 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
            refine mul_le_mul_of_nonneg_left ?_ hwi_pos.le
            have hzi_ge : -E.ω i a0 ≤ z i a0 := by
              have h0 := (hz_mem i hi).1 a0
              simp only [PiLp.add_apply] at h0
              linarith
            have hω_le : E.ω i a0 ≤ (∑ j : Fin h, E.ω j) a0 := by
              rw [bundle_sum_apply_3_2]
              exact Finset.single_le_sum (fun j _ => E.ω_mem j a0) (Finset.mem_univ i)
            linarith
    have hW_a0_le : (∑ j : Fin h, E.ω j) a0 ≤ ‖∑ j : Fin h, E.ω j‖ := by
      have h1 := PiLp.norm_apply_le (∑ j : Fin h, E.ω j) a0
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    linarith
  have hκ_8 : 8 * γ ^ 2 ≤ (κ : ℝ) * δ ^ 2 := by
    have hκ_alg : 16 / α * (lam * (ℓ : ℝ) * (h : ℝ) / ε + (h : ℝ) ^ 2 / ε ^ 2) =
        8 * γ ^ 2 / δ ^ 2 := by
      rw [hγ_sq, hδ_def]
      field_simp [hE.alpha_pos.ne', hε.ne', hh_pos_r.ne']
      ring
    rw [hκ_alg] at hκ
    exact (div_le_iff₀ (pow_pos hδ_pos 2)).mp hκ
  -- Floor-round weights
  let k_nat : Fin h → ℕ := fun i => if i ∈ H₀ then Nat.floor ((κ : ℝ) * w i) else 0
  let K : ℕ := ∑ i ∈ H₀, k_nat i
  have hk_le : ∀ i ∈ H₀, (k_nat i : ℝ) ≤ (κ : ℝ) * w i := by
    intro i hi
    simp only [k_nat, hi, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg κ) (hw_nonneg i))
  have hk_lt : ∀ i ∈ H₀, (κ : ℝ) * w i - (k_nat i : ℝ) < 1 := by
    intro i hi
    simp only [k_nat, hi, ↓reduceIte]
    linarith [Nat.lt_floor_add_one ((κ : ℝ) * w i)]
  have hK_le_κ : K ≤ κ := by
    have hreal : (K : ℝ) ≤ (κ : ℝ) := by
      calc (K : ℝ) = ∑ i ∈ H₀, (k_nat i : ℝ) := by simp [K]
        _ ≤ ∑ i ∈ H₀, (κ : ℝ) * w i := Finset.sum_le_sum hk_le
        _ = (κ : ℝ) * ∑ i ∈ H₀, w i := by rw [← Finset.mul_sum]
        _ = (κ : ℝ) := by rw [hw_sum_H₀, mul_one]
    exact_mod_cast hreal
  let Zsum : Bundle ℓ := ∑ i ∈ H₀, (k_nat i : ℝ) • z i
  have hZsum_neg : ∀ a : Fin ℓ, Zsum a < 0 := by
    intro a
    have hcoord_comb := congrArg (fun v : Bundle ℓ => v a) hz_comb
    rw [bundle_sum_apply_3_2] at hcoord_comb
    simp only [PiLp.smul_apply, smul_eq_mul, hones_apply, mul_one] at hcoord_comb
    have hZsum_a : Zsum a = -(κ : ℝ) * δ' + ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a) := by
      simp only [Zsum]
      rw [bundle_sum_apply_3_2]
      have h1 : ∑ i ∈ H₀, ((k_nat i : ℝ) • z i) a =
          ∑ i ∈ H₀, ((κ : ℝ) * (w i * z i a) + ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcoord_comb]
      ring
    have hrem_le : ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a) ≤
        (∑ j : Fin h, E.ω j) a := by
      calc ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a)
          ≤ ∑ i ∈ H₀, E.ω i a := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hr0 : 0 ≤ (κ : ℝ) * w i - (k_nat i : ℝ) := by linarith [hk_le i hi]
            have hr1 : (κ : ℝ) * w i - (k_nat i : ℝ) ≤ 1 := (hk_lt i hi).le
            have hneg_le : -z i a ≤ E.ω i a := by
              have h0 := (hz_mem i hi).1 a
              simp only [PiLp.add_apply] at h0
              linarith
            by_cases hsign : 0 ≤ -z i a
            · exact (mul_le_mul_of_nonneg_right hr1 hsign).trans (by rw [one_mul]; exact hneg_le)
            · exact (mul_nonpos_of_nonneg_of_nonpos hr0 (le_of_not_ge hsign)).trans (E.ω_mem i a)
        _ ≤ ∑ j : Fin h, E.ω j a :=
            Finset.sum_le_univ_sum_of_nonneg (fun j => E.ω_mem j a)
        _ = (∑ j : Fin h, E.ω j) a := by rw [bundle_sum_apply_3_2]
    have hWa_lt : (∑ j : Fin h, E.ω j) a < 2 * γ := by
      have h1 := PiLp.norm_apply_le (∑ j : Fin h, E.ω j) a
      rw [Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt ((le_abs_self _).trans h1) hW_lt
    have hκδ'_gt : 2 * γ < (κ : ℝ) * δ' :=
      kappa_delta_four_fifths_gt hδ_pos hγ_pos hδ'_lt_2γ hκ_8
    linarith
  have hK_pos : 0 < K := by
    by_contra hK0
    push Not at hK0
    have hKeq0 : K = 0 := Nat.eq_zero_of_le_zero hK0
    have hall0 : ∀ i ∈ H₀, k_nat i = 0 := (Finset.sum_eq_zero_iff).mp hKeq0
    have hZ0 : Zsum = 0 := Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
    have hneg := hZsum_neg ⟨0, hℓ⟩
    rw [hZ0] at hneg
    simp at hneg
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let S : Finset (Fin n × Fin h) := Finset.univ.filter (fun c : Fin n × Fin h => c.1.1 < k_nat c.2)
  have hk_le_n : ∀ i : Fin h, k_nat i ≤ n := by
    intro i
    by_cases hi : i ∈ H₀
    · calc k_nat i ≤ ∑ j ∈ H₀, k_nat j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        _ = K := rfl
        _ ≤ κ := hK_le_κ
        _ ≤ n := hnκ
    · simp [k_nat, hi]
  have hfiber_card : ∀ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
      k_nat i := by
    intro i
    have hbij : (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
        (Finset.range (k_nat i)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm
        have hlt : m < k_nat i := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hlt (hk_le_n i)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hS_sum_type : ∀ f : Fin h → Bundle ℓ,
      ∑ c ∈ S, f c.2 = ∑ i ∈ H₀, (k_nat i : ℝ) • f i := by
    intro f
    have h1 : ∑ c ∈ S, f c.2 =
        ∑ i : Fin h, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_nat i), f i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [h1]
    have h2 : ∑ i : Fin h, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_nat i), f i =
        ∑ i : Fin h, (k_nat i : ℝ) • f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, hfiber_card i, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp [k_nat, hi]
  have hS_card : S.card = K := by
    have h1 : S.card = ∑ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card := by
      simp only [S, Finset.card_filter]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
        ∑ i : Fin h, k_nat i := Finset.sum_congr rfl fun i _ => hfiber_card i
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp [k_nat, hi]
  have hS_le_κ : S.card ≤ κ := by rw [hS_card]; exact hK_le_κ
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact hK_pos)
  let s_vec : Bundle ℓ := -(((K : ℝ)⁻¹) • Zsum)
  have hs_pos : ∀ a : Fin ℓ, 0 < s_vec a := by
    intro a
    simp only [s_vec, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hK_pos_r) (hZsum_neg a))
  let y_alloc : Fin n × Fin h → Bundle ℓ := fun c => z c.2 + E.ω c.2 + s_vec
  have hS_alloc : IsSAllocation (replica E n) S y_alloc := by
    refine ⟨?_, ?_⟩
    · intro c hc
      have hlt : c.1.1 < k_nat c.2 := (Finset.mem_filter.mp hc).2
      have hc_H₀ : c.2 ∈ H₀ := by
        by_contra hnot
        simp [k_nat, hnot] at hlt
      intro a
      simp only [y_alloc, PiLp.add_apply]
      have h0 := (hz_mem c.2 hc_H₀).1 a
      simp only [PiLp.add_apply] at h0
      linarith [hs_pos a]
    · have hsum_y : ∑ c ∈ S, y_alloc c = ∑ i ∈ H₀, (k_nat i : ℝ) • (z i + E.ω i + s_vec) :=
        hS_sum_type (fun i => z i + E.ω i + s_vec)
      have hsum_ω : ∑ c ∈ S, (replica E n).ω c = ∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i :=
        hS_sum_type (fun i => E.ω i)
      rw [hsum_y, hsum_ω]
      simp only [smul_add, Finset.sum_add_distrib]
      have hKs : ∑ i ∈ H₀, (k_nat i : ℝ) • s_vec = -Zsum := by
        rw [← Finset.sum_smul]
        have hKcast : ∑ i ∈ H₀, (k_nat i : ℝ) = (K : ℝ) := by simp [K]
        rw [hKcast]
        simp only [s_vec, smul_neg, smul_inv_smul₀ hK_pos_r.ne']
      rw [hKs]
      change Zsum + (∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i) + -Zsum = ∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i
      abel
  have hS_imp : ∀ c ∈ S, (replica E n).u c (replicate n x c) < (replica E n).u c (y_alloc c) := by
    intro c hc
    have hlt : c.1.1 < k_nat c.2 := (Finset.mem_filter.mp hc).2
    have hc_H₀ : c.2 ∈ H₀ := by
      by_contra hnot
      simp [k_nat, hnot] at hlt
    change E.u c.2 (x c.2) < E.u c.2 (z c.2 + E.ω c.2 + s_vec)
    have hmem_z : z c.2 + E.ω c.2 ∈ orthant ℓ := (hz_mem c.2 hc_H₀).1
    have hmem_y : z c.2 + E.ω c.2 + s_vec ∈ orthant ℓ := by
      intro a
      have hz0 := hmem_z a
      simp only [PiLp.add_apply] at hz0 ⊢
      linarith [hs_pos a]
    have hle : ∀ a : Fin ℓ, (z c.2 + E.ω c.2) a ≤ (z c.2 + E.ω c.2 + s_vec) a := by
      intro a
      simp only [PiLp.add_apply]
      linarith [hs_pos a]
    have hne : z c.2 + E.ω c.2 ≠ z c.2 + E.ω c.2 + s_vec := by
      intro heq
      have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
      simp only [PiLp.add_apply] at hcoord
      linarith [hs_pos ⟨0, hℓ⟩]
    have hmono_lt := hE.strictMono c.2 (z c.2 + E.ω c.2) hmem_z
      (z c.2 + E.ω c.2 + s_vec) hmem_y hle hne
    linarith [(hz_mem c.2 hc_H₀).2]
  exact hcore.2 S hS_le_κ ⟨hS_ne, y_alloc, hS_alloc, hS_imp⟩

private lemma value_add {ℓ : ℕ} (p x y : Bundle ℓ) :
    value p (x + y) = value p x + value p y := by
  simp only [value, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma value_sub {ℓ : ℕ} (p x y : Bundle ℓ) :
    value p (x - y) = value p x - value p y := by
  simp only [value, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma value_smul {ℓ : ℕ} (p : Bundle ℓ) (c : ℝ) (x : Bundle ℓ) :
    value p (c • x) = c * value p x := by
  simp only [value, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma value_sum {ι : Type*} {ℓ : ℕ} (s : Finset ι) (p : Bundle ℓ) (f : ι → Bundle ℓ) :
    value p (∑ i ∈ s, f i) = ∑ i ∈ s, value p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [value]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, value_add, ih, Finset.sum_insert hi]

theorem solution {h ℓ : ℕ} (hh : 0 < h) (hℓ : 0 < ℓ) (E : Economy (Fin h) ℓ)
    (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε)
    (x : Fin h → Bundle ℓ) (hx : IsAllocation E x) (n κ : ℕ) (hnκ : κ ≤ n)
    (hκ : 16 / α * (lam * ℓ * h / ε + (h : ℝ) ^ 2 / ε ^ 2) ≤ (κ : ℝ))
    (hcore : InKappaCore (replica E n) κ (replicate n x)) :
    ∃ p : Bundle ℓ, IsEpsWalrasianEq E ε p x := by
  classical
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  set δ : ℝ := ε / (h : ℝ) with hδ_def
  have hδ_pos : 0 < δ := div_pos hε hh_pos_r
  set δ' : ℝ := 4 / 5 * δ with hδ'_def
  let i0 : Fin h := ⟨0, hh⟩
  -- Strict improvement trade sets
  let Pstrict : Fin h → Set (Bundle ℓ) := fun i =>
    {z | z + E.ω i ∈ orthant ℓ ∧ E.u i (x i) < E.u i (z + E.ω i)}
  let C : Set (Bundle ℓ) := convexHull ℝ (⋃ i : Fin h, Pstrict i)
  -- Step 1: Show (-δ') • ones ℓ ∉ C via not_mem_tradeSet_hull_four_fifths
  have hnot_mem_C : (-δ') • ones ℓ ∉ C := by
    intro hmem
    dsimp only [C] at hmem
    rw [convexHull_eq] at hmem
    rcases hmem with ⟨ι, s, w, z_pt, hw0, hw1, hz_mem, hcomb⟩
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hw1
      norm_num at hw1
    have hex_idx : ∀ k ∈ s, ∃ i : Fin h, z_pt k ∈ Pstrict i := fun k hk =>
      Set.mem_iUnion.mp (hz_mem k hk)
    let idx : ι → Fin h := fun k =>
      if hk : k ∈ s then Classical.choose (hex_idx k hk) else i0
    have hidx_mem : ∀ k ∈ s, z_pt k ∈ Pstrict (idx k) := by
      intro k hk
      simp only [idx, hk, ↓reduceDIte]
      exact Classical.choose_spec (hex_idx k hk)
    obtain ⟨kmin, hkmin_mem, hkmin⟩ := Finset.exists_min_image s
      (fun k => E.u (idx k) (z_pt k + E.ω (idx k)) - E.u (idx k) (x (idx k))) hs_ne
    let η : ℝ := E.u (idx kmin) (z_pt kmin + E.ω (idx kmin)) - E.u (idx kmin) (x (idx kmin))
    have hη_pos : 0 < η := by linarith [(hidx_mem kmin hkmin_mem).2]
    have hmem_trade : (-δ') • ones ℓ ∈ convexHull ℝ (⋃ i, tradeSet E x η i) := by
      rw [convexHull_eq]
      refine ⟨ι, s, w, z_pt, hw0, hw1, ?_, hcomb⟩
      intro k hk
      refine Set.mem_iUnion.mpr ⟨idx k, (hidx_mem k hk).1, ?_⟩
      linarith [hkmin k hk]
    exact not_mem_tradeSet_hull_four_fifths hh hℓ E α lam r ε hε hE x hx n κ hnκ hκ hcore
      η hη_pos hmem_trade
  -- Step 2: Upward closure of C implies (-δ) • ones ℓ ∉ closure C
  have hPstrict_up : ∀ i : Fin h, ∀ z ∈ Pstrict i, ∀ d ∈ orthant ℓ, z + d ∈ Pstrict i := by
    intro i z hz d hd
    have hmem_add : z + d + E.ω i ∈ orthant ℓ := by
      intro a
      have : (z + d + E.ω i) a = (z + E.ω i) a + d a := by simp; ring
      rw [this]
      exact add_nonneg (hz.1 a) (hd a)
    refine ⟨hmem_add, ?_⟩
    by_cases hd0 : d = 0
    · simpa [hd0] using hz.2
    · have hle : ∀ a : Fin ℓ, (z + E.ω i) a ≤ (z + d + E.ω i) a := by
        intro a
        have : (z + d + E.ω i) a = (z + E.ω i) a + d a := by simp; ring
        rw [this]
        linarith [hd a]
      have hne : z + E.ω i ≠ z + d + E.ω i := by
        intro heq
        apply hd0
        ext a
        have hcoord := congrArg (fun v : Bundle ℓ => v a) heq
        simp only [PiLp.add_apply] at hcoord
        simpa using (by linarith : d a = 0)
      exact lt_trans hz.2 (hE.strictMono i (z + E.ω i) hz.1 (z + d + E.ω i) hmem_add hle hne)
  have hC_up : ∀ v ∈ C, ∀ d ∈ orthant ℓ, v + d ∈ C := by
    intro v hv d hd
    dsimp only [C] at hv ⊢
    rw [convexHull_eq] at hv ⊢
    rcases hv with ⟨ι, s, w, z_pt, hw0, hw1, hz_mem, hcomb⟩
    refine ⟨ι, s, w, fun k => z_pt k + d, hw0, hw1, ?_, ?_⟩
    · intro k hk
      rcases Set.mem_iUnion.mp (hz_mem k hk) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hPstrict_up i (z_pt k) hi d hd⟩
    · simp only [Finset.centerMass, hw1, inv_one, one_smul, smul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_smul, hw1, one_smul]
      simpa [Finset.centerMass, hw1] using congrArg (· + d) hcomb
  have hnot_mem_closure : (-δ) • ones ℓ ∉ closure C := by
    intro hcl
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨v, hv_mem, hv_dist⟩ := hcl (1 / 5 * δ) (by linarith)
    let d : Bundle ℓ := (-δ') • ones ℓ - v
    have hd_mem : d ∈ orthant ℓ := by
      intro a
      have hcoord : |((-δ) • ones ℓ - v) a| ≤ ‖(-δ) • ones ℓ - v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((-δ) • ones ℓ - v) a
      have hlt : |((-δ) • ones ℓ - v) a| < 1 / 5 * δ := by
        rw [dist_eq_norm] at hv_dist
        exact lt_of_le_of_lt hcoord hv_dist
      have hval : ((-δ) • ones ℓ - v) a = -δ - v a := by simp [ones]
      rw [hval, abs_lt] at hlt
      have hd_val : d a = -δ' - v a := by simp [d, ones]
      rw [hd_val, hδ'_def]
      linarith [hlt.1]
    have hmem' : (-δ') • ones ℓ ∈ C := by
      have heq : v + d = (-δ') • ones ℓ := by simp [d]
      rw [← heq]
      exact hC_up v hv_mem d hd_mem
    exact hnot_mem_C hmem'
  -- Step 3: Strict Hahn-Banach separation gives p ∈ simplex ℓ
  obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure
      hnot_mem_closure
  let p₀ : Bundle ℓ := (EuclideanSpace.equiv (Fin ℓ) ℝ).symm (fun a => f (EuclideanSpace.single a 1))
  have hp₀_apply : ∀ a : Fin ℓ, p₀ a = f (EuclideanSpace.single a 1) := fun _ => rfl
  have hones_apply : ∀ a : Fin ℓ, (ones ℓ) a = 1 := fun _ => rfl
  have hf_eq_val : ∀ z : Bundle ℓ, f z = value p₀ z := by
    intro z
    have hdecomp : z = ∑ a : Fin ℓ, (z a) • EuclideanSpace.single a (1 : ℝ) := by
      ext b
      simp [Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, value, hp₀_apply]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hC_ne : ∃ z₀ : Bundle ℓ, z₀ ∈ C := by
    let z₀ : Bundle ℓ := x i0 - E.ω i0 + ones ℓ
    refine ⟨z₀, subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i0, ?_⟩)⟩
    have hsum : z₀ + E.ω i0 = x i0 + ones ℓ := by
      simp only [z₀]
      abel
    change z₀ + E.ω i0 ∈ orthant ℓ ∧ E.u i0 (x i0) < E.u i0 (z₀ + E.ω i0)
    rw [hsum]
    have hmem_add : x i0 + ones ℓ ∈ orthant ℓ := by
      intro a
      simp only [PiLp.add_apply, hones_apply]
      linarith [hx.1 i0 a]
    refine ⟨hmem_add, hE.strictMono i0 (x i0) (hx.1 i0) (x i0 + ones ℓ) hmem_add ?_ ?_⟩
    · intro a
      simp only [PiLp.add_apply, hones_apply]
      linarith
    · intro heq
      have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
      simp only [PiLp.add_apply, hones_apply] at hcoord
      linarith
  rcases hC_ne with ⟨z₀, hz₀_C⟩
  have hp₀_nonneg : ∀ a : Fin ℓ, 0 ≤ p₀ a := by
    intro a
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 1 ((f z₀ - u + 1) / (-p₀ a))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd_mem : t • EuclideanSpace.single a (1 : ℝ) ∈ orthant ℓ := by
      intro b
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs
      · linarith
      · simp
    have hmem_cl : z₀ + t • EuclideanSpace.single a (1 : ℝ) ∈ closure C :=
      subset_closure (hC_up z₀ hz₀_C _ hd_mem)
    have hgt : u < f (z₀ + t • EuclideanSpace.single a (1 : ℝ)) := hfu_gt _ hmem_cl
    have hval : f (z₀ + t • EuclideanSpace.single a (1 : ℝ)) = f z₀ + t * p₀ a := by
      rw [map_add, map_smul, smul_eq_mul]
      simp [p₀]
    rw [hval] at hgt
    have ht_ge : (f z₀ - u + 1) / (-p₀ a) ≤ t := le_max_right _ _
    have hmul : f z₀ - u + 1 ≤ t * (-p₀ a) := (div_le_iff₀ (by linarith)).mp ht_ge
    linarith
  have hSp_pos : 0 < ∑ a : Fin ℓ, p₀ a := by
    have hne0 : ∃ a : Fin ℓ, p₀ a ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hf0 : ∀ z, f z = 0 := by
        intro z
        rw [hf_eq_val z]
        simp [value, hall0]
      have h1 : f ((-δ) • ones ℓ) < f z₀ := lt_trans hfu_lt (hfu_gt z₀ (subset_closure hz₀_C))
      rw [hf0, hf0] at h1
      exact lt_irrefl 0 h1
    rcases hne0 with ⟨a₀, ha₀⟩
    have ha₀_pos : 0 < p₀ a₀ := lt_of_le_of_ne (hp₀_nonneg a₀) (Ne.symm ha₀)
    exact lt_of_lt_of_le ha₀_pos
      (Finset.single_le_sum (fun a _ => hp₀_nonneg a) (Finset.mem_univ a₀))
  let S_p : ℝ := ∑ a : Fin ℓ, p₀ a
  let p : Bundle ℓ := S_p⁻¹ • p₀
  have hp_simplex : p ∈ simplex ℓ := by
    refine ⟨fun a => ?_, ?_⟩
    · simp only [p, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hSp_pos.le) (hp₀_nonneg a)
    · simp only [p, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hSp_pos.ne'
  have hval_p_eq : ∀ z : Bundle ℓ, value p z = S_p⁻¹ * f z := by
    intro z
    rw [hf_eq_val z]
    simp only [value, p, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hval_ones : value p (ones ℓ) = 1 := by
    simpa [value, ones] using hp_simplex.2
  have hstrict_sep : ∀ z ∈ closure C, -δ < value p z := by
    intro z hz
    have h1 : f ((-δ) • ones ℓ) < f z := lt_trans hfu_lt (hfu_gt z hz)
    have h2 : S_p⁻¹ * f ((-δ) • ones ℓ) < S_p⁻¹ * f z :=
      mul_lt_mul_of_pos_left h1 (inv_pos.mpr hSp_pos)
    rw [← hval_p_eq, ← hval_p_eq, value_smul, hval_ones, mul_one] at h2
    exact h2
  -- Step 4: Verify IsEpsWalrasianEq E ε p x
  have hcond2 : ∀ i : Fin h, ∀ y ∈ orthant ℓ, E.u i (x i) < E.u i y →
      value p (E.ω i) - δ < value p y := by
    intro i y hy_orth hy_lt
    have hz_mem : y - E.ω i ∈ Pstrict i := by
      refine ⟨by simpa using hy_orth, by simpa using hy_lt⟩
    have hsep := hstrict_sep (y - E.ω i)
      (subset_closure (subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, hz_mem⟩)))
    rw [value_sub] at hsep
    linarith
  have hlower : ∀ j : Fin h, value p (E.ω j) - δ ≤ value p (x j) := by
    intro j
    by_contra hlt
    push Not at hlt
    set t : ℝ := (value p (E.ω j) - δ - value p (x j)) / 2 with ht_def
    have ht_pos : 0 < t := by linarith
    have hy_orth : x j + t • ones ℓ ∈ orthant ℓ := by
      intro a
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply]
      linarith [hx.1 j a]
    have hy_lt : E.u j (x j) < E.u j (x j + t • ones ℓ) := by
      refine hE.strictMono j (x j) (hx.1 j) (x j + t • ones ℓ) hy_orth ?_ ?_
      · intro a
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply]
        linarith
      · intro heq
        have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply] at hcoord
        linarith
    have h2 := hcond2 j (x j + t • ones ℓ) hy_orth hy_lt
    rw [value_add, value_smul, hval_ones, mul_one] at h2
    linarith
  refine ⟨p, hp_simplex, hx, fun i => ⟨?_, ?_⟩⟩
  · rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hδ_le_ε : δ ≤ ε := div_le_self hε.le hh_ge1
      linarith [hlower i]
    · have hsum_diff : ∑ j : Fin h, (value p (x j) - value p (E.ω j)) = 0 := by
        rw [Finset.sum_sub_distrib, ← value_sum, ← value_sum, hx.2, sub_self]
      have herase : value p (x i) - value p (E.ω i) =
          ∑ j ∈ Finset.univ.erase i, (value p (E.ω j) - value p (x j)) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin h => value p (x j) - value p (E.ω j)) (Finset.mem_univ i)
        rw [hsum_diff] at hsplit
        have hneg : ∑ j ∈ Finset.univ.erase i, (value p (E.ω j) - value p (x j)) =
            -(∑ j ∈ Finset.univ.erase i, (value p (x j) - value p (E.ω j))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [herase]
      calc ∑ j ∈ Finset.univ.erase i, (value p (E.ω j) - value p (x j))
          ≤ ∑ _j ∈ Finset.univ.erase i, δ :=
            Finset.sum_le_sum fun j _ => by linarith [hlower j]
        _ = ((Finset.univ.erase i).card : ℝ) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (h : ℝ) * δ := by
            have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (h : ℝ) := by
              have : (Finset.univ.erase i).card ≤ h := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hcard_le hδ_pos.le
        _ = ε := by
            simp only [hδ_def]
            exact mul_div_cancel₀ ε hh_pos_r.ne'
  · intro y hy_orth hy_lt
    simpa [Fintype.card_fin, hδ_def] using hcond2 i y hy_orth hy_lt
