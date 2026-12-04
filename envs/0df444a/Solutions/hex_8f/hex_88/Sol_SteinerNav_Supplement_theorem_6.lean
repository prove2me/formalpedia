-- Prove2me | solution 1 for SteinerNav.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:14:05.38683+00:00
-- url     : https://prove2.me/submissions/a4fcdf11-37f4-4d6b-bf4c-91451e7a395f

import Definitions.hex_f0.hex_23.Def_SteinerNav_aspectRatio
import Definitions.hex_92.hex_2b.Def_SteinerNav_Supplement_BudgetedWalk

open SteinerNav SteinerNav.Supplement

private theorem pairDistanceBounds {d : ℕ} (P : Finset (Pt d)) (hn : 2 ≤ P.card) :
    0 < minDist P ∧ minDist P ≤ maxDist P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → minDist P ≤ dist x y ∧ dist x y ≤ maxDist P := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < P.card from hn)
  let distances : Finset ℝ := P.offDiag.image fun e => dist e.1 e.2
  have hmem (x y : Pt d) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
      dist x y ∈ distances :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  have hne : distances.Nonempty := ⟨_, hmem a b ha hb hab⟩
  have hset : {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ r = dist x y} =
      (distances : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred, Finset.mem_coe, distances, Finset.mem_image,
      Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  have hmin : minDist P = distances.min' hne := by
    rw [minDist, hset, (Finset.isLeast_min' distances hne).csInf_eq]
  have hmax : maxDist P = distances.max' hne := by
    rw [maxDist, hset, (Finset.isGreatest_max' distances hne).csSup_eq]
  obtain ⟨⟨x, y⟩, hxy, hdist⟩ := Finset.mem_image.mp (Finset.min'_mem distances hne)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin, ← hdist]
    exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  · rw [hmin, hmax]
    exact Finset.le_max' distances _ (Finset.min'_mem distances hne)
  · intro u hu v hv huv
    rw [hmin, hmax]
    exact ⟨Finset.min'_le distances _ (hmem u v hu hv huv),
      Finset.le_max' distances _ (hmem u v hu hv huv)⟩

theorem solution {d : ℕ} (α : ℝ) (hα : 1 < α) (P R : Finset (Pt d)) (E : Finset (Pt d × Pt d))
    (hn : 2 ≤ P.card) (hG : IsSteinerNavigable α P R E) (_hN : NoSteinerToSteiner R P E)
    (ζ : ℝ) (hζ : 0 < ζ) (q : Pt d) (j : ℕ) (x : ℕ → Pt d)
    (hwalk : IsBudgetedWalk E P q (searchBudget α (aspectRatio P) ζ) j x)
    (Cand : Finset (Pt d)) (hCand : IsCandidateSet E P R j x Cand)
    (y : Pt d) (hy : y ∈ Cand) (hymin : ∀ z ∈ Cand, dist y q ≤ dist z q) :
    (∀ p ∈ P, dist y q ≤ (approxConst α + ζ) * dist p q) ∧
      scanCount R (searchBudget α (aspectRatio P) ζ) j x ≤
        searchBudget α (aspectRatio P) ζ + 1 := by
  classical
  let k := searchBudget α (aspectRatio P) ζ
  change IsBudgetedWalk E P q k j x at hwalk
  change _ ∧ scanCount R k j x ≤ k + 1
  rcases hwalk with ⟨hstart, hj, hstep, hstop⟩
  refine ⟨?_, ?_⟩
  swap
  · unfold scanCount
    split <;> omega
  obtain ⟨hσ, hσD, hpair⟩ := pairDistanceBounds P hn
  obtain ⟨t, ht, hnearest⟩ := Finset.exists_min_image P (fun p => dist p q) ⟨x 0, hstart⟩
  let r := dist t q
  let C := approxConst α
  have hr : 0 ≤ r := dist_nonneg
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hC : 1 ≤ C := (le_div_iff₀ hα1).mpr (by linarith)
  have hCeq : C * (α - 1) = α + 1 := div_mul_cancel₀ _ hα1.ne'
  have hshift (δ : ℝ) : (δ + r) / α + r - C * r = (δ - C * r) / α := by
    field_simp [hα0.ne']
    linear_combination -r * hCeq
  have hvertex (i : ℕ) (hi : i ≤ j) : x i ∈ P ∪ R := by
    cases i with
    | zero => exact Finset.mem_union_left R hstart
    | succ i => exact (hG.2.1 _ _ (hstep i (by omega)).1).2
  have hneighbor {u : Pt d} (hu : u ∈ P ∪ R) (hne : t ≠ u) :
      ∃ v, (u, v) ∈ E ∧ dist v q ≤ (dist u q + r) / α + r := by
    obtain ⟨v, hv, hcov⟩ := hG.2.2 u hu t ht hne
    have ht' : dist u t ≤ dist u q + r := by
      simpa only [dist_comm q t] using dist_triangle u q t
    exact ⟨v, hv, calc
      dist v q ≤ dist v t + r := dist_triangle v t q
      _ ≤ dist u t / α + r := add_le_add_left (le_of_lt hcov) _
      _ ≤ (dist u q + r) / α + r :=
        add_le_add_left (div_le_div_of_nonneg_right ht' hα0.le) _⟩
  have hnext (i : ℕ) (hi : i < j) :
      dist (x (i + 1)) q - C * r ≤ (dist (x i) q - C * r) / α := by
    rw [← hshift]
    apply sub_le_sub_right
    by_cases heq : t = x i
    · have hr_le : r ≤ (dist (x i) q + r) / α + r :=
        le_add_of_nonneg_left (div_nonneg (add_nonneg dist_nonneg hr) hα0.le)
      have hstrict := (hstep i hi).2.1
      rw [← heq] at hstrict
      exact hstrict.le.trans hr_le
    · obtain ⟨v, hv, hvdist⟩ := hneighbor (hvertex i hi.le) heq
      exact ((hstep i hi).2.2 v hv).trans hvdist
  have hrun (i : ℕ) (hi : i ≤ j) :
      dist (x i) q - C * r ≤ maxDist P / α ^ i := by
    induction i with
    | zero =>
      have hdiam : dist (x 0) t ≤ maxDist P := by
        by_cases heq : x 0 = t
        · rw [heq, dist_self]
          exact hσ.le.trans hσD
        · exact (hpair _ hstart _ ht heq).2
      have htri := (dist_triangle (x 0) t q).trans (add_le_add_left hdiam r)
      simpa only [pow_zero, div_one] using
        (show dist (x 0) q - C * r ≤ maxDist P by
          nlinarith [mul_nonneg (sub_nonneg.mpr hC) hr])
    | succ i ih =>
      calc
        dist (x (i + 1)) q - C * r ≤ (dist (x i) q - C * r) / α := hnext i (by omega)
        _ ≤ (maxDist P / α ^ i) / α := div_le_div_of_nonneg_right (ih (by omega)) hα0.le
        _ = maxDist P / α ^ (i + 1) := by rw [div_div, ← pow_succ]
  -- The candidate set already requires the final Steiner vertex’s neighbors to be included.
  have hcandidateBound {e : ℝ} (he : 0 ≤ e) (hfinal : dist (x j) q - C * r ≤ e) :
      dist y q ≤ C * r + e := by
    rcases Finset.mem_union.mp (hvertex j le_rfl) with hxP | hxR
    · have hyx := hymin (x j) (hCand.2.1 j le_rfl hxP)
      linarith
    · have hne : t ≠ x j := fun heq => (Finset.disjoint_left.mp hG.1 hxR) (heq ▸ ht)
      obtain ⟨v, hv, hvdist⟩ := hneighbor (hvertex j le_rfl) hne
      have hyv := hymin v (hCand.2.2 hxR v hv)
      have hbound := calc
        dist y q - C * r ≤ ((dist (x j) q + r) / α + r) - C * r :=
          sub_le_sub_right (hyv.trans hvdist) _
        _ = (dist (x j) q - C * r) / α := hshift _
        _ ≤ e / α := div_le_div_of_nonneg_right hfinal hα0.le
        _ ≤ e := div_le_self he hα.le
      linarith
  intro p hp
  have happrox : dist y q ≤ (C + ζ) * r := by
    by_cases hearly : j < k
    · have hlocalBound : dist (x j) q - C * r ≤ 0 := by
        by_cases heq : t = x j
        · have hdist : dist (x j) q = r := by rw [← heq]
          rw [hdist, sub_nonpos]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hr
        · obtain ⟨v, hv, hvdist⟩ := hneighbor (hvertex j le_rfl) heq
          have hloc := (hstop hearly v hv).trans hvdist
          have hsub := sub_le_sub_right hloc (C * r)
          rw [hshift] at hsub
          by_contra! hpos
          exact (not_lt_of_ge hsub) (div_lt_self hpos hα)
      have hyBound := hcandidateBound le_rfl hlocalBound
      nlinarith [mul_nonneg hζ.le hr]
    · have hjk : j = k := le_antisymm hj (Nat.le_of_not_gt hearly)
      let e := maxDist P / α ^ k
      have hpow : 0 < α ^ k := pow_pos hα0 k
      have he : 0 ≤ e := div_nonneg (hσ.le.trans hσD) hpow.le
      have hyBound := hcandidateBound he (by simpa only [hjk] using hrun j le_rfl)
      have hΔ : 1 ≤ aspectRatio P := (one_le_div hσ).mpr hσD
      let m := max 1 ((C + 1) / ζ)
      have hm : 1 ≤ m := le_max_left _ _
      have harg : 0 < 2 * aspectRatio P * m := by positivity
      have hlog : Real.logb α (2 * aspectRatio P * m) ≤ (k : ℝ) :=
        Nat.le_ceil _
      have hpowBound := (Real.logb_le_iff_le_rpow hα harg).mp hlog
      rw [Real.rpow_natCast] at hpowBound
      have hscaled : 2 * maxDist P * m ≤ α ^ k * minDist P := by
        have haux : (2 * maxDist P * m) / minDist P ≤ α ^ k := by
          convert hpowBound using 1
          unfold aspectRatio
          ring
        exact (div_le_iff₀ hσ).mp haux
      have herror : 2 * e * m ≤ minDist P := by
        have haux : (2 * maxDist P * m) / α ^ k ≤ minDist P :=
          (div_le_iff₀ hpow).mpr (by simpa only [mul_comm (minDist P) (α ^ k)] using hscaled)
        convert haux using 1
        dsimp only [e]
        ring
      have hhalf : e ≤ minDist P / 2 := by
        have hmono := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * e by positivity)
        linarith
      by_cases hfar : minDist P ≤ 2 * (C + 1) * r
      · have hmono := mul_le_mul_of_nonneg_left
          (le_max_right (1 : ℝ) ((C + 1) / ζ)) (show 0 ≤ 2 * e by positivity)
        have hdiv : (2 * e * (C + 1)) / ζ ≤ minDist P := by
          rw [mul_div_assoc]
          exact hmono.trans herror
        have hmule := (div_le_iff₀ hζ).mp hdiv
        have hmulr := mul_le_mul_of_nonneg_right hfar hζ.le
        have he_le : e ≤ ζ * r := by
          apply (mul_le_mul_iff_left₀ (show 0 < 2 * (C + 1) by positivity)).mp
          calc
            e * (2 * (C + 1)) = 2 * e * (C + 1) := by ring
            _ ≤ minDist P * ζ := hmule
            _ ≤ 2 * (C + 1) * r * ζ := hmulr
            _ = ζ * r * (2 * (C + 1)) := by ring
        linarith
      · have hyt : y = t := by
          by_contra hne
          have hsep := (hpair y (hCand.1 hy) t ht hne).1
          have htri : dist y t ≤ dist y q + r := by
            simpa only [dist_comm q t] using dist_triangle y q t
          have hclose := lt_of_not_ge hfar
          linarith
        rw [hyt]
        change r ≤ (C + ζ) * r
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show 1 ≤ C + ζ by linarith) hr
  exact happrox.trans (mul_le_mul_of_nonneg_left (hnearest p hp) (by positivity))
