-- Prove2me | solution 1 for FuchsThesis.HonestExpert.eq_2_67_2_69
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:27:18.927469+00:00
-- url     : https://prove2.me/submissions/4640ff79-3776-48a3-900a-422ac736e900

import Definitions.hex_78.hex_dd.Def_FuchsThesis_HonestExpert_KeepsHonest
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCH
open FuchsThesis.HonestExpert Filter Topology
variable {n : ℕ} {F : Fin n → ℝ → ℝ}

/-- Honesty restricted to two coordinates, the rest of the mass on the others. -/
theorem pair (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpr : p < r) (hqr : q < r) (hr : r < 1) :
    p * F i q + (r - p) * F j (r - q) ≤ p * F i p + (r - p) * F j (r - p) := by
  classical
  set R : Finset (Fin n) := (Finset.univ.erase i).erase j with hR
  have jm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩
  have card : R.card = n - 2 := by
    rw [hR, Finset.card_erase_of_mem jm, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have cpos : 0 < R.card := by omega
  have cR : (0:ℝ) < R.card := by exact_mod_cast cpos
  set e : ℝ := (1 - r) / R.card with he
  have e0 : 0 < e := div_pos (by linarith) cR
  set D : ℝ → Fin n → ℝ := fun x k => if k = i then x else if k = j then r - x else e with hD
  have split : ∀ f : Fin n → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ R, f k := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f jm, add_assoc]
  have Ri : ∀ x, ∀ k ∈ R, D x k = e := by
    intro x k hk
    have a := Finset.mem_erase.1 hk
    have b := Finset.mem_erase.1 a.2
    simp only [hD, if_neg b.1, if_neg a.1]
  have Di : ∀ x, D x i = x := fun x => by simp only [hD, if_true]
  have Dj : ∀ x, D x j = r - x := fun x => by simp only [hD, if_neg (Ne.symm hij), if_true]
  have dist : ∀ x, 0 < x → x < r → IsPosDist (D x) := by
    intro x x0 xr
    refine ⟨fun k => ?_, ?_⟩
    · simp only [hD]
      split_ifs
      · exact x0
      · linarith
      · exact e0
    · rw [split, Di, Dj, Finset.sum_congr rfl (Ri x), Finset.sum_const, nsmul_eq_mul, he, mul_div_cancel₀ _ cR.ne']
      ring
  have h := hF (D p) (D q) (dist p hp hpr) (dist q hq hqr)
  rw [split (fun k => D p k * F k (D q k)), split (fun k => D p k * F k (D p k))] at h
  simp only [Di, Dj] at h
  have rest : ∑ k ∈ R, D p k * F k (D q k) = ∑ k ∈ R, D p k * F k (D p k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Ri q k hk, Ri p k hk]
  rw [rest] at h
  linarith

theorem deriv_rel (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1)
    (hd : DifferentiableAt ℝ (F j) (r - p)) :
    HasDerivAt (F i) ((r - p) / p * deriv (F j) (r - p)) p := by
  set d := deriv (F j) (r - p) with hdd
  rw [hasDerivAt_iff_tendsto_slope]
  -- difference quotient of F j along the reflected argument
  set sj : ℝ → ℝ := fun q => (F j (r - q) - F j (r - p)) / (p - q) with hsj
  have tj : Tendsto sj (𝓝[≠] p) (𝓝 d) := by
    have h := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
    have m : Tendsto (fun q => r - q) (𝓝[≠] p) (𝓝[≠] (r - p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        intro c
        have : r - q = r - p := c
        exact hq (by simp only [Set.mem_singleton_iff]; linarith)
    refine (h.comp m).congr' ?_
    filter_upwards with q
    simp only [Function.comp, slope_def_field, hsj]
    congr 1
    ring
  have t1 : Tendsto (fun q => (r - p) / p * sj q) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := tj.const_mul _
  have t2 : Tendsto (fun q => (r - q) / q * sj q) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have c : Tendsto (fun q : ℝ => (r - q) / q) (𝓝 p) (𝓝 ((r - p) / p)) :=
      (tendsto_const_nhds.sub tendsto_id).div tendsto_id hp.ne'
    exact (c.mono_left nhdsWithin_le_nhds).mul tj
  have lo : Tendsto (fun q => min ((r - p) / p * sj q) ((r - q) / q * sj q)) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have := t1.min t2; rwa [min_self] at this
  have hi : Tendsto (fun q => max ((r - p) / p * sj q) ((r - q) / q * sj q)) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have := t1.max t2; rwa [max_self] at this
  have near : ∀ᶠ q in 𝓝[≠] p, q ∈ Set.Ioo 0 r ∧ q ≠ p := by
    have a : ∀ᶠ q in 𝓝[≠] p, q ∈ Set.Ioo 0 r := nhdsWithin_le_nhds (Ioo_mem_nhds hp hpr)
    exact a.and self_mem_nhdsWithin
  have between : ∀ᶠ q in 𝓝[≠] p, min ((r - p) / p * sj q) ((r - q) / q * sj q) ≤ slope (F i) p q
      ∧ slope (F i) p q ≤ max ((r - p) / p * sj q) ((r - q) / q * sj q) := by
    filter_upwards [near] with q hq
    obtain ⟨⟨q0, qr⟩, qp⟩ := hq
    have a := pair hn hF hij hp q0 hpr qr hr
    have b := pair hn hF hij q0 hp qr hpr hr
    set dj := F j (r - q) - F j (r - p) with hdj
    set di := F i p - F i q with hdi
    have A : (r - p) / p * dj ≤ di := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      have e : (r - p) * dj = (r - p) * F j (r - q) - (r - p) * F j (r - p) := by rw [hdj]; ring
      have f : di * p = p * F i p - p * F i q := by rw [hdi]; ring
      linarith
    have B : di ≤ (r - q) / q * dj := by
      rw [div_mul_eq_mul_div, le_div_iff₀ q0]
      have e : (r - q) * dj = (r - q) * F j (r - q) - (r - q) * F j (r - p) := by rw [hdj]; ring
      have f : di * q = q * F i p - q * F i q := by rw [hdi]; ring
      linarith
    have sl : slope (F i) p q = di / (p - q) := by
      rw [slope_def_field, hdi]
      rw [← neg_sub (F i p), ← neg_sub p q, neg_div_neg_eq]
    have s1 : (r - p) / p * sj q = ((r - p) / p * dj) / (p - q) := by simp only [hsj, ← hdj]; ring
    have s2 : (r - q) / q * sj q = ((r - q) / q * dj) / (p - q) := by simp only [hsj, ← hdj]; ring
    rw [sl, s1, s2]
    rcases lt_or_gt_of_ne qp with c | c
    · have pos : 0 < p - q := by linarith
      exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right A pos.le),
        (div_le_div_of_nonneg_right B pos.le).trans (le_max_right _ _)⟩
    · have neg : p - q < 0 := by linarith
      exact ⟨(min_le_right _ _).trans (div_le_div_of_nonpos_of_le neg.le B),
        (div_le_div_of_nonpos_of_le neg.le A).trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (between.mono (fun _ h => h.1)) (between.mono (fun _ h => h.2))

theorem mono (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) : MonotoneOn (F i) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with c | c
  · rw [c]
  set r : ℝ := (1 + b)/2 with hr
  have br : b < r := by rw [hr]; linarith [hb.2]
  have r1 : r < 1 := by rw [hr]; linarith [hb.2]
  have ar : a < r := c.trans br
  have x := pair hn hF hij ha.1 hb.1 ar br r1
  have y := pair hn hF hij hb.1 ha.1 br ar r1
  -- eliminate the second coordinate
  have u : 0 < r - a := by linarith
  have v : 0 < r - b := by linarith
  have X := mul_le_mul_of_nonneg_left x v.le
  have Y := mul_le_mul_of_nonneg_left y u.le
  have key : 0 ≤ (b * (r - a) - a * (r - b)) * (F i b - F i a) := by nlinarith [X, Y]
  have coef : 0 < b * (r - a) - a * (r - b) := by
    have : b * (r - a) - a * (r - b) = r * (b - a) := by ring
    rw [this]; exact mul_pos (by linarith [ha.1]) (by linarith)
  have := nonneg_of_mul_nonneg_right key coef
  linarith

theorem diff_all (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) :
    ∀ p ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (F i) p := by
  intro p hp
  have ae := (mono hn hF (Ne.symm hij)).ae_differentiableWithinAt_of_mem
  have ex : ∃ x ∈ Set.Ioo (0:ℝ) (1 - p), DifferentiableAt ℝ (F j) x := by
    by_contra c
    push Not at c
    have sub : Set.Ioo (0:ℝ) (1 - p) ⊆ {x | ¬ (x ∈ Set.Ioo (0:ℝ) 1 → DifferentiableWithinAt ℝ (F j) (Set.Ioo 0 1) x)} := by
      intro x hx h
      have m : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2, hp.1]⟩
      exact c x hx ((h m).differentiableAt (isOpen_Ioo.mem_nhds m))
    have z := MeasureTheory.measure_mono_null sub (MeasureTheory.ae_iff.1 ae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z
    linarith [hp.2]
  obtain ⟨x, hx, dx⟩ := ex
  have e : p + x - p = x := by ring
  exact (deriv_rel hn hF hij (r := p + x) hp.1 (by linarith [hx.1]) (by linarith [hx.2]) (by rw [e]; exact dx)).differentiableAt

end WCH
end

namespace FuchsThesis.HonestExpert

/-- **(2.67)–(2.69): two honest payoffs are logarithms with a common nonnegative coefficient.**
Fuchs, *Distinguishability and Accessible Information in Quantum Theory*, arXiv:quant-ph/9601020v1,
§2.3.1, eqs. (2.67)–(2.69), p.23 (PDF p.32): "there must be a constant α such that
p F₁′(p) = s F₂′(s) = α. Because F₁ and F₂ are monotonically nondecreasing, α ≥ 0. So
F₁′(p) = α/p and F₂′(p) = α/p; integrating this we get F₁(p) = α ln p + γ₁ and
F₂(p) = α ln p + γ₂ where γ₁ and γ₂ are integration constants."

For `n ≥ 3`, payoffs `F` keeping the expert honest and outcomes `i ≠ j` (the page's `1, 2`), there
are reals `α ≥ 0`, `γ_i`, `γ_j` such that for every `p ∈ (0, 1)`:
`F_i` and `F_j` are differentiable at `p` with `p F_i′(p) = p F_j′(p) = α` ((2.67)–(2.68)), and
`F_i(p) = α ln p + γ_i`, `F_j(p) = α ln p + γ_j` ((2.69)).

**Formalization Note.** `ln` is `Real.log` (natural logarithm); `p` ranges over the open interval
`(0, 1)`, where the logarithm is defined and which is the range of the coordinates of strictly
positive distributions. -/
theorem _root_.solution {n : ℕ} (hn : 3 ≤ n) {F : Fin n → ℝ → ℝ} (hF : KeepsHonest F)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ α : ℝ, 0 ≤ α ∧ ∃ γi γj : ℝ, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (F i) p ∧ DifferentiableAt ℝ (F j) p ∧
        p * deriv (F i) p = α ∧ p * deriv (F j) p = α ∧
        F i p = α * Real.log p + γi ∧ F j p = α * Real.log p + γj  := by
  have di := WCH.diff_all hn hF hij
  have dj := WCH.diff_all hn hF (Ne.symm hij)
  have rel : ∀ p x : ℝ, 0 < p → 0 < x → p + x < 1 → p * deriv (F i) p = x * deriv (F j) x := by
    intro p x hp hx h1
    have m : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx, by linarith⟩
    have e : p + x - p = x := by ring
    have h := WCH.deriv_rel hn hF hij (r := p + x) hp (by linarith) h1 (by rw [e]; exact dj x m)
    rw [e] at h
    rw [h.deriv, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  set α : ℝ := (1/4) * deriv (F i) (1/4) with hα
  have ui : ∀ p ∈ Set.Ioo (0:ℝ) 1, p * deriv (F i) p = α := by
    intro p hp
    set x := min (1/4) ((1 - p)/2) with hx
    have x0 : 0 < x := lt_min (by norm_num) (by linarith [hp.2])
    have a : p + x < 1 := by
      have : x ≤ (1-p)/2 := min_le_right _ _
      linarith [hp.2]
    have b : (1/4:ℝ) + x < 1 := by
      have : x ≤ 1/4 := min_le_left _ _
      linarith
    rw [rel p x hp.1 x0 a, ← rel (1/4) x (by norm_num) x0 b]
  have vj : ∀ x ∈ Set.Ioo (0:ℝ) 1, x * deriv (F j) x = α := by
    intro x hx
    set p := min (1/4) ((1 - x)/2) with hp
    have p0 : 0 < p := lt_min (by norm_num) (by linarith [hx.2])
    have a : p + x < 1 := by
      have : p ≤ (1-x)/2 := min_le_right _ _
      linarith [hx.2]
    rw [← rel p x p0 hx.1 a]
    exact ui p ⟨p0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have α0 : 0 ≤ α := by
    have m : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    refine mul_nonneg (by norm_num) ?_
    have h := (WCH.mono hn hF hij).derivWithin_nonneg (x := (1/4:ℝ))
    rwa [derivWithin_of_isOpen isOpen_Ioo m] at h
  have integ : ∀ (G : ℝ → ℝ), (∀ p ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ G p) → (∀ p ∈ Set.Ioo (0:ℝ) 1, p * deriv G p = α) →
      ∃ γ : ℝ, ∀ p ∈ Set.Ioo (0:ℝ) 1, G p = α * Real.log p + γ := by
    intro G dG vG
    set D : ℝ → ℝ := fun p => G p - α * Real.log p with hD
    have dD : ∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt D 0 p := by
      intro p hp
      have a := (dG p hp).hasDerivAt.sub ((Real.hasDerivAt_log hp.1.ne').const_mul α)
      have e : deriv G p - α * p⁻¹ = 0 := by
        rw [← vG p hp]
        have := hp.1.ne'
        field_simp
        ring
      rwa [e] at a
    refine ⟨D (1/4), fun p hp => ?_⟩
    have m : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have c := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (dD x hx).differentiableAt.differentiableWithinAt) (fun x hx => (dD x hx).deriv) hp m
    rw [← c]
    simp only [hD]
    ring
  obtain ⟨γi, hi⟩ := integ (F i) di ui
  obtain ⟨γj, hj⟩ := integ (F j) dj vj
  exact ⟨α, α0, γi, γj, fun p hp => ⟨di p hp, dj p hp, ui p hp, vj p hp, hi p hp, hj p hp⟩⟩


end FuchsThesis.HonestExpert

