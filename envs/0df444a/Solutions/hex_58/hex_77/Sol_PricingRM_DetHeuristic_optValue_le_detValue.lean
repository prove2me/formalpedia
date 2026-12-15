-- Prove2me | solution 1 for PricingRM.DetHeuristic.optValue_le_detValue
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T22:53:07.760201+00:00
-- url     : https://prove2.me/submissions/a5e4c247-f29c-43f6-bbe6-b3584edf5b57

import Mathlib
import Definitions.hex_79.hex_fc.Def_PricingRM_DetHeuristic_PricingModel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PricingRM.DetHeuristic


lemma dp_bound {N : ℕ} (M : PricingModel N) (lam : ℝ) (hlam : 0 ≤ lam) (ψ : ℕ → ℝ)
    (hψ0 : ∀ j, 0 ≤ ψ j)
    (hψ : ∀ (j : ℕ) (h : j < N) (p : ℝ), 0 ≤ p → (p - lam) * meanDemand M ⟨j, h⟩ p ≤ ψ j) :
    ∀ (k : ℕ) (hk : k ≤ N) (C : ℝ), 0 ≤ C →
      valueToGo M k hk C ≤ ENNReal.ofReal (lam * C + ∑ i ∈ Finset.range k, ψ (N - 1 - i)) := by
  intro k
  induction k with
  | zero => intro hk C hC; simp [valueToGo]
  | succ k ih =>
    intro hk C hC
    simp only [valueToGo]
    refine iSup₂_le fun p hp => ?_
    have hp0 : 0 ≤ p := hp
    set μ := M.μ ⟨N - (k + 1), by omega⟩ p with hμ
    have : IsProbabilityMeasure μ := M.isProb _ _
    set T : ℝ := ∑ i ∈ Finset.range k, ψ (N - 1 - i) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => hψ0 _
    have hid : Integrable (fun x : ℝ => x) μ := M.integrable _ p
    have hint : Integrable (fun x : ℝ => min x C) μ := MeasureTheory.Integrable.inf hid (integrable_const C)
    have hnn := M.nonneg ⟨N - (k + 1), by omega⟩ p
    have h1 : ∫⁻ x, (ENNReal.ofReal (p * min x C) +
          valueToGo M k (Nat.le_of_succ_le hk) (C - min x C)) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((p - lam) * min x C + (lam * C + T)) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hnn] with x hx
      have hs0 : 0 ≤ min x C := le_min hx hC
      have hsC : min x C ≤ C := min_le_right _ _
      have := ih (Nat.le_of_succ_le hk) (C - min x C) (by linarith)
      calc ENNReal.ofReal (p * min x C) + valueToGo M k (Nat.le_of_succ_le hk) (C - min x C)
          ≤ ENNReal.ofReal (p * min x C) + ENNReal.ofReal (lam * (C - min x C) + T) :=
            by gcongr
        _ = ENNReal.ofReal (p * min x C + (lam * (C - min x C) + T)) := by
            exact (ENNReal.ofReal_add (by positivity)
              (by nlinarith [mul_nonneg hlam (sub_nonneg.2 hsC)])).symm
        _ = _ := by congr 1; ring
    refine h1.trans ?_
    have hint2 : Integrable (fun x : ℝ => (p - lam) * min x C + (lam * C + T)) μ :=
      (hint.const_mul _).add (integrable_const _)
    have hnn2 : 0 ≤ᵐ[μ] fun x : ℝ => (p - lam) * min x C + (lam * C + T) := by
      filter_upwards [hnn] with x hx
      have hs0 : 0 ≤ min x C := le_min hx hC
      have hsC : min x C ≤ C := min_le_right _ _
      show (0:ℝ) ≤ _
      rcases le_total lam p with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) hs0, mul_nonneg hlam hC]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hsC), mul_nonneg hp0 hC]
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2]
    have hI : ∫ x, ((p - lam) * min x C + (lam * C + T)) ∂μ
        = (p - lam) * ∫ x, min x C ∂μ + (lam * C + T) := by
      rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul]
      simp
    have hmin_le : ∫ x, min x C ∂μ ≤ meanDemand M ⟨N - (k + 1), by omega⟩ p :=
      integral_mono hint hid
        (fun x => min_le_left _ _)
    have hmin_nn : 0 ≤ ∫ x, min x C ∂μ :=
      integral_nonneg_of_ae (by filter_upwards [hnn] with x hx; exact le_min hx hC)
    have hψ' := hψ (N - (k + 1)) (by omega) p hp0
    have hsum : ∑ i ∈ Finset.range (k + 1), ψ (N - 1 - i) = T + ψ (N - (k + 1)) := by
      rw [Finset.sum_range_succ]; congr 2; omega
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hI, hsum]
    rcases le_total lam p with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hmin_le (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) hmin_nn, hψ0 (N - (k + 1))]



lemma split_sup {N : ℕ} (f : Fin N → ℝ → ℝ) (H : ℝ) (p0 : Fin N → ℝ) (hp0 : ∀ n, 0 ≤ p0 n)
    (h : ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, f n (p n) ≤ H) :
    ∃ φ : Fin N → ℝ, (∀ n p, 0 ≤ p → f n p ≤ φ n) ∧ ∑ n, φ n ≤ H := by
  have hbdd : ∀ n, BddAbove (Set.range fun p : Set.Ici (0:ℝ) => f n p.1) := by
    intro n
    refine ⟨H - ∑ i ∈ Finset.univ.erase n, f i (p0 i), ?_⟩
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    have hp' : 0 ≤ p := hp
    have := h (Function.update p0 n p) (by
      intro i; by_cases hi : i = n
      · subst hi; simpa using hp'
      · simpa [hi] using hp0 i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at this
    have e : ∑ i ∈ Finset.univ.erase n, f i (Function.update p0 n p i)
        = ∑ i ∈ Finset.univ.erase n, f i (p0 i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self] at this
    rw [e] at this
    show f n p ≤ _
    linarith
  refine ⟨fun n => ⨆ p : Set.Ici (0:ℝ), f n p.1, ?_, ?_⟩
  · intro n p hp
    exact le_ciSup (hbdd n) (⟨p, hp⟩ : Set.Ici (0:ℝ))
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hex : ∀ n, ∃ p : ℝ, 0 ≤ p ∧ (⨆ q : Set.Ici (0:ℝ), f n q.1) - ε / ((N:ℝ)+1) < f n p := by
      intro n
      have : (⨆ q : Set.Ici (0:ℝ), f n q.1) - ε / ((N:ℝ)+1) < ⨆ q : Set.Ici (0:ℝ), f n q.1 := by
        have : 0 < ε / ((N:ℝ)+1) := by positivity
        linarith
      obtain ⟨⟨q, hq⟩, hq2⟩ := exists_lt_of_lt_ciSup this
      exact ⟨q, hq, hq2⟩
    choose p hp0' hp using hex
    have h1 := h p hp0'
    have h2 : ∑ n, ((⨆ q : Set.Ici (0:ℝ), f n q.1) - ε / ((N:ℝ)+1)) ≤ ∑ n, f n (p n) :=
      Finset.sum_le_sum fun n _ => (hp n).le
    rw [Finset.sum_sub_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (N:ℝ) * (ε / ((N:ℝ)+1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hN]; nlinarith
    linarith



lemma duality {N : ℕ} (m g : Fin N → ℝ → ℝ)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (g n))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (m n))
    (C₀ : ℝ) (p0 : Fin N → ℝ) (hp0 : ∀ n, 0 ≤ p0 n) (hs : ∑ n, m n (p0 n) < C₀)
    (G : ℝ)
    (hG : ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, m n (p n) ≤ C₀ → ∑ n, g n (p n) ≤ G) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) →
      ∑ n, g n (p n) - lam * ∑ n, m n (p n) ≤ G - lam * C₀ := by
  let S : Set (ℝ × ℝ) := {q | ∃ p : Fin N → ℝ, (∀ n, 0 ≤ p n) ∧
      ∑ n, m n (p n) < q.1 ∧ q.2 < ∑ n, g n (p n)}
  have hSopen : IsOpen S := by
    have : S = ⋃ p : {p : Fin N → ℝ // ∀ n, 0 ≤ p n},
        {q : ℝ × ℝ | ∑ n, m n (p.1 n) < q.1 ∧ q.2 < ∑ n, g n (p.1 n)} := by
      ext q; simp only [S, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨p, h1, h2⟩; exact ⟨⟨p, h1⟩, h2⟩
      · rintro ⟨⟨p, h1⟩, h2⟩; exact ⟨p, h1, h2⟩
    rw [this]
    refine isOpen_iUnion fun p => ?_
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hSconv : Convex ℝ S := by
    rintro q ⟨p, hp, hq1, hq2⟩ q' ⟨p', hp', hq1', hq2'⟩ a b ha hb hab
    refine ⟨a • p + b • p', fun n => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hp n, hp' n, mul_nonneg ha (hp n), mul_nonneg hb (hp' n)]
    · have hle : ∑ n, m n ((a • p + b • p') n) ≤ a * ∑ n, m n (p n) + b * ∑ n, m n (p' n) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        exact (hconv n).2 (hp n) (hp' n) ha hb hab
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases ha.eq_or_lt with h | h
      · have : b = 1 := by linarith
        subst this; rw [← h] at hle ⊢; linarith
      · nlinarith [mul_pos h (sub_pos.2 hq1), mul_nonneg hb (sub_pos.2 hq1').le]
    · have hle : a * ∑ n, g n (p n) + b * ∑ n, g n (p' n) ≤ ∑ n, g n ((a • p + b • p') n) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        exact (hconc n).2 (hp n) (hp' n) ha hb hab
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rcases ha.eq_or_lt with h | h
      · have : b = 1 := by linarith
        subst this; rw [← h] at hle ⊢; linarith
      · nlinarith [mul_pos h (sub_pos.2 hq2), mul_nonneg hb (sub_pos.2 hq2').le]
  have hnot : ((C₀, G) : ℝ × ℝ) ∉ S := by
    rintro ⟨p, hp, h1, h2⟩
    have := hG p hp h1.le
    simp only at h1 h2
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hnot
  set α := f (1, 0) with hα
  set β := f (0, 1) with hβ
  have hfq : ∀ u v : ℝ, f (u, v) = α * u + β * v := by
    intro u v
    have : ((u, v) : ℝ × ℝ) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul]; simp [hα, hβ]; ring
  have hmem : ∀ u v : ℝ, ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, m n (p n) < u →
      v < ∑ n, g n (p n) → α * u + β * v < α * C₀ + β * G := by
    intro u v p hp h1 h2
    have := hf (u, v) ⟨p, hp, h1, h2⟩
    rwa [hfq, hfq] at this
  set a0 := ∑ n, m n (p0 n)
  set b0 := ∑ n, g n (p0 n)
  have hβpos : 0 < β := by
    by_contra hle
    push Not at hle
    have := hmem C₀ (min (b0 - 1) G - 1) p0 hp0 hs (by
      have := min_le_left (b0 - 1) G; linarith)
    have h2 : min (b0 - 1) G - 1 < G := by have := min_le_right (b0 - 1) G; linarith
    nlinarith
  have hαle : α ≤ 0 := by
    by_contra hle
    push Not at hle
    set v := b0 - 1
    have hv : v < b0 := by simp [v]
    set t := β * (G - v) / α with ht
    set u := C₀ + 1 + |t|
    have hu : a0 < u := by have := abs_nonneg t; linarith
    have := hmem u v p0 hp0 hu hv
    have e : α * t = β * (G - v) := by simp only [ht]; field_simp
    have e2 : α * t ≤ α * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hle.le
    have e3 : α * u = α * C₀ + α + α * |t| := by simp only [u]; ring
    nlinarith
  refine ⟨-α / β, div_nonneg (by linarith) hβpos.le, fun p hp => ?_⟩
  have key : α * ∑ n, m n (p n) + β * ∑ n, g n (p n) ≤ α * C₀ + β * G := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hδ : 0 < ε / (|α| + β + 1) := by positivity
    have hδ2 : ε / (|α| + β + 1) * (|α| + β + 1) = ε := by field_simp
    have := hmem (∑ n, m n (p n) + ε / (|α| + β + 1)) (∑ n, g n (p n) - ε / (|α| + β + 1)) p hp
      (by linarith) (by linarith)
    have h3 : (β - α) * (ε / (|α| + β + 1)) ≤ (|α| + β) * (ε / (|α| + β + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le α]) hδ.le
    nlinarith
  have hr : -α / β * β = -α := by field_simp
  have : β * (∑ n, g n (p n) - (-α / β) * ∑ n, m n (p n)) ≤ β * (G - (-α / β) * C₀) := by
    have hα' : α = -(-α / β * β) := by rw [hr]; ring
    generalize -α / β * β = z at hα'
    rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_comm β (-α / β), hr]
    linarith
  exact le_of_mul_le_mul_left this hβpos


theorem main {N : ℕ} (M : PricingModel N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (meanDemand M n))
    (C₀ : ℝ) (hslater : ∃ pinf : ℝ, 0 ≤ pinf ∧ ∑ n, meanDemand M n pinf < C₀) :
    ((optValue M C₀ : ℝ≥0∞) : EReal) ≤ detValue M C₀ := by
  obtain ⟨pinf, hpinf, hs⟩ := hslater
  have hm0 : ∀ n p, 0 ≤ meanDemand M n p := fun n p =>
    integral_nonneg_of_ae (M.nonneg n p)
  have hC0 : 0 ≤ C₀ := by
    have : 0 ≤ ∑ n, meanDemand M n pinf := Finset.sum_nonneg fun n _ => hm0 n pinf
    linarith
  by_cases hG : detValue M C₀ = ⊤
  · rw [hG]; exact le_top
  have hfeas0 : DetFeasible M C₀ (fun _ => pinf) := ⟨fun _ => hpinf, hs.le⟩
  have hle : ∀ q, DetFeasible M C₀ q → ((detObjective M q : ℝ) : EReal) ≤ detValue M C₀ :=
    fun q hq => le_iSup (fun q : {q : Fin N → ℝ // DetFeasible M C₀ q} =>
      ((detObjective M q.1 : ℝ) : EReal)) ⟨q, hq⟩
  have hbot : detValue M C₀ ≠ ⊥ := by
    intro h
    have := hle _ hfeas0
    rw [h] at this
    exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)
  set G := (detValue M C₀).toReal with hGdef
  have hGe : detValue M C₀ = (G : EReal) := (EReal.coe_toReal hG hbot).symm
  have hobj : ∀ q, DetFeasible M C₀ q → detObjective M q ≤ G := by
    intro q hq
    have := hle q hq
    rw [hGe] at this
    exact EReal.coe_le_coe_iff.1 this
  have hG0 : 0 ≤ G := by
    have := hobj _ hfeas0
    have h2 : 0 ≤ detObjective M (fun _ => pinf) :=
      Finset.sum_nonneg fun n _ => mul_nonneg hpinf (hm0 n pinf)
    linarith
  obtain ⟨lam, hlam, hdual⟩ := duality (fun n p => meanDemand M n p)
    (fun n p => p * meanDemand M n p) hconc hconv C₀ (fun _ => pinf) (fun _ => hpinf) hs G
    (fun p hp h => hobj p ⟨hp, h⟩)
  obtain ⟨φ, hφ, hφsum⟩ := split_sup (fun n p => (p - lam) * meanDemand M n p) (G - lam * C₀)
    (fun _ => pinf) (fun _ => hpinf) (by
      intro p hp
      have := hdual p hp
      rw [Finset.mul_sum] at this
      rw [← Finset.sum_sub_distrib] at this
      convert this using 2 with n
      ring)
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => by
    have := hφ n lam hlam
    simpa using this
  set ψ : ℕ → ℝ := fun j => if h : j < N then φ ⟨j, h⟩ else 0 with hψdef
  have hψ0 : ∀ j, 0 ≤ ψ j := fun j => by
    simp only [hψdef]; split_ifs
    · exact hφ0 _
    · exact le_rfl
  have hψ : ∀ (j : ℕ) (h : j < N) (p : ℝ), 0 ≤ p → (p - lam) * meanDemand M ⟨j, h⟩ p ≤ ψ j := by
    intro j h p hp
    simp only [hψdef, dif_pos h]
    exact hφ ⟨j, h⟩ p hp
  have hdp := dp_bound M lam hlam ψ hψ0 hψ N le_rfl C₀ hC0
  have hsum : ∑ i ∈ Finset.range N, ψ (N - 1 - i) = ∑ n, φ n := by
    rw [Finset.sum_range_reflect ψ N, ← Fin.sum_univ_eq_sum_range ψ N]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hψdef, dif_pos n.2]
  rw [hsum] at hdp
  have h1 : optValue M C₀ ≤ ENNReal.ofReal G := by
    refine hdp.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  rw [hGe]
  have h2 : ((optValue M C₀ : ℝ≥0∞) : EReal) ≤ ((ENNReal.ofReal G : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
  rwa [EReal.coe_ennreal_ofReal, max_eq_left hG0] at h2

end PricingRM.DetHeuristic

theorem solution {N : ℕ} (M : PricingRM.DetHeuristic.PricingModel N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * PricingRM.DetHeuristic.meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (PricingRM.DetHeuristic.meanDemand M n))
    (C₀ : ℝ) (hslater : ∃ pinf : ℝ, 0 ≤ pinf ∧ ∑ n, PricingRM.DetHeuristic.meanDemand M n pinf < C₀) :
    ((PricingRM.DetHeuristic.optValue M C₀ : ℝ≥0∞) : EReal) ≤ PricingRM.DetHeuristic.detValue M C₀ :=
  PricingRM.DetHeuristic.main M hconc hconv C₀ hslater
