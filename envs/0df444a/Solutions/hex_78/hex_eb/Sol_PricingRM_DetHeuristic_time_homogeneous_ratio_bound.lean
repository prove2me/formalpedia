-- Prove2me | solution 1 for PricingRM.DetHeuristic.time_homogeneous_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T23:02:03.174551+00:00
-- url     : https://prove2.me/submissions/6b9fc70f-704d-4c14-9daf-c8c3387576fb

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



lemma ae_nonneg_pi {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ x) : ∀ᵐ x ∂Measure.pi ν, ∀ i, 0 ≤ x i := by
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := ν) (i := i)).eventually (h i)

lemma min_split (x s C : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) (hC : 0 ≤ C) :
    min (x + s) C = min x C + min s (C - min x C) := by
  rcases le_total x C with h | h
  · rw [min_eq_left h]
    rcases le_total s (C - x) with h2 | h2
    · rw [min_eq_left h2, min_eq_left (by linarith)]
    · rw [min_eq_right h2, min_eq_right (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith), sub_self, min_eq_right hs]; ring

lemma integrable_min_pi {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ x) (C : ℝ) (hC : 0 ≤ C) :
    Integrable (fun s : Fin k → ℝ => min (∑ j, s j) C) (Measure.pi ν) := by
  refine Integrable.of_bound (C := C) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [ae_nonneg_pi ν h] with s hs
    have : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ => hs j
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min this hC)]
    exact min_le_right _ _

lemma pi_succ_integral {k : ℕ} (μs : Fin (k+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)]
    (h : ∀ i, ∀ᵐ x ∂μs i, 0 ≤ x) (C : ℝ) (hC : 0 ≤ C) :
    ∫ x, min (∑ j, x j) C ∂Measure.pi μs =
      ∫ x0, ∫ s, min (x0 + ∑ j, s j) C ∂Measure.pi (fun j : Fin k => μs j.succ) ∂μs 0 ∧
    Integrable (fun x0 => ∫ s, min (x0 + ∑ j, s j) C ∂Measure.pi (fun j : Fin k => μs j.succ)) (μs 0) := by
  have hmp := (measurePreserving_piFinSuccAbove μs 0).symm
  have hint := integrable_min_pi μs h C hC
  have e1 : ∀ y : ℝ × (Fin k → ℝ),
      min (∑ j, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm y j) C
        = min (y.1 + ∑ j, y.2 j) C := by
    intro y
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.sum_univ_succ]
  have hint2 : Integrable (fun y : ℝ × (Fin k → ℝ) => min (y.1 + ∑ j, y.2 j) C)
      ((μs 0).prod (Measure.pi fun j : Fin k => μs (Fin.succAbove 0 j))) := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
    simpa [Function.comp_def, e1] using this
  have hc := hmp.integral_comp' (g := fun x => min (∑ j, x j) C)
  simp only [e1] at hc
  refine ⟨?_, ?_⟩
  · rw [← hc, integral_prod _ hint2]
    simp [Fin.succAbove_zero]
  · simpa [Fin.succAbove_zero] using hint2.integral_prod_left


lemma dp_const {N : ℕ} (M : PricingModel N) (p : ℝ) (hp : 0 ≤ p) :
    ∀ (k : ℕ) (hk : k ≤ N) (C : ℝ), 0 ≤ C →
      ENNReal.ofReal (p * ∫ x, min (∑ i, x i) C
        ∂Measure.pi (fun i : Fin k => M.μ ⟨N - k + i, by have := i.2; omega⟩ p))
        ≤ valueToGo M k hk C := by
  intro k
  induction k with
  | zero =>
    intro hk C hC
    simp [valueToGo, min_eq_left hC]
  | succ k ih =>
    intro hk C hC
    simp only [valueToGo]
    refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ Set.Ici (0:ℝ)) => ∫⁻ x,
      (ENNReal.ofReal (p * min x C) + valueToGo M k (Nat.le_of_succ_le hk) (C - min x C))
        ∂(M.μ ⟨N - (k + 1), by omega⟩ p)) p (Set.mem_Ici.2 hp))
    set μs : Fin (k+1) → Measure ℝ := fun i => M.μ ⟨N - (k+1) + i, by have := i.2; omega⟩ p with hμs
    have hprob : ∀ i, IsProbabilityMeasure (μs i) := fun i => M.isProb _ _
    have hnn : ∀ i, ∀ᵐ x ∂μs i, 0 ≤ x := fun i => M.nonneg _ _
    obtain ⟨h1, h2⟩ := pi_succ_integral μs hnn C hC
    have hμ0 : μs 0 = M.μ ⟨N - (k + 1), by omega⟩ p := by
      simp only [hμs]; congr 1
    have hsucc : (fun j : Fin k => μs j.succ) =
        fun j : Fin k => M.μ ⟨N - k + j, by have := j.2; omega⟩ p := by
      funext j; simp only [hμs]; congr 1; exact Fin.ext (by simp; omega)
    rw [hsucc] at h1 h2
    rw [h1, ← integral_const_mul, ← hμ0]
    set ρ : Measure (Fin k → ℝ) := Measure.pi (fun j : Fin k => M.μ ⟨N - k + j, by have := j.2; omega⟩ p) with hρ
    have hρnn : ∀ᵐ s ∂ρ, ∀ j, 0 ≤ s j := ae_nonneg_pi _ (fun j => M.nonneg _ _)
    have hρint := integrable_min_pi (fun j : Fin k => M.μ ⟨N - k + j, by have := j.2; omega⟩ p)
      (fun j => M.nonneg _ _)
    have hI0 : ∀ x0 : ℝ, 0 ≤ x0 → 0 ≤ ∫ s, min (x0 + ∑ j, s j) C ∂ρ := by
      intro x0 hx0
      refine integral_nonneg_of_ae ?_
      filter_upwards [hρnn] with s hs
      have : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ => hs j
      show (0:ℝ) ≤ _
      exact le_min (by linarith) hC
    have hI : ∀ x0 : ℝ, 0 ≤ x0 → ∫ s, min (x0 + ∑ j, s j) C ∂ρ =
        min x0 C + ∫ s, min (∑ j, s j) (C - min x0 C) ∂ρ := by
      intro x0 hx0
      have hC' : 0 ≤ C - min x0 C := sub_nonneg.2 (min_le_right _ _)
      have : ∫ s, min (x0 + ∑ j, s j) C ∂ρ = ∫ s, (min x0 C + min (∑ j, s j) (C - min x0 C)) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hρnn] with s hs
        exact min_split x0 _ C hx0 (Finset.sum_nonneg fun j _ => hs j) hC
      rw [this, integral_add (integrable_const _) (hρint _ hC')]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl
    have hnn0 : ∀ᵐ x0 ∂(M.μ ⟨N - (k + 1), by omega⟩ p), 0 ≤ x0 := M.nonneg _ _
    rw [ofReal_integral_eq_lintegral_ofReal (h2.const_mul p) ?_]
    · refine lintegral_mono_ae ?_
      filter_upwards [hnn0] with x0 hx0
      have hC' : 0 ≤ C - min x0 C := sub_nonneg.2 (min_le_right _ _)
      have ih' := ih (Nat.le_of_succ_le hk) (C - min x0 C) hC'
      have hJ : 0 ≤ ∫ s, min (∑ j, s j) (C - min x0 C) ∂ρ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hρnn] with s hs
        show (0:ℝ) ≤ _
        exact le_min (Finset.sum_nonneg fun j _ => hs j) hC'
      rw [hI x0 hx0, mul_add, ENNReal.ofReal_add (mul_nonneg hp (le_min hx0 hC)) (mul_nonneg hp hJ)]
      gcongr
    · filter_upwards [hnn0] with x0 hx0
      exact mul_nonneg hp (hI0 x0 hx0)



lemma telescope (y : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i) (C : ℝ) (hC : 0 ≤ C) : ∀ m : ℕ,
    ∑ n ∈ Finset.range m, (y n - max (y n - max (C - ∑ i ∈ Finset.range n, y i) 0) 0)
      = min (∑ i ∈ Finset.range m, y i) C := by
  intro m
  induction m with
  | zero => simp [min_eq_left hC]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range m, y i := Finset.sum_nonneg fun i _ => hy i
    have ha := hy m
    set S := ∑ i ∈ Finset.range m, y i
    set a := y m
    simp only [min_def, max_def]
    split_ifs <;> linarith

lemma cumBefore_eq {N : ℕ} (x : Fin N → ℝ) (n : Fin N) :
    cumDemandBefore x n =
      ∑ i ∈ Finset.range n, (fun j : ℕ => if h : j < N then x ⟨j, h⟩ else 0) i := by
  unfold cumDemandBefore
  rw [Finset.sum_filter]
  set y : ℕ → ℝ := fun j : ℕ => if h : j < N then x ⟨j, h⟩ else 0 with hy
  have h1 : ∀ i : Fin N, (if i < n then x i else 0) = (fun j : ℕ => if j < n.1 then y j else 0) i.1 := by
    intro i
    simp only [hy, dif_pos i.2, Fin.lt_def]
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < n.1 then y j else 0) N]
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨lt_trans h n.2, h⟩

lemma heur_eq {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (C : ℝ) (hC : 0 ≤ C) :
    ∑ n, (x n - max (x n - max (C - cumDemandBefore x n) 0) 0) = min (∑ i, x i) C := by
  set y : ℕ → ℝ := fun j : ℕ => if h : j < N then x ⟨j, h⟩ else 0 with hy
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i; simp only [hy]; split_ifs
    · exact hx _
    · exact le_rfl
  have := telescope y hy0 C hC N
  have e1 : ∀ n : Fin N, (x n - max (x n - max (C - cumDemandBefore x n) 0) 0) =
      (fun n : ℕ => y n - max (y n - max (C - ∑ i ∈ Finset.range n, y i) 0) 0) n.1 := by
    intro n
    simp only [hy, dif_pos n.2, ← cumBefore_eq]
  rw [Finset.sum_congr rfl (fun n _ => e1 n),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => y n - max (y n - max (C - ∑ i ∈ Finset.range n, y i) 0) 0) N,
    this]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range y N]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hy, dif_pos i.2]


lemma heur_const {N : ℕ} (M : PricingModel N) (C : ℝ) (hC : 0 ≤ C) (p : ℝ) :
    heuristicRevenue M C (fun _ => p) =
      p * ∫ x, min (∑ i, x i) C ∂Measure.pi (fun i : Fin N => M.μ i p) := by
  unfold heuristicRevenue heuristicLaw
  simp only
  set ρ : Measure (Fin N → ℝ) := Measure.pi (fun i : Fin N => M.μ i p) with hρ
  have hnn : ∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i := ae_nonneg_pi _ (fun i => M.nonneg i p)
  have hint : ∀ n : Fin N, Integrable
      (fun x : Fin N → ℝ => x n - max (x n - max (C - cumDemandBefore x n) 0) 0) ρ := by
    intro n
    refine Integrable.of_bound (C := C) ?_ ?_
    · exact Continuous.aestronglyMeasurable (by unfold cumDemandBefore; fun_prop)
    · filter_upwards [hnn] with x hx
      have hD : 0 ≤ cumDemandBefore x n := Finset.sum_nonneg fun i _ => hx i
      have hxn := hx n
      have : 0 ≤ x n - max (x n - max (C - cumDemandBefore x n) 0) 0 ∧
          x n - max (x n - max (C - cumDemandBefore x n) 0) 0 ≤ C := by
        simp only [max_def]
        split_ifs <;> constructor <;> linarith
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
  rw [← Finset.mul_sum, ← integral_finset_sum _ (fun n _ => hint n)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  exact heur_eq x hx C hC


lemma cumDemand_last {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    cumDemand x ⟨N - 1, by omega⟩ = ∑ i, x i := by
  unfold cumDemand
  have : Finset.univ.filter (fun i : Fin N => i ≤ (⟨N - 1, by omega⟩ : Fin N)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    have := i.2; omega
  rw [this]

lemma min_lower {N : ℕ} (M : PricingModel N) (p : ℝ)
    (hL2 : ∀ n, MemLp (fun x : ℝ => x) 2 (M.μ n p)) (C : ℝ) 
    (hCm : ∑ n, meanDemand M n p ≤ C) :
    ∑ n, meanDemand M n p - Real.sqrt (variance (fun x : Fin N → ℝ => ∑ i, x i)
      (Measure.pi (fun i : Fin N => M.μ i p))) / 2 ≤
      ∫ x, min (∑ i, x i) C ∂Measure.pi (fun i : Fin N => M.μ i p) := by
  set ρ : Measure (Fin N → ℝ) := Measure.pi (fun i : Fin N => M.μ i p) with hρ
  have hcoord : ∀ i : Fin N, MemLp (fun x : Fin N → ℝ => x i) 2 ρ := by
    intro i
    have hmp := (measurePreserving_eval (fun i : Fin N => M.μ i p) i).map_eq
    have h1 : MemLp (fun x : ℝ => x) 2 (Measure.map (fun x : Fin N → ℝ => x i) ρ) := by
      rw [hρ, hmp]; exact hL2 i
    exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).1 h1
  have hD : MemLp (fun x : Fin N → ℝ => ∑ i, x i) 2 ρ := by
    exact memLp_finset_sum (Finset.univ : Finset (Fin N)) (fun i _ => hcoord i)
  have hDi : Integrable (fun x : Fin N → ℝ => ∑ i, x i) ρ := hD.integrable (by norm_num)
  have hm : ∫ x, ∑ i, x i ∂ρ = ∑ n, meanDemand M n p := by
    rw [integral_finset_sum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold meanDemand
    exact integral_eval (μ := fun i : Fin N => M.μ i p) (i := i)
  set m := ∑ n, meanDemand M n p with hmdef
  have hY : MemLp (fun x : Fin N → ℝ => |(∑ i, x i) - m|) 2 ρ := by
    have := (hD.sub (memLp_const m)).norm
    simpa [Real.norm_eq_abs] using this
  have hYi : Integrable (fun x : Fin N → ℝ => |(∑ i, x i) - m|) ρ := hY.integrable (by norm_num)
  have hvar : variance (fun x : Fin N → ℝ => ∑ i, x i) ρ = ∫ x, ((∑ i, x i) - m) ^ 2 ∂ρ := by
    rw [variance_eq_integral hD.aemeasurable, hm]
  have hv2 := variance_nonneg (fun x : Fin N → ℝ => |(∑ i, x i) - m|) ρ
  rw [variance_eq_sub hY] at hv2
  have e1 : ∫ x, (fun x : Fin N → ℝ => |(∑ i, x i) - m|) x ^ 2 ∂ρ = ∫ x, ((∑ i, x i) - m) ^ 2 ∂ρ := by
    simp only [sq_abs]
  have e2 : (∫ x, |(∑ i, x i) - m| ∂ρ) ^ 2 ≤ variance (fun x : Fin N → ℝ => ∑ i, x i) ρ := by
    rw [hvar, ← e1]
    simpa [Pi.pow_apply] using (sub_nonneg.1 hv2)
  have e3 : ∫ x, |(∑ i, x i) - m| ∂ρ ≤ Real.sqrt (variance (fun x : Fin N → ℝ => ∑ i, x i) ρ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt e2)
  have hmin_i : Integrable (fun x : Fin N → ℝ => min (∑ i, x i) C) ρ :=
    hDi.inf (integrable_const C)
  have hlow : ∫ x, ((∑ i, x i) + m - |(∑ i, x i) - m|) / 2 ∂ρ ≤ ∫ x, min (∑ i, x i) C ∂ρ := by
    have hA : Integrable (fun x : Fin N → ℝ => (∑ i, x i) + m) ρ := hDi.add (integrable_const m)
    refine integral_mono ((hA.sub hYi).div_const 2) hmin_i ?_
    intro x
    beta_reduce
    rcases le_total (∑ i, x i) m with h | h
    · rw [abs_of_nonpos (by linarith)]
      exact le_min (by linarith) (by linarith)
    · rw [abs_of_nonneg (by linarith)]
      exact le_min (by linarith) (by linarith)
  have hcalc : ∫ x, ((∑ i, x i) + m - |(∑ i, x i) - m|) / 2 ∂ρ = (m + m - ∫ x, |(∑ i, x i) - m| ∂ρ) / 2 := by
    have hA : Integrable (fun x : Fin N → ℝ => (∑ i, x i) + m) ρ := hDi.add (integrable_const m)
    rw [integral_div, integral_sub hA hYi, integral_add hDi (integrable_const m), hm]
    simp
  linarith



lemma exists_const {N : ℕ} (M : PricingModel N) (hN : 0 < N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (meanDemand M n))
    (C₀ : ℝ) (T : Fin N → ℝ) (hT : ∀ n, 0 < T n) (lam : ℝ → ℝ)
    (hhom : ∀ n, ∀ p : ℝ, 0 ≤ p → meanDemand M n p = T n * lam p)
    (pdet : Fin N → ℝ) (hopt : IsDetOptimal M C₀ pdet) :
    ∃ pbar : ℝ, IsDetOptimal M C₀ (fun _ => pbar) ∧ detObjective M pdet ≤ detObjective M (fun _ => pbar) := by
  set n0 : Fin N := ⟨0, hN⟩
  have hp0 : ∀ n, 0 ≤ pdet n := hopt.1.1
  have hST : 0 < ∑ n, T n := Finset.sum_pos (fun n _ => hT n) ⟨n0, Finset.mem_univ _⟩
  set ST := ∑ n, T n with hSTdef
  set w : Fin N → ℝ := fun n => T n / ST with hw
  have hw0 : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w n := fun n _ => (div_pos (hT n) hST).le
  have hw1 : ∑ n, w n = 1 := by
    simp only [hw, ← Finset.sum_div]; exact div_self hST.ne'
  have hlamC : ConvexOn ℝ (Set.Ici 0) lam := by
    have := ((hconv n0).smul (inv_nonneg.2 (hT n0).le)).congr (g := lam) (fun p hp => by
      simp only [Pi.smul_apply, smul_eq_mul, hhom n0 p hp]
      field_simp [(hT n0).ne'])
    exact this
  have hgC : ConcaveOn ℝ (Set.Ici 0) (fun p => p * lam p) := by
    have := ((hconc n0).smul (inv_nonneg.2 (hT n0).le)).congr (g := fun p => p * lam p) (fun p hp => by
      simp only [Pi.smul_apply, smul_eq_mul, hhom n0 p hp]
      field_simp [(hT n0).ne'])
    exact this
  set pbar : ℝ := ∑ n, w n * pdet n with hpbar
  have hpbar0 : 0 ≤ pbar := Finset.sum_nonneg fun n hn => mul_nonneg (hw0 n hn) (hp0 n)
  have hJ1 : lam pbar ≤ ∑ n, w n * lam (pdet n) :=
    hlamC.map_sum_le hw0 hw1 (fun n _ => hp0 n)
  have hJ2 : ∑ n, w n * (pdet n * lam (pdet n)) ≤ pbar * lam pbar :=
    hgC.le_map_sum hw0 hw1 (fun n _ => hp0 n)
  have hfeas : ∑ n, meanDemand M n pbar ≤ ∑ n, meanDemand M n (pdet n) := by
    have e1 : ∑ n, meanDemand M n pbar = ST * lam pbar := by
      simp only [hhom _ _ hpbar0, ← Finset.sum_mul]
      rfl
    have e2 : ∑ n, meanDemand M n (pdet n) = ST * ∑ n, w n * lam (pdet n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hhom _ _ (hp0 n)]
      simp only [hw]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hJ1 hST.le
  have hobj : detObjective M pdet ≤ detObjective M (fun _ => pbar) := by
    have e1 : detObjective M (fun _ => pbar) = ST * (pbar * lam pbar) := by
      unfold detObjective
      simp only [hhom _ _ hpbar0, hSTdef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    have e2 : detObjective M pdet = ST * ∑ n, w n * (pdet n * lam (pdet n)) := by
      unfold detObjective
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hhom _ _ (hp0 n)]
      simp only [hw]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hJ2 hST.le
  refine ⟨pbar, ⟨⟨fun _ => hpbar0, hfeas.trans hopt.1.2⟩, fun q hq => ?_⟩, hobj⟩
  exact (hopt.2 q hq).trans hobj


lemma cum_facts {N : ℕ} (M : PricingModel N) (hN : 0 < N) (p : ℝ) :
    cumMean M (fun _ => p) ⟨N - 1, by omega⟩ = ∑ n, meanDemand M n p ∧
    cumVariance M (fun _ => p) ⟨N - 1, by omega⟩ =
      variance (fun x : Fin N → ℝ => ∑ i, x i) (Measure.pi (fun i : Fin N => M.μ i p)) := by
  constructor
  · unfold cumMean heuristicLaw
    simp only [cumDemand_last hN]
    rw [integral_finset_sum _ (fun i _ => integrable_eval (μ := fun i : Fin N => M.μ i p) (i := i) (M.integrable i p))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold meanDemand
    exact integral_eval (μ := fun i : Fin N => M.μ i p) (i := i)
  · unfold cumVariance heuristicLaw
    simp only [cumDemand_last hN]

lemma ratio_bound {N : ℕ} (M : PricingModel N) (hN : 0 < N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (meanDemand M n))
    (C₀ : ℝ) (hslater : ∃ pinf : ℝ, 0 ≤ pinf ∧ ∑ n, meanDemand M n pinf < C₀)
    (hL2 : ∀ n, ∀ p : ℝ, 0 ≤ p → MemLp (fun x : ℝ => x) 2 (M.μ n p))
    (pdet : Fin N → ℝ) (hopt : IsDetOptimal M C₀ pdet)
    (hVdet : 0 < detObjective M pdet) (pbar : ℝ) (hb : IsDetOptimal M C₀ (fun _ => pbar)) :
    1 ≥ heuristicRevenue M C₀ (fun _ => pbar) / (optValue M C₀).toReal ∧
        heuristicRevenue M C₀ (fun _ => pbar) / (optValue M C₀).toReal ≥
          1 - cumCV M (fun _ => pbar) ⟨N - 1, by omega⟩ / 2 := by
  have hm0 : ∀ n p, 0 ≤ meanDemand M n p := fun n p =>
    integral_nonneg_of_ae (M.nonneg n p)
  obtain ⟨pinf, hpinf, hs⟩ := hslater
  have hC0 : 0 ≤ C₀ := by
    have : 0 ≤ ∑ n, meanDemand M n pinf := Finset.sum_nonneg fun n _ => hm0 n pinf
    linarith
  have hp0 : 0 ≤ pbar := hb.1.1 ⟨0, hN⟩
  set m := ∑ n, meanDemand M n pbar with hm
  have hmC : m ≤ C₀ := hb.1.2
  set V := detObjective M (fun _ => pbar) with hV
  have hVe : V = pbar * m := by
    simp only [hV, detObjective, hm, Finset.mul_sum]
  have hVpos : 0 < V := lt_of_lt_of_le hVdet (hb.2 pdet hopt.1)
  have hpos : 0 < pbar := by
    rcases hp0.eq_or_lt with h | h
    · rw [hVe, ← h] at hVpos; simp at hVpos
    · exact h
  have hmpos : 0 < m := by
    by_contra h; push Not at h
    have : pbar * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 h
    linarith
  -- optValue <= V
  have hdv : detValue M C₀ = ((V : ℝ) : EReal) := by
    refine le_antisymm (iSup_le fun q => ?_) ?_
    · exact EReal.coe_le_coe_iff.2 (hb.2 q.1 q.2)
    · exact le_iSup (fun q : {q : Fin N → ℝ // DetFeasible M C₀ q} =>
        ((detObjective M q.1 : ℝ) : EReal)) ⟨_, hb.1⟩
  have hov := main M hconc hconv C₀ ⟨pinf, hpinf, hs⟩
  rw [hdv] at hov
  have hotop : optValue M C₀ ≠ ⊤ := by
    intro h; rw [h] at hov; simp at hov
  have hO : (optValue M C₀).toReal ≤ V := by
    rw [← EReal.coe_ennreal_toReal hotop] at hov
    exact EReal.coe_le_coe_iff.1 hov
  have hO0 : 0 ≤ (optValue M C₀).toReal := ENNReal.toReal_nonneg
  -- heuristic revenue
  set J := ∫ x, min (∑ i, x i) C₀ ∂Measure.pi (fun i : Fin N => M.μ i pbar) with hJ
  have hheur : heuristicRevenue M C₀ (fun _ => pbar) = pbar * J := heur_const M C₀ hC0 pbar
  have hJ0 : 0 ≤ J := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_pi (fun i : Fin N => M.μ i pbar) (fun i => M.nonneg i pbar)] with x hx
    show (0:ℝ) ≤ _
    exact le_min (Finset.sum_nonneg fun i _ => hx i) hC0
  have hH0 : 0 ≤ pbar * J := mul_nonneg hp0 hJ0
  have hdp : pbar * J ≤ (optValue M C₀).toReal := by
    have := dp_const M pbar hp0 N le_rfl C₀ hC0
    have e : (fun i : Fin N => M.μ ⟨N - N + i, by have := i.2; omega⟩ pbar) = fun i => M.μ i pbar := by
      funext i; congr 1; exact Fin.ext (by simp)
    rw [e] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hotop).1 this
  obtain ⟨hmean, hvar⟩ := cum_facts M hN pbar
  have hML := min_lower M pbar (fun n => hL2 n pbar hp0) C₀ hmC
  set s := Real.sqrt (variance (fun x : Fin N → ℝ => ∑ i, x i) (Measure.pi (fun i : Fin N => M.μ i pbar))) with hs'
  have hcv : cumCV M (fun _ => pbar) ⟨N - 1, by omega⟩ = s / m := by
    unfold cumCV
    rw [hmean, hvar]
  have hlow : pbar * (m - s / 2) ≤ pbar * J := mul_le_mul_of_nonneg_left (by linarith) hp0
  rw [hcv, hheur]
  rcases hO0.eq_or_lt with h0 | hOpos
  · have hH : pbar * J = 0 := le_antisymm (h0 ▸ hdp) hH0
    rw [← h0, div_zero]
    refine ⟨by norm_num, ?_⟩
    have h1 : m - s / 2 ≤ 0 := by
      by_contra h; push Not at h
      have := mul_pos hpos h
      linarith
    have : 1 ≤ s / m / 2 + 0 := by
      rw [add_zero, div_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  · refine ⟨?_, ?_⟩
    · exact (div_le_one hOpos).2 hdp
    · have h1 : pbar * J / V ≤ pbar * J / (optValue M C₀).toReal :=
        div_le_div_of_nonneg_left hH0 hOpos hO
      have h2 : 1 - s / m / 2 ≤ pbar * J / V := by
        rw [hVe, le_div_iff₀ (by positivity)]
        have : (1 - s / m / 2) * (pbar * m) = pbar * (m - s / 2) := by
          field_simp
        rw [this]; exact hlow
      linarith

theorem main2 {N : ℕ} (M : PricingModel N) (hN : 0 < N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (meanDemand M n))
    (C₀ : ℝ) (hslater : ∃ pinf : ℝ, 0 ≤ pinf ∧ ∑ n, meanDemand M n pinf < C₀)
    (T : Fin N → ℝ) (hT : ∀ n, 0 < T n) (lam : ℝ → ℝ)
    (hhom : ∀ n, ∀ p : ℝ, 0 ≤ p → meanDemand M n p = T n * lam p)
    (hL2 : ∀ n, ∀ p : ℝ, 0 ≤ p → MemLp (fun x : ℝ => x) 2 (M.μ n p))
    (pdet : Fin N → ℝ) (hopt : IsDetOptimal M C₀ pdet)
    (hVdet : 0 < detObjective M pdet) :
    (∃ pbar : ℝ, IsDetOptimal M C₀ (fun _ => pbar)) ∧
      ∀ pbar : ℝ, IsDetOptimal M C₀ (fun _ => pbar) →
        1 ≥ heuristicRevenue M C₀ (fun _ => pbar) / (optValue M C₀).toReal ∧
        heuristicRevenue M C₀ (fun _ => pbar) / (optValue M C₀).toReal ≥
          1 - cumCV M (fun _ => pbar) ⟨N - 1, by omega⟩ / 2 := by
  refine ⟨?_, fun pbar hb => ratio_bound M hN hconc hconv C₀ hslater hL2 pdet hopt hVdet pbar hb⟩
  obtain ⟨pbar, h, _⟩ := exists_const M hN hconc hconv C₀ T hT lam hhom pdet hopt
  exact ⟨pbar, h⟩

end PricingRM.DetHeuristic

theorem solution {N : ℕ} (M : PricingRM.DetHeuristic.PricingModel N) (hN : 0 < N)
    (hconc : ∀ n, ConcaveOn ℝ (Set.Ici 0) (fun p => p * PricingRM.DetHeuristic.meanDemand M n p))
    (hconv : ∀ n, ConvexOn ℝ (Set.Ici 0) (PricingRM.DetHeuristic.meanDemand M n))
    (C₀ : ℝ) (hslater : ∃ pinf : ℝ, 0 ≤ pinf ∧ ∑ n, PricingRM.DetHeuristic.meanDemand M n pinf < C₀)
    (T : Fin N → ℝ) (hT : ∀ n, 0 < T n) (lam : ℝ → ℝ)
    (hhom : ∀ n, ∀ p : ℝ, 0 ≤ p → PricingRM.DetHeuristic.meanDemand M n p = T n * lam p)
    (hL2 : ∀ n, ∀ p : ℝ, 0 ≤ p → MemLp (fun x : ℝ => x) 2 (M.μ n p))
    (pdet : Fin N → ℝ) (hopt : PricingRM.DetHeuristic.IsDetOptimal M C₀ pdet)
    (hVdet : 0 < PricingRM.DetHeuristic.detObjective M pdet) :
    (∃ pbar : ℝ, PricingRM.DetHeuristic.IsDetOptimal M C₀ (fun _ => pbar)) ∧
      ∀ pbar : ℝ, PricingRM.DetHeuristic.IsDetOptimal M C₀ (fun _ => pbar) →
        1 ≥ PricingRM.DetHeuristic.heuristicRevenue M C₀ (fun _ => pbar) /
            (PricingRM.DetHeuristic.optValue M C₀).toReal ∧
        PricingRM.DetHeuristic.heuristicRevenue M C₀ (fun _ => pbar) /
            (PricingRM.DetHeuristic.optValue M C₀).toReal ≥
          1 - PricingRM.DetHeuristic.cumCV M (fun _ => pbar) ⟨N - 1, by omega⟩ / 2 :=
  PricingRM.DetHeuristic.main2 M hN hconc hconv C₀ hslater T hT lam hhom hL2 pdet hopt hVdet
