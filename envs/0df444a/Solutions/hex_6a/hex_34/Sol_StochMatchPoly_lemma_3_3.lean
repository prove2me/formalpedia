-- Prove2me | solution 1 for StochMatchPoly.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:25:12.080444+00:00
-- url     : https://prove2.me/submissions/9964aeb3-cdaa-452b-ae06-1f2463047dae

import Mathlib
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover
import Definitions.hex_2c.hex_8f.Def_StochMatchPoly_IsRandMatching
import Theorems.hex_9c.hex_d7.Thm_StochMatchPoly_eq_12
import Theorems.hex_df.hex_18.Thm_StochMatchPoly_eq_14

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

noncomputable def unif : Measure ℝ := (2 : ENNReal)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : NullSingletonClass unif := by
  constructor
  intro x
  rw [unif, Measure.smul_apply, measure_singleton, smul_zero]

lemma xiLaw_eq : xiLaw V = Measure.pi fun _ : V => unif := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [xiLaw, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [unif, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

instance : IsProbabilityMeasure (xiLaw V) := by
  rw [xiLaw_eq]; infer_instance

lemma meas_coverScore (θ : V → ℝ) (L : Finset (Sym2 V)) :
    Measurable (fun ξ : V → ℝ => coverScore (θ + ξ) L) := by
  unfold coverScore
  apply Finset.measurable_sum
  intro v _
  simp only [Pi.add_apply]
  exact measurable_const.add (measurable_pi_apply v)

lemma edgeWeight_nonneg (q : Sym2 V → ℝ) (E S : Finset (Sym2 V))
    (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1) : 0 ≤ edgeWeight q E S := by
  unfold edgeWeight
  refine Finset.prod_nonneg fun e he => ?_
  split_ifs
  · exact (hq e he).1
  · linarith [(hq e he).2]

lemma sum_edgeWeight (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) :
    ∑ S ∈ E.powerset, edgeWeight q E S = 1 := by
  have h : ∏ e ∈ E, (q e + (1 - q e)) = 1 := Finset.prod_eq_one fun e _ => by ring
  rw [Finset.prod_add] at h
  rw [← h]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  unfold edgeWeight
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  congr 2
  ext e
  simp

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

lemma ae_cube : ∀ᵐ ξ ∂(xiLaw V), ∀ v : V, ξ v ∈ Set.Icc (-1:ℝ) 1 := by
  rw [ae_all_iff]
  intro v
  rw [xiLaw_eq]
  have h1 : ∀ᵐ t ∂unif, t ∈ Set.Icc (-1:ℝ) 1 := by
    unfold unif
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  exact (measurePreserving_eval (fun _ : V => unif) v).quasiMeasurePreserving.ae h1

lemma matchings_ne (S : Finset (Sym2 V)) : (S.powerset.filter IsMatchingSet).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp [IsMatchingSet]⟩⟩

lemma le_optScore (S : Finset (Sym2 V)) (w : V → ℝ) (L : Finset (Sym2 V)) (hL : L ⊆ S)
    (mL : IsMatchingSet L) : coverScore w L ≤ optScore S w :=
  Finset.le_sup' (coverScore w) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL, mL⟩)

lemma exists_optScore (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∃ M ⊆ S, IsMatchingSet M ∧ coverScore w M = optScore S w ∧
      ∀ L ⊆ S, IsMatchingSet L → coverScore w L ≤ coverScore w M := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup' (matchings_ne S) (coverScore w)
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  have h' : coverScore w M = optScore S w := h.symm
  exact ⟨M, hM.1, hM.2, h', fun L hL mL => h' ▸ le_optScore S w L hL mL⟩

lemma meas_optScore (S : Finset (Sym2 V)) (θ : V → ℝ) :
    Measurable (fun ξ : V → ℝ => optScore S (θ + ξ)) := by
  have e : (fun ξ : V → ℝ => optScore S (θ + ξ)) =
      (S.powerset.filter IsMatchingSet).sup' (matchings_ne S)
        (fun L ξ => coverScore (θ + ξ) L) := by
    funext ξ
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact Finset.measurable_sup' _ fun L _ => meas_coverScore θ L

lemma abs_coverScore_le (θ ξ : V → ℝ) (h : ∀ v, ξ v ∈ Set.Icc (-1:ℝ) 1) (L : Finset (Sym2 V)) :
    |coverScore (θ + ξ) L| ≤ ∑ v, (|θ v| + 1) := by
  unfold coverScore
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun v => by positivity)
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  exact abs_le.2 (h v)

lemma int_coverScore (θ : V → ℝ) (L : Finset (Sym2 V)) :
    Integrable (fun ξ : V → ℝ => coverScore (θ + ξ) L) (xiLaw V) := by
  refine Integrable.of_bound (meas_coverScore θ L).aestronglyMeasurable (∑ v, (|θ v| + 1)) ?_
  filter_upwards [ae_cube (V := V)] with ξ hξ
  exact abs_coverScore_le θ ξ hξ L

lemma int_optScore (S : Finset (Sym2 V)) (θ : V → ℝ) :
    Integrable (fun ξ : V → ℝ => optScore S (θ + ξ)) (xiLaw V) := by
  refine Integrable.of_bound (meas_optScore S θ).aestronglyMeasurable (∑ v, (|θ v| + 1)) ?_
  filter_upwards [ae_cube (V := V)] with ξ hξ
  obtain ⟨M, _, _, h, _⟩ := exists_optScore S (θ + ξ)
  rw [← h]
  exact abs_coverScore_le θ ξ hξ M

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.L33

open StochMatchPoly Dev.Com

variable {V : Type*} [Fintype V]

lemma int_xi (v : V) : ∫ ξ : V → ℝ, ξ v ∂(xiLaw V) = 0 := by
  rw [xiLaw_eq]
  have h := measurePreserving_eval (fun _ : V => unif) v
  have e : ∫ ξ : V → ℝ, ξ v ∂(Measure.pi fun _ : V => unif) = ∫ t, t ∂unif := by
    conv_rhs => rw [← h.map_eq]
    rw [integral_map h.measurable.aemeasurable (by exact measurable_id.aestronglyMeasurable)]
  rw [e, unif, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

lemma int_coord (v : V) : Integrable (fun ξ : V → ℝ => ξ v) (xiLaw V) := by
  refine Integrable.of_bound (measurable_pi_apply v).aestronglyMeasurable 1 ?_
  filter_upwards [ae_cube (V := V)] with ξ hξ
  exact abs_le.2 (hξ v)

lemma int_score (θ : V → ℝ) (M : Finset (Sym2 V)) :
    ∫ ξ, coverScore (θ + ξ) M ∂(xiLaw V) = ∑ u, θ u * coverInd M u := by
  unfold coverScore
  rw [integral_finsetSum]
  · have : ∀ u : V, ∫ ξ : V → ℝ, (θ + ξ) u ∂(xiLaw V) = θ u := by
      intro u
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (int_coord u), int_xi]
      simp
    simp only [this, coverInd, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · intro u _
    simp only [Pi.add_apply]
    exact (integrable_const _).add (int_coord u)

lemma psi_nonneg (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)
    (π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) (hπ : IsRandMatching E π)
    (θ : V → ℝ) : 0 ≤ Ψ q E (marg q E π) θ := by
  unfold Ψ Fθ pertExpect
  have e : ∑ u, θ u * marg q E π u =
      ∑ S ∈ E.powerset, edgeWeight q E S * ∑ M ∈ S.powerset, π S M * ∑ u, θ u * coverInd M u := by
    unfold marg jointExpect
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [e, sub_nonneg]
  refine Finset.sum_le_sum fun S hS => ?_
  refine mul_le_mul_of_nonneg_left ?_ (edgeWeight_nonneg q E S hq)
  rw [Finset.mem_powerset] at hS
  obtain ⟨h0, h1, h2⟩ := hπ S hS
  calc ∑ M ∈ S.powerset, π S M * ∑ u, θ u * coverInd M u
      ≤ ∑ M ∈ S.powerset, π S M * ∫ ξ, optScore S (θ + ξ) ∂(xiLaw V) := by
        refine Finset.sum_le_sum fun M _ => ?_
        by_cases hM : π S M = 0
        · simp [hM]
        refine mul_le_mul_of_nonneg_left ?_ (h0 M)
        rw [← int_score]
        exact integral_mono (int_coverScore θ M) (int_optScore S θ) fun ξ =>
          le_optScore S _ M (h2 M hM).1 (h2 M hM).2
    _ = ∫ ξ, optScore S (θ + ξ) ∂(xiLaw V) := by rw [← Finset.sum_mul, h1, one_mul]

lemma psi_zero (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)
    (s : V → ℝ) : Ψ q E s 0 ≤ Fintype.card V := by
  unfold Ψ Fθ pertExpect
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have : ∀ S : Finset (Sym2 V), ∫ ξ, optScore S (0 + ξ) ∂(xiLaw V) ≤ Fintype.card V := by
    intro S
    have : ∫ ξ, optScore S (0 + ξ) ∂(xiLaw V) ≤ ∫ _ξ : V → ℝ, (Fintype.card V : ℝ) ∂(xiLaw V) := by
      refine integral_mono_ae (int_optScore S 0) (integrable_const _) ?_
      filter_upwards [ae_cube (V := V)] with ξ hξ
      obtain ⟨M, _, _, h, _⟩ := exists_optScore S (0 + ξ)
      rw [← h]
      unfold coverScore
      rw [zero_add]
      refine (Finset.sum_le_card_nsmul (covered M) ξ 1 fun v _ => (hξ v).2).trans ?_
      rw [nsmul_one]
      exact_mod_cast Finset.card_le_univ _
    simpa using this
  refine (Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (this S) (edgeWeight_nonneg q E S hq)).trans ?_
  rw [← Finset.sum_mul, sum_edgeWeight, one_mul]

end StochMatchPoly.Dev.L33

namespace StochMatchPoly

theorem chk_lemma_3_3 {V : Type*} [Fintype V] (G : SimpleGraph V) (q : Sym2 V → ℝ)
    (hq : ∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1)
    (π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) (hπ : IsRandMatching G.edgeFinset π)
    (s : V → ℝ) (hs : s = marg q G.edgeFinset π) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (θ : ℕ → V → ℝ) (h0 : θ 0 = 0)
    (hstep : ∀ k,
      ((∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) →
        ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v| ∧
          θ (k + 1) = Function.update (θ k) v (θ k v + (s v - mθ q G.edgeFinset (θ k) v))) ∧
      ((¬ ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) → θ (k + 1) = θ k)) :
    ∃ K : ℕ, K ≤ ⌈2 * (Fintype.card V : ℝ) / ρ ^ 2⌉₊ ∧
      (∀ k < K, ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) ∧
      (∀ v, |mθ q G.edgeFinset (θ K) v - s v| ≤ ρ) ∧
      ∀ v, |θ K v| ≤ 2 * (Fintype.card V : ℝ) / ρ := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  -- one update: the potential drops by half the squared step
  have step : ∀ k, (∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) →
      ∃ h : ℝ, ρ < |h| ∧
        h ^ 2 / 2 ≤ Ψ q G.edgeFinset s (θ k) - Ψ q G.edgeFinset s (θ (k + 1)) ∧
        ∀ u, |θ (k + 1) u - θ k u| ≤ |h| := by
    intro k hk
    obtain ⟨v, hv, hupd⟩ := (hstep k).1 hk
    set h := s v - mθ q G.edgeFinset (θ k) v with hh
    refine ⟨h, hv, ?_, ?_⟩
    · have a := eq_14 G q hq s (θ k) v h
      have b := eq_12 G q hq (θ k) v h
      rw [← hupd] at a b
      set d := mθ q G.edgeFinset (θ (k + 1)) v - mθ q G.edgeFinset (θ k) v with hd
      have e : mθ q G.edgeFinset (θ (k + 1)) v - s v = d - h := by rw [hd, hh]; ring
      rw [e] at a
      have c : h * d ≤ |h| * (|h| / 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
      have c' : |h| * (|h| / 2) = h ^ 2 / 2 := by rw [← sq_abs h]; ring
      nlinarith
    · intro u
      rw [hupd]
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
  have tele : ∀ N, (∀ k < N, ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) →
      (N : ℝ) * (ρ ^ 2 / 2) ≤ Ψ q G.edgeFinset s (θ 0) - Ψ q G.edgeFinset s (θ N) ∧
      ∀ u, |θ N u| ≤ 2 * (Ψ q G.edgeFinset s (θ 0) - Ψ q G.edgeFinset s (θ N)) / ρ := by
    intro N
    induction N with
    | zero =>
      intro _
      simp [h0]
    | succ N ih =>
      intro hN
      obtain ⟨i1, i2⟩ := ih fun k hk => hN k (Nat.lt_succ_of_lt hk)
      obtain ⟨h, h1, h2, h3⟩ := step N (hN N (Nat.lt_succ_self N))
      have hsq : ρ ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs h]
        exact pow_le_pow_left₀ hρ0.le h1.le 2
      constructor
      · push_cast
        linarith
      · intro u
        have habs : |h| ≤ h ^ 2 / ρ := by
          rw [le_div_iff₀ hρ0, ← sq_abs h, sq]
          exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        have t : |θ (N + 1) u| ≤ |θ N u| + |h| := by
          have := abs_add_le (θ N u) (θ (N + 1) u - θ N u)
          rw [add_sub_cancel] at this
          linarith [h3 u]
        refine t.trans ?_
        refine (add_le_add (i2 u) habs).trans ?_
        rw [← add_div]
        gcongr
        linarith
  have pnn : ∀ θ' : V → ℝ, 0 ≤ Ψ q G.edgeFinset s θ' := by
    intro θ'
    rw [hs]
    exact Dev.L33.psi_nonneg q _ hq π hπ θ'
  have p0 : Ψ q G.edgeFinset s (θ 0) ≤ n := by
    rw [h0]; exact Dev.L33.psi_zero q _ hq s
  have bound : ∀ N, (∀ k < N, ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v|) →
      (N : ℝ) ≤ 2 * n / ρ ^ 2 := by
    intro N hN
    have := (tele N hN).1
    have := pnn (θ N)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ex : ∃ K, ¬ ∃ v, ρ < |s v - mθ q G.edgeFinset (θ K) v| := by
    by_contra hc
    push Not at hc
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * n / ρ ^ 2)
    exact absurd (bound N fun k _ => hc k) (not_le.2 hN)
  have before : ∀ k < Nat.find ex, ∃ v, ρ < |s v - mθ q G.edgeFinset (θ k) v| :=
    fun k hk => not_not.1 (Nat.find_min ex hk)
  refine ⟨Nat.find ex, ?_, before, ?_, ?_⟩
  · have := (bound _ before).trans (Nat.le_ceil _)
    exact_mod_cast this
  · intro v
    rw [abs_sub_comm]
    exact le_of_not_gt fun h => Nat.find_spec ex ⟨v, h⟩
  · intro v
    refine ((tele _ before).2 v).trans ?_
    have := pnn (θ (Nat.find ex))
    gcongr
    linarith

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_lemma_3_3 := @StochMatchPoly.chk_lemma_3_3
