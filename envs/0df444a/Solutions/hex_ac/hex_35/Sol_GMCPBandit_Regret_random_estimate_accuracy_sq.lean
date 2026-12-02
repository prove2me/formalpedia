-- Prove2me | solution 1 for GMCPBandit.Regret.random_estimate_accuracy_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:54.125303+00:00
-- url     : https://prove2.me/submissions/3fe9fccd-5820-491d-9fac-15e82ccc3910

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_1b.hex_cb.Thm_GMCPBandit_Regret_excess_loss_pointwise
import Theorems.hex_15.hex_f5.Thm_GMCPBandit_Regret_random_sample_uniform_deviation
import Theorems.hex_85.hex_21.Thm_GMCPBandit_Regret_estOn_excess_loss
import Theorems.hex_23.hex_c5.Thm_GMCPBandit_Regret_random_sample_size_chernoff
import Theorems.hex_49.hex_60.Thm_GMCPBandit_Regret_explore_mean_lower

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret


private lemma ra_harmonic (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

private lemma ra_msum {K : ℕ} (hK : 0 < K) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ t0 / K * (1 + Real.log T) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  calc ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ ∑ s ∈ Finset.Icc 1 T, t0 / K * (1 / (s : ℝ)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [div_le_iff₀ hKr]
        calc min 1 (t0 / s) ≤ t0 / s := min_le_right _ _
          _ = t0 / K * (1 / s) * K := by field_simp
    _ = t0 / K * ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ t0 / K * (1 + Real.log T) :=
        mul_le_mul_of_nonneg_left (ra_harmonic T) (by positivity)

private lemma ra_TC0 (C0 : ℝ) (K : ℕ) (hK : 2 ≤ K) (hC0 : 1 ≤ C0) (T : ℕ)
    (hT1 : (2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1 ≤ (T : ℝ)) : C0 ≤ (T : ℝ) + 1 := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)] at hT1
  have h1 : 4 * C0 ≤ 2 * C0 * K + 1 := by nlinarith
  have h16 : 16 * C0 ^ 2 ≤ (2 * C0 * K + 1) ^ 2 := by nlinarith
  have he9 : Real.exp 1 ^ 2 < 9 := by nlinarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h2 : 16 * C0 ^ 2 ≤ 9 * ((T : ℝ) + 1) := by nlinarith
  nlinarith

private lemma ra_L (T : ℕ) (heT : Real.exp 1 ≤ (T : ℝ)) : 1 ≤ Real.log ((T : ℝ) + 1) := by
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have := Real.log_le_log he0 (by linarith : Real.exp 1 ≤ (T : ℝ) + 1)
  rwa [Real.log_exp] at this

private lemma ra_m (C0 : ℝ) (hC0 : 0 < C0) (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (heT : Real.exp 1 ≤ (T : ℝ)) :
    ∑ s ∈ Finset.Icc 1 T, min 1 (2 * C0 * K / s) / K ≤ 4 * C0 * Real.log ((T : ℝ) + 1) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine (ra_msum (by omega) (2 * C0 * K) (by positivity) T).trans ?_
  have hL1 := ra_L T heT
  have hlogT : Real.log T ≤ Real.log ((T : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have : 2 * C0 * K / K = 2 * C0 := by field_simp
  rw [this]; nlinarith

private lemma ra_dot_le {d : ℕ} (x ξ : Fin d → ℝ) (c : ℝ) (hx : ∀ i, |x i| ≤ c) :
    |x ⬝ᵥ ξ| ≤ c * l1 ξ := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

private lemma ra_l1_sub {d : ℕ} (ξ ξ' : Fin d → ℝ) : l1 (ξ - ξ') ≤ l1 ξ + l1 ξ' := by
  unfold l1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_sub (ξ i) (ξ' i)

private lemma ra_l1_nonneg {d : ℕ} (ξ : Fin d → ℝ) : 0 ≤ l1 ξ := by
  unfold l1; positivity


end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

set_option maxHeartbeats 1000000 in
theorem solution {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax b Rmax σ : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hxmax : 0 ≤ xmax) (hb : 0 < b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (hβ : ∀ k, l1 (β k) ≤ b)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel → ∀ a : ℝ, 0 < a →
    ∀ T : ℕ, 2 * (1 + Real.log (2 * C0 * K)) ≤ Real.log ((T : ℝ) + 1) →
    ∀ k : Fin K,
      ENNReal.ofReal (1 - 2 / ((T : ℝ) + 1) ^ 2) ≤
        P {ω | PX {x | δ < |meanFn ν g (x ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A k T ω) -
          meanFn ν g (x ⬝ᵥ β k)|} = 0} := by
  classical
  obtain ⟨ε0, hε0, hacc⟩ :=
    excess_loss_pointwise PX 𝒳 hPX xmax b hxmax hb.le h𝒳 ν g Rmax hglm σ hF δ hδ
  set ε := min ε0 1 with hεdef
  have hε : 0 < ε := lt_min hε0 one_pos
  have hεle0 : ε ≤ ε0 := min_le_left _ _
  have hεle1 : ε ≤ 1 := min_le_right _ _
  set L := |σ| * xmax with hLdef
  have hL : 0 ≤ L := by positivity
  set M := 2 * |σ| * xmax * b + 1 with hMdef
  have hM : 0 < M := by positivity
  have hM1 : 1 ≤ M := by have : 0 ≤ 2 * |σ| * xmax * b := by positivity
                         linarith
  set η := ε / (8 * (L + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := random_sample_uniform_deviation.{u} (d := d) (K := K) b η hb.le hη
  set Lgd := Real.sqrt (1 + Real.log d) with hLgd
  have hLgd1 : 1 ≤ Lgd := by
    rw [hLgd, Real.le_sqrt (by norm_num) (by positivity)]
    have := Real.log_natCast_nonneg d; linarith
  refine ⟨max (12288 * M ^ 2 / ε ^ 2) (2 * N), ε / (4 * b * Lgd), by positivity, ?_⟩
  intro C0 hC0 C5 hC5 hC5le Ω _ P _ X R V A hprim sel hsel a ha T hT k
  have hC0_20 : 20 ≤ C0 := (le_max_left _ _).trans hC0
  have hC0_e : 12288 * M ^ 2 / ε ^ 2 ≤ C0 := (le_max_left _ _).trans ((le_max_right _ _).trans hC0)
  have hC0_N : 2 * (N : ℝ) ≤ C0 := (le_max_right _ _).trans ((le_max_right _ _).trans hC0)
  have hC0pos : 0 < C0 := by linarith
  have hKpos : 0 < K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have ht01 : 1 ≤ 2 * C0 * K := by nlinarith
  have hlogt0 : 0 ≤ Real.log (2 * C0 * K) := Real.log_nonneg ht01
  set Lg := Real.log ((T : ℝ) + 1) with hLg
  have hLg2 : 2 ≤ Lg := by linarith
  have hL1 : 1 ≤ Lg := by linarith
  have hT1' : (0 : ℝ) < T + 1 := by positivity
  have hexpLg : Real.exp Lg = (T : ℝ) + 1 := Real.exp_log hT1'
  have heT : Real.exp 1 ≤ T := by
    have h5 : 5 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num); linarith
    have h2 : Real.exp 2 ≤ Real.exp Lg := Real.exp_le_exp.mpr hLg2
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hTC0 : C0 ≤ (T : ℝ) + 1 := by
    have h1 : Real.log (2 * C0 * K) ≤ Lg := by linarith
    have h2 : 2 * C0 * K ≤ (T : ℝ) + 1 := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 2 * C0 * K), ← hexpLg]
      exact Real.exp_le_exp.mpr h1
    nlinarith
  have hm := ra_m C0 hC0pos K hK T heT
  have ht0 : 0 < 2 * C0 * K := by positivity
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  -- the loss-difference family
  set Q : Set ((Fin d → ℝ) × ℝ) :=
    {p | (∀ i, |p.1 i| ≤ xmax) ∧ p.2 ∈ Set.Icc (-Rmax) Rmax} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = (⋂ i, {p : (Fin d → ℝ) × ℝ | |p.1 i| ≤ xmax}) ∩
        (Prod.snd ⁻¹' Set.Icc (-Rmax) Rmax) := by
      ext p; simp [hQ]
    rw [this]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
      (measurableSet_Icc.preimage measurable_snd)
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst).abs measurable_const
  set Φ : (Fin d → ℝ) → (Fin d → ℝ) × ℝ → ℝ := fun ξ p =>
    if p ∈ Q then negLogDens g p.2 (p.1 ⬝ᵥ ξ) - negLogDens g p.2 (p.1 ⬝ᵥ β k) else 0 with hΦ
  have hfm : ∀ ξ : Fin d → ℝ, Measurable (fun p : (Fin d → ℝ) × ℝ => negLogDens g p.2 (p.1 ⬝ᵥ ξ)) := by
    intro ξ
    unfold negLogDens
    exact (hglm.measurable_g.comp (measurable_snd.prodMk
      ((continuous_fst.dotProduct (continuous_const (y := ξ))).measurable))).log.neg
  have hΦm : ∀ ξ, Measurable (Φ ξ) := fun ξ =>
    Measurable.ite hQm ((hfm ξ).sub (hfm (β k))) measurable_const
  have hlip : ∀ r ∈ Set.Icc (-Rmax) Rmax, ∀ e e' : ℝ, |e| ≤ b * xmax → |e'| ≤ b * xmax →
      |negLogDens g r e - negLogDens g r e'| ≤ |σ| * |e - e'| := by
    intro r hr e e' he he'
    have hs : Convex ℝ (Set.Icc (-(b * xmax)) (b * xmax)) := convex_Icc _ _
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun η => negLogDens g r η) (C := σ)
      (fun x _ => (hF r hr).1 x) (fun x hx => by
        simpa [Real.norm_eq_abs] using (hF r hr).2 x (abs_le.mpr hx))
      (abs_le.mp he') (abs_le.mp he)
    have h' : |negLogDens g r e - negLogDens g r e'| ≤ σ * |e - e'| := by
      simpa [Real.norm_eq_abs] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self σ) (abs_nonneg _))
  have hdotB : ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ xmax) → ∀ ξ : Fin d → ℝ, l1 ξ ≤ b →
      |x ⬝ᵥ ξ| ≤ b * xmax := fun x hx ξ hξ =>
    (ra_dot_le x ξ xmax hx).trans (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hξ hxmax)
  have hdiff : ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ xmax) → ∀ ξ ξ' : Fin d → ℝ,
      |x ⬝ᵥ ξ - x ⬝ᵥ ξ'| ≤ xmax * l1 (ξ - ξ') := fun x hx ξ ξ' => by
    rw [← dotProduct_sub]; exact ra_dot_le x _ xmax hx
  have hΦL : ∀ ξ ξ', l1 ξ ≤ b → l1 ξ' ≤ b → ∀ p, |Φ ξ p - Φ ξ' p| ≤ L * l1 (ξ - ξ') := by
    intro ξ ξ' hξ hξ' p
    by_cases hp : p ∈ Q
    · simp only [hΦ, if_pos hp]
      have e : negLogDens g p.2 (p.1 ⬝ᵥ ξ) - negLogDens g p.2 (p.1 ⬝ᵥ β k) -
          (negLogDens g p.2 (p.1 ⬝ᵥ ξ') - negLogDens g p.2 (p.1 ⬝ᵥ β k)) =
          negLogDens g p.2 (p.1 ⬝ᵥ ξ) - negLogDens g p.2 (p.1 ⬝ᵥ ξ') := by ring
      rw [e]
      refine (hlip p.2 hp.2 _ _ (hdotB _ hp.1 ξ hξ) (hdotB _ hp.1 ξ' hξ')).trans ?_
      rw [hLdef, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdiff _ hp.1 ξ ξ') (abs_nonneg _)
    · simp only [hΦ, if_neg hp, sub_self, abs_zero]
      exact mul_nonneg hL (ra_l1_nonneg _)
  have hΦb : ∀ ξ, l1 ξ ≤ b → ∀ p, |Φ ξ p| ≤ M := by
    intro ξ hξ p
    have h0 := hΦL ξ (β k) hξ (hβ k) p
    have hΦβ : Φ (β k) p = 0 := by simp only [hΦ, sub_self, ite_self]
    rw [hΦβ, sub_zero] at h0
    refine h0.trans ?_
    have h2 : l1 (ξ - β k) ≤ 2 * b := (ra_l1_sub ξ (β k)).trans (by linarith [hβ k])
    calc L * l1 (ξ - β k) ≤ L * (2 * b) := mul_le_mul_of_nonneg_left h2 hL
      _ ≤ M := by rw [hLdef, hMdef]; nlinarith
  -- concentration
  set m := 4 * C0 * Lg with hmdef
  set nlow := C0 * Lg / 2 with hnlow
  set τ := ε / 4 * nlow with hτdef
  have hτ : 0 < τ := by positivity
  have hτm : τ ≤ 4 * m * M := by
    rw [hτdef, hnlow, hmdef]
    have : 0 ≤ C0 * Lg := by positivity
    nlinarith
  have hdev := hN Ω P 𝒳 PX ν g β Rmax X R V A hglm hprim k (2 * C0 * K) ht0 Φ hΦm M hM hΦb L hL
    hΦL T m hm τ hτ hτm
  have hexp : Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) ≤ 1 / ((T : ℝ) + 1) ^ 3 := by
    have h1 : Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) ≤ Real.exp (-(3 * Lg)) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hC0_e
      have e1 : 3 * Lg * (16 * m * M ^ 2) = C0 * Lg ^ 2 / 64 * (12288 * M ^ 2) := by
        rw [hmdef]; ring
      have e2 : τ ^ 2 = C0 * Lg ^ 2 / 64 * (C0 * ε ^ 2) := by
        rw [hτdef, hnlow]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hC0_e (by positivity)
    have h2 : Real.exp (-(3 * Lg)) = 1 / ((T : ℝ) + 1) ^ 3 := by
      rw [Real.exp_neg, show 3 * Lg = Real.log (((T : ℝ) + 1) ^ 3) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]
    linarith
  have hdev2 : (N : ℝ) * (2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2)))) ≤ 1 / ((T : ℝ) + 1) ^ 2 := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hp2 : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) ^ 2 := by positivity
    have h2N : (2 * (N : ℝ)) / ((T : ℝ) + 1) ≤ 1 := (div_le_one hT1).mpr (by linarith)
    calc (N : ℝ) * (2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))))
        ≤ (N : ℝ) * (2 * (1 / ((T : ℝ) + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = (2 * N) / ((T : ℝ) + 1) * (1 / ((T : ℝ) + 1) ^ 2) := by
          generalize ((T : ℝ) + 1) = u
          ring
      _ ≤ 1 * (1 / ((T : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_right h2N hp2
      _ = 1 / ((T : ℝ) + 1) ^ 2 := one_mul _
  -- the random sample size
  set μT := ∑ s ∈ Finset.Icc 1 T, min 1 (2 * C0 * K / s) / K with hμT
  have hμ : C0 * Lg ≤ μT := by
    have h1 := explore_mean_lower (2 * C0 * K) ht01 T
    have h2 : (2 * C0 * K) * (Lg / 2) ≤ ∑ s ∈ Finset.Icc 1 T, min 1 (2 * C0 * K / (s : ℝ)) := by
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hKr0 : (0 : ℝ) < K := by positivity
    rw [hμT, ← Finset.sum_div, le_div_iff₀ hKr0]
    nlinarith
  have hAc := random_sample_size_chernoff P V A hprim.coins (2 * C0 * K) ht0.le k T
  have hAc' : P.real {ω | ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
      μT / 2} ≤ 1 / ((T : ℝ) + 1) ^ 2 := by
    refine hAc.trans ?_
    have h1 : Real.exp (-(μT / 10)) ≤ Real.exp (-(2 * Lg)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have h2 : Real.exp (-(2 * Lg)) = 1 / ((T : ℝ) + 1) ^ 2 := by
      rw [Real.exp_neg, show 2 * Lg = Real.log (((T : ℝ) + 1) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]
    linarith
  have hcardm : Measurable (fun ω =>
      ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ)) := by
    have : (fun ω => ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ)) =
        fun ω => ∑ s ∈ Finset.Icc 1 T, (if V s ω ≤ min 1 (2 * C0 * K / s) ∧ A s ω = k then
          (1 : ℝ) else 0) := by
      funext ω
      simp only [randomSet]
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    rw [this]
    refine Finset.measurable_sum _ fun s hs => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (hprim.coins.measurable_V s hs1) measurable_const).inter
      ((hprim.coins.measurable_A s hs1) (measurableSet_singleton k))
  -- the good event
  set S : Ω → Finset ℕ := fun ω => randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T
    with hS
  set E : (Fin d → ℝ) → ℝ := fun ξ => ∫ x, (∫ r, Φ ξ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX with hE
  set Aset := {ω | μT / 2 < ((S ω).card : ℝ)} with hAset
  have hAP' : 1 - 1 / ((T : ℝ) + 1) ^ 2 ≤ P.real Aset := by
    have hmeas : MeasurableSet {ω | ((S ω).card : ℝ) ≤ μT / 2} :=
      measurableSet_le hcardm measurable_const
    have hcompl : Aset = {ω | ((S ω).card : ℝ) ≤ μT / 2}ᶜ := by
      ext ω; simp [hAset, not_le]
    rw [hcompl, measureReal_compl hmeas, probReal_univ]
    linarith [hAc']
  set Edev := {ω | ∃ ξ, l1 ξ ≤ b ∧ τ + 2 * L * η * ((S ω).card : ℝ) ≤
      |∑ s ∈ S ω, (Φ ξ (X s ω, R s ω k) - E ξ)|} with hEdev
  set Gset := {ω | PX {x | δ < |meanFn ν g (x ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A k T ω) -
          meanFn ν g (x ⬝ᵥ β k)|} = 0} with hGset
  have hae𝒳 : ∀ᵐ x ∂PX, x ∈ 𝒳 := mem_ae_iff.mpr hPX
  have haeI : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hEexc : ∀ ξ, E ξ = ∫ x, (∫ r, (negLogDens g r (x ⬝ᵥ ξ) - negLogDens g r (x ⬝ᵥ β k)) *
      g r (x ⬝ᵥ β k) ∂ν) ∂PX := by
    intro ξ
    refine integral_congr_ae ?_
    filter_upwards [hae𝒳] with x hx
    refine integral_congr_ae ?_
    filter_upwards [haeI] with r hr
    have hq : (x, r) ∈ Q := ⟨h𝒳 x hx, hr⟩
    simp only [hΦ, if_pos hq]
  have hlam0 : 0 ≤ lam1 C5 d T := by unfold lam1; positivity
  have hlam : lam1 C5 d T * b ≤ ε / 4 := by
    have h1 : lam1 C5 d T ≤ C5 * Lgd := by
      unfold lam1
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC5.le
      have : Real.log d / Real.log ((T : ℝ) + 1) ≤ Real.log d :=
        div_le_self (Real.log_natCast_nonneg d) hL1
      linarith
    have h2 : C5 * Lgd * b ≤ ε / (4 * b * Lgd) * Lgd * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5le (by positivity)) hb.le
    have h3 : ε / (4 * b * Lgd) * Lgd * b = ε / 4 := by field_simp
    have h4 := mul_le_mul_of_nonneg_right h1 hb.le
    linarith
  have hsub : Aset ⊆ Gset ∪ Edev := by
    intro ω hω
    by_cases hd : ω ∈ Edev
    · exact Or.inr hd
    left
    simp only [hEdev, Set.mem_setOf_eq, not_exists, not_and, not_le] at hd
    have hω' : nlow ≤ ((S ω).card : ℝ) := by
      have : μT / 2 < ((S ω).card : ℝ) := hω
      rw [hnlow]; linarith
    have hnpos : (0 : ℝ) < (S ω).card := lt_of_lt_of_le (by positivity) hω'
    have hSne : (S ω).Nonempty := Finset.card_pos.mp (by exact_mod_cast hnpos)
    have hmem1 : ∀ s ∈ S ω, 1 ≤ s := by
      intro s hs
      simp only [hS, randomSet, Finset.mem_filter, Finset.mem_Icc] at hs
      exact hs.1.1
    have hy : ∀ s ∈ S ω, R s ω k ∈ Set.Icc (-Rmax) Rmax := fun s hs =>
      abs_le.mp (hprim.reward_bounded s (hmem1 s hs) ω k)
    obtain ⟨hβb, hbasic⟩ := estOn_excess_loss g Rmax b sel hsel (lam1 C5 d T) a hlam0 ha (S ω)
      hSne (fun s => X s ω) (fun s => R s ω k) hy (β k) (hβ k)
    set βh := estOn sel (lam1 C5 d T) a (S ω) (fun s => X s ω) (fun s => R s ω k) with hβh
    have hbr : betaRandom sel (2 * C0 * K) C5 a X R V A k T ω = βh := rfl
    have hsumΦ : ∑ s ∈ S ω, Φ βh (X s ω, R s ω k) =
        ∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ βh) -
          ∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ β k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hq : (X s ω, R s ω k) ∈ Q :=
        ⟨h𝒳 _ (hprim.mem_domain s (hmem1 s hs) ω), hy s hs⟩
      simp only [hΦ, if_pos hq]
    have hdevω := hd βh hβb
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumΦ] at hdevω
    set n := ((S ω).card : ℝ) with hn
    have hlow : n * E βh < n * (lam1 C5 d T * b) + τ + 2 * L * η * n := by
      have h1 := neg_abs_le (∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ βh) -
        ∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ β k) - n * E βh)
      have h2 : ∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ βh) -
          ∑ s ∈ S ω, negLogDens g (R s ω k) (X s ω ⬝ᵥ β k) ≤ n * (lam1 C5 d T * b) := by
        refine hbasic.trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hβ k) hlam0) (by positivity)
      linarith
    have hEb : E βh < ε := by
      have hτn : τ ≤ ε / 4 * n := by
        rw [hτdef]; exact mul_le_mul_of_nonneg_left hω' (by positivity)
      have hLη : 2 * L * η ≤ ε / 4 := by
        rw [hηdef]
        rw [show 2 * L * (ε / (8 * (L + 1))) = ε / 4 * (L / (L + 1)) by field_simp; ring]
        have : L / (L + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h6 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ ε / 4)
        linarith
      have : n * E βh < n * (3 * ε / 4) := by
        have h4 : 2 * L * η * n ≤ ε / 4 * n := mul_le_mul_of_nonneg_right hLη hnpos.le
        have h5 : n * (lam1 C5 d T * b) ≤ n * (ε / 4) := mul_le_mul_of_nonneg_left hlam hnpos.le
        have e1 : n * (3 * ε / 4) = n * (ε / 4) + ε / 4 * n + ε / 4 * n := by ring
        rw [e1]
        linarith
      have := lt_of_mul_lt_mul_left this hnpos.le
      linarith
    have hfin := hacc (β k) βh (hβ k) hβb (by rw [← hEexc]; linarith)
    rw [← hbr] at hfin
    exact hfin
  have hcomb : P.real Aset ≤ P.real Gset + P.real Edev :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hE2 : P.real Edev ≤ 1 / ((T : ℝ) + 1) ^ 2 := hdev.trans hdev2
  refine ENNReal.ofReal_le_of_le_toReal ?_
  show 1 - 2 / ((T : ℝ) + 1) ^ 2 ≤ P.real Gset
  have e : 2 / ((T : ℝ) + 1) ^ 2 = 1 / ((T : ℝ) + 1) ^ 2 + 1 / ((T : ℝ) + 1) ^ 2 := by ring
  linarith

