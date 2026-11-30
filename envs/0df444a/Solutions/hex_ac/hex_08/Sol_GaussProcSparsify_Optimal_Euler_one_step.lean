-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.one_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:35:35.211007+00:00
-- url     : https://prove2.me/submissions/6cd33735-ca15-4241-8e77-df40d39493e7

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
import Theorems.hex_b3.hex_ab.Thm_GaussProcSparsify_Optimal_Euler_lse_second_order
import Theorems.hex_25.hex_0e.Thm_GaussProcSparsify_Optimal_Euler_weight_variance_bound
import Theorems.hex_cd.hex_58.Thm_GaussProcSparsify_Optimal_Euler_drift_bound

open MeasureTheory ProbabilityTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

namespace F4

instance probGauss (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

instance gaussGauss (n : ℕ) : IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

lemma integrable_norm_pow (n : ℕ) (k : ℕ) :
    Integrable (fun g : Vec n => ‖g‖ ^ k) (gaussian n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have h := (IsGaussian.memLp_id (gaussian n) (k : ENNReal) (by simp)).integrable_norm_rpow
    (by exact_mod_cast hk.ne') (by simp)
  simpa using h

/-- L² bound from a pointwise square bound by an integrable function. -/
lemma eLpNorm_le {n : ℕ} (f Q : Vec n → ℝ) (hQ : Integrable Q (gaussian n))
    (hfQ : ∀ g, f g ^ 2 ≤ Q g) (c : ℝ) (hc : 0 ≤ c)
    (hI : ∫ g, Q g ∂gaussian n ≤ c ^ 2) : eLpNorm f 2 (gaussian n) ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  have h1 : ∀ g, ‖f g‖ₑ ^ ((2 : ENNReal).toReal) ≤ ENNReal.ofReal (Q g) := by
    intro g
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by simp)]
    apply ENNReal.ofReal_le_ofReal
    have : |f g| ^ ((2 : ENNReal).toReal) = f g ^ 2 := by
      simp [sq_abs]
    rw [this]; exact hfQ g
  have hQ0 : 0 ≤ᵐ[gaussian n] Q := Filter.Eventually.of_forall
    (fun g => le_trans (sq_nonneg _) (hfQ g))
  have h2 : ∫⁻ g, ‖f g‖ₑ ^ ((2 : ENNReal).toReal) ∂gaussian n ≤ ENNReal.ofReal (c ^ 2) := by
    calc _ ≤ ∫⁻ g, ENNReal.ofReal (Q g) ∂gaussian n := lintegral_mono h1
      _ = ENNReal.ofReal (∫ g, Q g ∂gaussian n) := (ofReal_integral_eq_lintegral_ofReal hQ hQ0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hI
  calc _ ≤ (ENNReal.ofReal (c ^ 2)) ^ (1 / (2 : ENNReal).toReal) :=
        ENNReal.rpow_le_rpow h2 (by simp)
    _ = ENNReal.ofReal c := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
      congr 1
      rw [show (1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) by simp, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hc]

lemma affWeight_pos {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (g : Vec n) : 0 < affWeight β p α i g := by
  unfold affWeight
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty)

lemma affWeight_sum {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (g : Vec n) : ∑ i, affWeight β p α i g = 1 := by
  unfold affWeight
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma affWeight_le_one {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (g : Vec n) : affWeight β p α i g ≤ 1 := by
  rw [← affWeight_sum β p α g]
  exact Finset.single_le_sum (fun r _ => (affWeight_pos β p α r g).le) (Finset.mem_univ i)

lemma affWeight_measurable {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) : Measurable (affWeight β p α i) := by
  unfold affWeight; fun_prop

lemma affWeight_midpoint {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (x y : Vec n) :
    affWeight β p α i x * affWeight β p α i y ≤
      affWeight β p α i ((1 / 2 : ℝ) • (x + y)) ^ 2 := by
  unfold affWeight
  set a : ι → ℝ := fun r => β * (inner ℝ x (p r) + α r) with ha
  set b : ι → ℝ := fun r => β * (inner ℝ y (p r) + α r) with hb
  have hmid : ∀ r, β * (inner ℝ ((1 / 2 : ℝ) • (x + y)) (p r) + α r) = (a r + b r) / 2 := by
    intro r; simp only [ha, hb, inner_smul_left, inner_add_left]; simp; ring
  simp_rw [hmid]
  change Real.exp (a i) / (∑ r, Real.exp (a r)) * (Real.exp (b i) / ∑ r, Real.exp (b r)) ≤
    (Real.exp ((a i + b i) / 2) / ∑ r, Real.exp ((a r + b r) / 2)) ^ 2
  have hSa : 0 < ∑ r, Real.exp (a r) := Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty
  have hSb : 0 < ∑ r, Real.exp (b r) := Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty
  have hSc : 0 < ∑ r, Real.exp ((a r + b r) / 2) :=
    Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty
  have hCS : (∑ r, Real.exp ((a r + b r) / 2)) ^ 2 ≤
      (∑ r, Real.exp (a r)) * ∑ r, Real.exp (b r) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => Real.exp (a r / 2))
      (fun r => Real.exp (b r / 2))
    have e1 : ∀ r, Real.exp (a r / 2) * Real.exp (b r / 2) = Real.exp ((a r + b r) / 2) := by
      intro r; rw [← Real.exp_add]; ring_nf
    have e2 : ∀ c : ℝ, Real.exp (c / 2) ^ 2 = Real.exp c := by
      intro c; rw [sq, ← Real.exp_add]; ring_nf
    simp only [e1, e2] at this
    exact this
  have hnum : Real.exp ((a i + b i) / 2) ^ 2 = Real.exp (a i) * Real.exp (b i) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [div_pow, hnum, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hCS

lemma inner_sq_le {n : ℕ} (g u : Vec n) (ε : ℝ) (hu : ‖u‖ ≤ ε) :
    inner ℝ g u ^ 2 ≤ ε ^ 2 * ‖g‖ ^ 2 := by
  have h1 : |inner ℝ g u| ≤ ‖g‖ * ‖u‖ := abs_real_inner_le_norm g u
  have h2 : ‖g‖ * ‖u‖ ≤ ‖g‖ * ε := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  calc inner ℝ g u ^ 2 = |inner ℝ g u| ^ 2 := (sq_abs _).symm
    _ ≤ (‖g‖ * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    _ = ε ^ 2 * ‖g‖ ^ 2 := by ring

lemma integrable_inner_sub_sq {n : ℕ} (u : Vec n) (m : ℝ) :
    Integrable (fun g : Vec n => (inner ℝ g u - m) ^ 2) (gaussian n) := by
  refine Integrable.mono' (((integrable_norm_pow n 2).const_mul (2 * ‖u‖ ^ 2)).add
    (integrable_const (2 * m ^ 2))) (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := inner_sq_le g u ‖u‖ le_rfl
  have h2 : (inner ℝ g u - m) ^ 2 ≤ 2 * inner ℝ g u ^ 2 + 2 * m ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ g u + m)]
  simp only [Pi.add_apply]
  nlinarith

end F4

open F4 in
theorem solution {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (β ε D : ℝ) (hβ : 0 < β) (hε : 0 ≤ ε) (hD : 0 ≤ D) :
    ∃ B : ℝ, ∀ (p u : ι → Vec n) (α : ι → ℝ), (∀ i, ‖u i‖ ≤ ε) → (∀ i r, ‖p i - p r‖ ≤ D) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
        eLpNorm (fun g => lse β (fun i => inner ℝ g (p i - h • u i) + (α i + h * drift β p α u i)) -
            lse β (fun i => inner ℝ g (p i) + α i)) 2 (gaussian n) ≤
          ENNReal.ofReal (h * ε + h ^ 2 * B) := by
  set M0 : ℝ := ε ^ 2 / 2 + β * D * ε with hM0
  have hM0nn : 0 ≤ M0 := by positivity
  set K : ℝ := β * (Fintype.card ι : ℝ) with hK
  have hKnn : 0 ≤ K := by positivity
  set G : Vec n → ℝ := fun g => K * (M0 ^ 2 + ε ^ 2 * ‖g‖ ^ 2) with hG
  have hGnn : ∀ g, 0 ≤ G g := fun g => by positivity
  have hG2int : Integrable (fun g => G g ^ 2) (gaussian n) := by
    have : (fun g => G g ^ 2) = fun g => K ^ 2 * M0 ^ 4 + (2 * K ^ 2 * M0 ^ 2 * ε ^ 2) * ‖g‖ ^ 2
        + (K ^ 2 * ε ^ 4) * ‖g‖ ^ 4 := by
      funext g; simp only [hG]; ring
    rw [this]
    exact ((integrable_const _).add ((integrable_norm_pow n 2).const_mul _)).add
      ((integrable_norm_pow n 4).const_mul _)
  refine ⟨Real.sqrt (∫ g, G g ^ 2 ∂gaussian n), ?_⟩
  intro p u α hu hpD h hh0 hh1
  -- notation
  set m : ι → ℝ := fun i => drift β p α u i with hm
  set w : ι → Vec n → ℝ := fun i => affWeight β p α i with hw
  have hmb : ∀ i, |m i| ≤ M0 := by
    intro i
    have h1 := drift_bound β hβ p α u D hpD i
    have hui := hu i
    have hn := norm_nonneg (u i)
    calc |m i| ≤ ‖u i‖ ^ 2 / 2 + β * D * ‖u i‖ := h1
      _ ≤ ε ^ 2 / 2 + β * D * ε := by
        have : ‖u i‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hn hui 2
        have : β * D * ‖u i‖ ≤ β * D * ε := mul_le_mul_of_nonneg_left hui (by positivity)
        linarith
  set A : Vec n → ℝ := fun g => ∑ i, w i g * (h * (m i - inner ℝ g (u i))) with hA
  set R : Vec n → ℝ := fun g => β / 2 * ∑ i, (h * (m i - inner ℝ g (u i))) ^ 2 with hR
  -- pointwise bound
  have hpt : ∀ g, ‖lse β (fun i => inner ℝ g (p i - h • u i) + (α i + h * drift β p α u i)) -
      lse β (fun i => inner ℝ g (p i) + α i)‖ ≤ |A g| + R g := by
    intro g
    have key := lse_second_order β hβ (fun i => inner ℝ g (p i) + α i)
      (fun i => h * (m i - inner ℝ g (u i)))
    have heq : (fun i => inner ℝ g (p i - h • u i) + (α i + h * drift β p α u i)) =
        (fun i => (inner ℝ g (p i) + α i) + h * (m i - inner ℝ g (u i))) := by
      funext i; simp only [hm, inner_sub_right, inner_smul_right]; ring
    have hwA : (∑ i, Real.exp (β * (inner ℝ g (p i) + α i)) /
        (∑ r, Real.exp (β * (inner ℝ g (p r) + α r))) * (h * (m i - inner ℝ g (u i)))) = A g := rfl
    rw [hwA] at key
    rw [heq, Real.norm_eq_abs, abs_le]
    have hR0 : 0 ≤ R g := by simp only [hR]; positivity
    constructor
    · linarith [neg_abs_le (A g), key.1]
    · have hRg : R g = β / 2 * ∑ i, (h * (m i - inner ℝ g (u i))) ^ 2 := rfl
      linarith [le_abs_self (A g), key.2]
  have hAmeas : AEStronglyMeasurable (fun g => |A g|) (gaussian n) := by
    have : ∀ i, Measurable (w i) := fun i => affWeight_measurable β p α i
    simp only [hA]
    exact (Measurable.abs (Finset.measurable_sum _ fun i _ =>
      (this i).mul (by fun_prop))).aestronglyMeasurable
  have hRmeas : AEStronglyMeasurable R (gaussian n) := by
    simp only [hR]; exact (by fun_prop : Measurable _).aestronglyMeasurable
  -- first-order term
  have hAbound : eLpNorm (fun g => |A g|) 2 (gaussian n) ≤ ENNReal.ofReal (h * ε) := by
    set Q : Vec n → ℝ := fun g => h ^ 2 * ∑ i, w i g * (inner ℝ g (u i) - m i) ^ 2 with hQ
    have hint : ∀ i, Integrable (fun g => w i g * (inner ℝ g (u i) - m i) ^ 2) (gaussian n) := by
      intro i
      exact (integrable_inner_sub_sq (u i) (m i)).bdd_mul
        (affWeight_measurable β p α i).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_pos (affWeight_pos β p α i g)]
          exact affWeight_le_one β p α i g)
    have hQint : Integrable Q (gaussian n) :=
      (integrable_finsetSum _ (fun i _ => hint i)).const_mul _
    refine eLpNorm_le _ Q hQint ?_ (h * ε) (by positivity) ?_
    · intro g
      rw [sq_abs]
      have hconv := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le (t := Finset.univ)
        (w := fun i => w i g) (p := fun i => h * (m i - inner ℝ g (u i)))
        (fun i _ => (affWeight_pos β p α i g).le) (affWeight_sum β p α g)
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hconv
      calc A g ^ 2 ≤ ∑ i, w i g * (h * (m i - inner ℝ g (u i))) ^ 2 := hconv
        _ = Q g := by
          simp only [hQ, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
    · have hsplit : ∫ g, Q g ∂gaussian n =
          h ^ 2 * ∑ i, ∫ g, w i g * (inner ℝ g (u i) - m i) ^ 2 ∂gaussian n := by
        simp only [hQ]
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
      have hvar : ∀ i, ∫ g, w i g * (inner ℝ g (u i) - m i) ^ 2 ∂gaussian n ≤
          (∫ g, w i g ∂gaussian n) * ε ^ 2 := by
        intro i
        have hv := weight_variance_bound (w i) (affWeight_measurable β p α i)
          (fun x => (affWeight_pos β p α i x).le) (fun x => affWeight_le_one β p α i x)
          (fun x y => affWeight_midpoint β p α i x y) (u i)
        have hmi : m i = (∫ g', w i g' * inner ℝ g' (u i) ∂gaussian n) /
            (∫ g', w i g' ∂gaussian n) := rfl
        rw [hmi]
        refine hv.trans ?_
        apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun g => (affWeight_pos β p α i g).le)
        exact pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
      have hsum1 : ∑ i, ∫ g, w i g ∂gaussian n = 1 := by
        rw [← integral_finsetSum _ (fun i _ => (integrable_const (1 : ℝ)).mono'
          (affWeight_measurable β p α i).aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => by
            rw [Real.norm_eq_abs, abs_of_pos (affWeight_pos β p α i g)]
            exact affWeight_le_one β p α i g))]
        simp only [affWeight_sum]
        simp
      rw [hsplit]
      calc h ^ 2 * ∑ i, ∫ g, w i g * (inner ℝ g (u i) - m i) ^ 2 ∂gaussian n
          ≤ h ^ 2 * ∑ i, (∫ g, w i g ∂gaussian n) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hvar i) (by positivity)
        _ = (h * ε) ^ 2 := by rw [← Finset.sum_mul, hsum1]; ring
  -- second-order term
  have hRbound : eLpNorm R 2 (gaussian n) ≤
      ENNReal.ofReal (h ^ 2 * Real.sqrt (∫ g, G g ^ 2 ∂gaussian n)) := by
    have hRG : ∀ g, 0 ≤ R g ∧ R g ≤ h ^ 2 * G g := by
      intro g
      refine ⟨by simp only [hR]; positivity, ?_⟩
      have hterm : ∀ i, (h * (m i - inner ℝ g (u i))) ^ 2 ≤ h ^ 2 * (2 * (M0 ^ 2 + ε ^ 2 * ‖g‖ ^ 2)) := by
        intro i
        have h1 : m i ^ 2 ≤ M0 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmb i) 2
        have h2 := inner_sq_le g (u i) ε (hu i)
        have h3 : (m i - inner ℝ g (u i)) ^ 2 ≤ 2 * m i ^ 2 + 2 * inner ℝ g (u i) ^ 2 := by
          nlinarith [sq_nonneg (m i + inner ℝ g (u i))]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      simp only [hR, hG, hK]
      calc β / 2 * ∑ i, (h * (m i - inner ℝ g (u i))) ^ 2
          ≤ β / 2 * (↑(Fintype.card ι) * (h ^ 2 * (2 * (M0 ^ 2 + ε ^ 2 * ‖g‖ ^ 2)))) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = h ^ 2 * (β * ↑(Fintype.card ι) * (M0 ^ 2 + ε ^ 2 * ‖g‖ ^ 2)) := by ring
    refine eLpNorm_le R (fun g => h ^ 4 * G g ^ 2) (hG2int.const_mul _) ?_ _ (by positivity) ?_
    · intro g
      obtain ⟨h0, h1⟩ := hRG g
      calc R g ^ 2 ≤ (h ^ 2 * G g) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = h ^ 4 * G g ^ 2 := by ring
    · rw [integral_const_mul, mul_pow, Real.sq_sqrt (integral_nonneg fun g => sq_nonneg _)]
      ring_nf; rfl
  -- combine
  calc _ ≤ eLpNorm (fun g => |A g| + R g) 2 (gaussian n) := eLpNorm_mono_real hpt
    _ ≤ eLpNorm (fun g => |A g|) 2 (gaussian n) + eLpNorm R 2 (gaussian n) :=
        eLpNorm_add_le hAmeas hRmeas (by norm_num)
    _ ≤ ENNReal.ofReal (h * ε) + ENNReal.ofReal (h ^ 2 * Real.sqrt (∫ g, G g ^ 2 ∂gaussian n)) :=
        add_le_add hAbound hRbound
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
