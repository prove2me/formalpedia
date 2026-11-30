-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:46.429177+00:00
-- url     : https://prove2.me/submissions/a82a494c-d16a-4b73-a038-7857e849f819

import Theorems.hex_b1.hex_17.Thm_SwitchingRegret_Dyadic_seq_mgf
import Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec
import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts

open MeasureTheory


namespace SwitchingRegret.Dyadic.A4

theorem exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  have hB : 0 < Real.exp y := Real.exp_pos y
  rw [inv_eq_one_div, div_le_iff₀ hB]
  have : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y^2)]
  have hq : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hq]

/-- Neu's implicit-exploration one-step inequality. -/
theorem ix_step {p η l : ℝ} (hp : 0 < p) (hη : 0 < η) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    p * Real.exp (η * (l / (p + η))) ≤ p + η * l := by
  set z := η * l / p with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : η * (l / (p + η)) ≤ z / (1 + z) := by
    rw [hz]
    have : z / (1 + z) = η * l / (p + η * l) := by
      rw [hz]; field_simp
    rw [hz] at this; rw [this]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : z / (1 + z) ≤ Real.log (1 + z) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1 + z by positivity)
    have e : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    linarith
  have h3 : Real.exp (η * (l / (p + η))) ≤ 1 + z := by
    calc Real.exp (η * (l / (p + η))) ≤ Real.exp (Real.log (1 + z)) := Real.exp_le_exp.mpr (h1.trans h2)
      _ = 1 + z := Real.exp_log (by positivity)
  calc p * Real.exp (η * (l / (p + η))) ≤ p * (1 + z) := mul_le_mul_of_nonneg_left h3 hp.le
    _ = p + η * l := by rw [hz]; field_simp

/-- Lower-tail mgf bound for a variable in `[0, 2α]`. -/
theorem lower_mgf {K : ℕ} (p R : Fin K → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {α lam : ℝ} (hR0 : ∀ i, 0 ≤ R i) (hR1 : ∀ i, R i ≤ 2 * α) (hlam : 0 ≤ lam) :
    ∑ i, p i * Real.exp (lam * ((∑ k, p k * R k) - R i) - lam ^ 2 * α * (∑ k, p k * R k)) ≤ 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ k, p k * R k := ⟨_, rfl⟩
  rw [← hm]
  have hsplit : ∀ i, Real.exp (lam * (m - R i) - lam ^ 2 * α * m) =
      Real.exp (lam * m - lam ^ 2 * α * m) * Real.exp (-(lam * R i)) := by
    intro i; rw [← Real.exp_add]; ring_nf
  simp_rw [hsplit]
  have hb : ∀ i, Real.exp (-(lam * R i)) ≤ 1 - lam * R i + lam ^ 2 * α * R i := by
    intro i
    have h := exp_neg_le_quad (mul_nonneg hlam (hR0 i))
    have : (lam * R i) ^ 2 / 2 ≤ lam ^ 2 * α * R i := by
      have := mul_le_mul_of_nonneg_left (hR1 i) (mul_nonneg (sq_nonneg lam) (hR0 i))
      nlinarith
    linarith
  have hsum : ∑ i, p i * Real.exp (-(lam * R i)) ≤ 1 - lam * m + lam ^ 2 * α * m := by
    calc ∑ i, p i * Real.exp (-(lam * R i)) ≤ ∑ i, p i * (1 - lam * R i + lam ^ 2 * α * R i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp0 i)
      _ = (∑ i, p i) - lam * m + lam ^ 2 * α * m := by
          simp only [hm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_one]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
      _ = 1 - lam * m + lam ^ 2 * α * m := by rw [hp1]
  have hE := Real.add_one_le_exp (-(lam * m) + lam ^ 2 * α * m)
  calc ∑ i, p i * (Real.exp (lam * m - lam ^ 2 * α * m) * Real.exp (-(lam * R i)))
      = Real.exp (lam * m - lam ^ 2 * α * m) * ∑ i, p i * Real.exp (-(lam * R i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ Real.exp (lam * m - lam ^ 2 * α * m) * Real.exp (-(lam * m) + lam ^ 2 * α * m) :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Integrating a function of the sampled arm. -/
theorem lintegral_sample {K : ℕ} [NeZero K] (p : Vec K) (hp : simplex p) (G : Fin K → ℝ) :
    ∫⁻ x, ENNReal.ofReal (G (sample p x)) ∂uniform01 =
      ∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (G i) := by
  have hmeas : Measurable fun x : ℝ => sample p x :=
    (sample_spec (K := K)).1.comp (measurable_const.prodMk measurable_id)
  have hrw : (fun x => ENNReal.ofReal (G (sample p x))) =
      fun x => ∑ i, Set.indicator {x | sample p x = i} (fun _ => ENNReal.ofReal (G i)) x := by
    funext x
    rw [Finset.sum_eq_single (sample p x)]
    · simp [Set.indicator]
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [hrw, lintegral_finsetSum]
  swap
  · intro i _; exact measurable_const.indicator (hmeas (measurableSet_singleton i))
  refine Finset.sum_congr rfl fun i _ => ?_
  have hms : MeasurableSet {x | sample p x = i} := hmeas (measurableSet_singleton i)
  rw [lintegral_indicator_const hms, (sample_spec (K := K)).2 p hp i, mul_comm]

theorem lintegral_sample_le_one {K : ℕ} [NeZero K] (p : Vec K) (hp : simplex p) (G : Fin K → ℝ)
    (hG : ∑ i, p i * Real.exp (G i) ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (G (sample p x))) ∂uniform01 ≤ 1 := by
  rw [lintegral_sample p hp (fun i => Real.exp (G i))]
  rw [← ENNReal.ofReal_one]
  calc ∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (Real.exp (G i))
      = ∑ i, ENNReal.ofReal (p i * Real.exp (G i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hp.1 i)]
    _ = ENNReal.ofReal (∑ i, p i * Real.exp (G i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]; intro i _; exact mul_nonneg (hp.1 i) (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hG

end SwitchingRegret.Dyadic.A4


namespace SwitchingRegret.Dyadic.A4

theorem maximal_bound {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y c : Fin N → (Fin N → ℝ) → ℝ) (hYm : ∀ k, Measurable (Y k)) (hcm : ∀ k, Measurable (c k))
    (hYa : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → Y k ω = Y k ω')
    (hca : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → c k ω = c k ω')
    (hc0 : ∀ k ω, 0 ≤ c k ω) (C : ℝ) (hC : ∀ ω, ∑ k, c k ω ≤ C)
    (lam : ℝ) (hlam : 0 < lam)
    (hstep : ∀ k (ω : Fin N → ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp
      (lam * Y k (Function.update ω k x) - c k (Function.update ω k x))) ∂ν ≤ 1)
    (b : ℝ) :
    (Measure.pi fun _ : Fin N => ν)
      {ω | ∃ n : Fin N, b < ∑ m ∈ Finset.univ.filter (· ≤ n), Y m ω}
      ≤ ENNReal.ofReal (Real.exp (C - lam * b)) := by
  classical
  set S : Fin N → (Fin N → ℝ) → ℝ := fun n ω => ∑ m ∈ Finset.univ.filter (· ≤ n), Y m ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_sum _ (fun m _ => hYm m)
  -- S n depends only on coordinates ≤ n
  have hSa : ∀ n (ω ω' : Fin N → ℝ), (∀ m, m ≤ n → ω m = ω' m) → S n ω = S n ω' := by
    intro n ω ω' h
    simp only [hS]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := (Finset.mem_filter.mp hm).2
    exact hYa m ω ω' fun m' hm' => h m' (hm'.trans hmn)
  let G : Fin N → (Fin N → ℝ) → Prop := fun k ω => ∀ n : Fin N, n < k → S n ω ≤ b
  have hGm : ∀ k, MeasurableSet {ω | G k ω} := by
    intro k
    have : {ω | G k ω} = ⋂ n ∈ Finset.univ.filter (· < k), {ω | S n ω ≤ b} := by
      ext ω; simp [G]
    rw [this]
    exact Finset.measurableSet_biInter _ fun n _ => measurableSet_le (hSm n) measurable_const
  have hGa : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m < k → ω m = ω' m) → (G k ω ↔ G k ω') := by
    intro k ω ω' h
    simp only [G]
    constructor
    · intro hg n hn
      rw [← hSa n ω ω' fun m hm => h m (lt_of_le_of_lt hm hn)]; exact hg n hn
    · intro hg n hn
      rw [hSa n ω ω' fun m hm => h m (lt_of_le_of_lt hm hn)]; exact hg n hn
  let X : Fin N → (Fin N → ℝ) → ℝ := fun k ω => if G k ω then lam * Y k ω - c k ω else 0
  have hXm : ∀ k, Measurable (X k) := fun k =>
    Measurable.ite (hGm k) (((hYm k).const_mul lam).sub (hcm k)) measurable_const
  have hXa : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → X k ω = X k ω' := by
    intro k ω ω' h
    simp only [X]
    rw [hYa k ω ω' h, hca k ω ω' h]
    by_cases hg : G k ω
    · have hg' : G k ω' := (hGa k ω ω' fun m hm => h m hm.le).mp hg
      simp [hg, hg']
    · have hg' : ¬ G k ω' := fun hg' => hg ((hGa k ω ω' fun m hm => h m hm.le).mpr hg')
      simp [hg, hg']
  have hXs : ∀ k (ω : Fin N → ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (X k (Function.update ω k x))) ∂ν ≤ 1 := by
    intro k ω
    have hupd : ∀ x, (G k (Function.update ω k x) ↔ G k ω) := fun x =>
      hGa k _ _ fun m hm => by simp [Function.update_of_ne (ne_of_lt hm)]
    by_cases hg : G k ω
    · have : ∀ x, X k (Function.update ω k x) =
          lam * Y k (Function.update ω k x) - c k (Function.update ω k x) := fun x => by
        simp only [X]; rw [if_pos ((hupd x).mpr hg)]
      simp_rw [this]; exact hstep k ω
    · have : ∀ x, X k (Function.update ω k x) = 0 := fun x => by
        simp only [X]; rw [if_neg (fun h => hg ((hupd x).mp h))]
      simp_rw [this]; simp
  have hmgf := seq_mgf ν X hXm hXa hXs
  -- the event is inside a Markov event
  set μ := Measure.pi fun _ : Fin N => ν
  have hsub : {ω | ∃ n : Fin N, b < S n ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (lam * b - C)) ≤ ENNReal.ofReal (Real.exp (∑ k, X k ω))} := by
    intro ω hω
    obtain ⟨n0, hn0⟩ := hω
    set s := Finset.univ.filter (fun n : Fin N => b < S n ω)
    have hne : s.Nonempty := ⟨n0, by simp [s, hn0]⟩
    set σ := s.min' hne
    have hσ : b < S σ ω := (Finset.mem_filter.mp (s.min'_mem hne)).2
    have hmin : ∀ n, n < σ → S n ω ≤ b := by
      intro n hn; by_contra hc; push Not at hc
      have : σ ≤ n := s.min'_le n (by simp [s, hc])
      exact absurd hn (not_lt.mpr this)
    have hXeq : ∀ k, X k ω = if k ≤ σ then lam * Y k ω - c k ω else 0 := by
      intro k
      simp only [X]
      by_cases hk : k ≤ σ
      · rw [if_pos (fun n hn => hmin n (lt_of_lt_of_le hn hk)), if_pos hk]
      · have hng : ¬ G k ω := fun hg => absurd (hg σ (lt_of_not_ge hk)) (not_le.mpr hσ)
        rw [if_neg hng, if_neg hk]
    have hsum : ∑ k, X k ω = lam * S σ ω - ∑ k ∈ Finset.univ.filter (· ≤ σ), c k ω := by
      simp_rw [hXeq]
      rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcs : ∑ k ∈ Finset.univ.filter (· ≤ σ), c k ω ≤ C :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k _ _ => hc0 k ω).trans (hC ω)
    simp only [Set.mem_ofPred_eq]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hsum]
    nlinarith
  have hmeasX : Measurable fun ω => ENNReal.ofReal (Real.exp (∑ k, X k ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Finset.measurable_sum _ fun k _ => hXm k))
  have hmk := mul_meas_ge_le_lintegral hmeasX (ENNReal.ofReal (Real.exp (lam * b - C))) (μ := μ)
  have h1 : ENNReal.ofReal (Real.exp (lam * b - C)) * μ {ω | ∃ n : Fin N, b < S n ω} ≤ 1 :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmk.trans hmgf)
  have hpos : 0 < Real.exp (lam * b - C) := Real.exp_pos _
  have hne0 : ENNReal.ofReal (Real.exp (lam * b - C)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos]
  have hfin : ENNReal.ofReal (Real.exp (lam * b - C)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : μ {ω | ∃ n : Fin N, b < S n ω} ≤ (ENNReal.ofReal (Real.exp (lam * b - C)))⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact h1
  rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.exp_neg] at h2
  convert h2 using 3; ring

end SwitchingRegret.Dyadic.A4


namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

theorem choose_assemble_eq (s : State K T) (t : ℕ) (f : FixedSeeds T) (v v' : ChallengeSeed T)
    (h : v (timeKey T t) = v' (timeKey T t)) :
    choose s t (assemble f v) = choose s t (assemble f v') := by
  have e : chalSeed (assemble f v) t = chalSeed (assemble f v') t := h
  unfold choose
  rw [e]
  rfl

theorem choose_assemble_pre (s : State K T) (t : ℕ) (f : FixedSeeds T) (v v' : ChallengeSeed T) :
    (choose s t (assemble f v)).state = (choose s t (assemble f v')).state ∧
      (choose s t (assemble f v)).main = (choose s t (assemble f v')).main ∧
      (choose s t (assemble f v)).p = (choose s t (assemble f v')).p := by
  exact ⟨rfl, rfl, rfl⟩

theorem stateAfter_assemble_eq (ell : LossTable K) (f : FixedSeeds T) (tau j : ℕ)
    (v v' : ChallengeSeed T) (n : ℕ) (h : ∀ m ≤ n, v (timeKey T m) = v' (timeKey T m)) :
    stateAfter ell (fun _ => assemble f v) false tau j n =
      stateAfter ell (fun _ => assemble f v') false tau j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun m hm => h m (by omega)
    simp only [stateAfter]
    rw [ih']
    rw [choose_assemble_eq _ _ f v v' (h (n + 1) le_rfl)]

theorem cont_assemble_eq (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v v' : ChallengeSeed T) (t : ℕ) (h : ∀ m ≤ t, v (timeKey T m) = v' (timeKey T m)) :
    cont ell j tau (assemble f v) t = cont ell j tau (assemble f v') t := by
  simp only [cont, trajectory]
  rw [stateAfter_assemble_eq ell f tau j v v' (t - 1) fun m hm => h m (by omega)]
  exact choose_assemble_eq _ _ f v v' (h t le_rfl)

theorem cont_assemble_pre (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v v' : ChallengeSeed T) (t : ℕ) (ht : 1 ≤ t) (h : ∀ m < t, v (timeKey T m) = v' (timeKey T m)) :
    (cont ell j tau (assemble f v) t).state = (cont ell j tau (assemble f v') t).state ∧
      (cont ell j tau (assemble f v) t).main = (cont ell j tau (assemble f v') t).main ∧
      (cont ell j tau (assemble f v) t).p = (cont ell j tau (assemble f v') t).p := by
  simp only [cont, trajectory]
  rw [stateAfter_assemble_eq ell f tau j v v' (t - 1) fun m hm => h m (by omega)]
  exact choose_assemble_pre _ _ f v v'

theorem cont_assemble_arm (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v : ChallengeSeed T) (t : ℕ) (hmain : (cont ell j tau (assemble f v) t).main = false) :
    (cont ell j tau (assemble f v) t).arm =
      sample (cont ell j tau (assemble f v) t).p (v (timeKey T t)) := by
  have : (cont ell j tau (assemble f v) t).arm = sample (cont ell j tau (assemble f v) t).p
      (if (cont ell j tau (assemble f v) t).main then
        mainSeed (assemble f v) t else chalSeed (assemble f v) t) := rfl
  rw [this, hmain]; rfl

theorem assemble_measurable (f : FixedSeeds T) :
    ∀ (e : ℕ) (k : SeedKey T), Measurable fun v : ChallengeSeed T => (fun (_ : ℕ) => assemble f v) e k := by
  intro e k
  rcases k with k | k | k | k
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply k
  · exact measurable_const

theorem cont_assemble_measurable (ell : LossTable K) (f : FixedSeeds T) (j tau t : ℕ) :
    let c := fun v : ChallengeSeed T => cont ell j tau (assemble f v) t
    (∀ i, Measurable fun v => (c v).p i) ∧ (∀ i, Measurable fun v => (c v).state.q i) ∧
      (∀ J, Measurable fun v => (c v).state.rates J) ∧
      Measurable (fun v => (c v).arm) ∧ Measurable (fun v => (c v).main) :=
  by
  have h := trajectory_measurable (Θ := ChallengeSeed T) ell (fun v _ => assemble f v)
    (assemble_measurable f) false tau j t
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

omit [NeZero K] in
/-- A function of a measurable discrete index. -/
theorem measurable_dep {α : Type*} [MeasurableSpace α] (a : α → Fin K) (ha : Measurable a)
    (F : Fin K → α → ℝ) (hF : ∀ i, Measurable (F i)) : Measurable fun x => F (a x) x := by
  have : Measurable (fun p : α × Fin K => F p.2 p.1) :=
    measurable_from_prod_countable_left fun i => hF i
  exact this.comp (measurable_id.prodMk ha)

end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

section Main
variable {K T : ℕ} [NeZero K]

noncomputable def RR (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (t : ℕ) (v : ChallengeSeed T) (i : Fin K) : ℝ :=
  alpha T * ∑ J ∈ family, (if t ∈ rounds J then
    (cont ell j tau (assemble f v) t).state.q i * ell t i /
      ((cont ell j tau (assemble f v) t).p i + (cont ell j tau (assemble f v) t).state.rates J)
    else 0)

noncomputable def rhat (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (t : ℕ) (v : ChallengeSeed T) : ℝ :=
  if (cont ell j tau (assemble f v) t).main = false then
    RR ell j tau f family t v (cont ell j tau (assemble f v) t).arm else 0

noncomputable def mbar (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (t : ℕ) (v : ChallengeSeed T) : ℝ :=
  if (cont ell j tau (assemble f v) t).main = false then
    ∑ i, (cont ell j tau (assemble f v) t).p i * RR ell j tau f family t v i else 0

noncomputable def Yb (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (k : Fin (T + 1)) (v : ChallengeSeed T) : ℝ :=
  mbar ell j tau f family k.val v - rhat ell j tau f family k.val v

noncomputable def cb (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (lam : ℝ) (k : Fin (T + 1)) (v : ChallengeSeed T) : ℝ :=
  lam ^ 2 * alpha T * mbar ell j tau f family k.val v

noncomputable def Yn (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (f : FixedSeeds T)
    (J : Dyad T) (k : Fin (T + 1)) (v : ChallengeSeed T) : ℝ :=
  if (cont ell j tau (assemble f v) k.val).main = false ∧ k.val ∈ rounds J then
    estimate (cont ell j tau (assemble f v) k.val)
      (ell k.val (cont ell j tau (assemble f v) k.val).arm) J (u (first J)) - ell k.val (u (first J))
  else 0

omit [NeZero K] in
theorem timeKey_val (k : Fin (T + 1)) : timeKey T k.val = k := by
  ext; simp [timeKey, Nat.mod_eq_of_lt k.isLt]

omit [NeZero K] in
theorem timeKey_of_le {m : ℕ} (hm : m ≤ T) : timeKey T m = ⟨m, by omega⟩ := by
  ext; simp [timeKey, Nat.mod_eq_of_lt (show m < T + 1 by omega)]

omit [NeZero K] in
theorem update_before (v : ChallengeSeed T) (k : Fin (T + 1)) (x : ℝ) :
    ∀ m < k.val, Function.update v k x (timeKey T m) = v (timeKey T m) := by
  intro m hm
  rw [timeKey_of_le (by omega)]
  apply Function.update_of_ne
  intro h; rw [Fin.ext_iff] at h; simp at h; omega

omit [NeZero K] in
theorem agree_of_le (v v' : ChallengeSeed T) (k : Fin (T + 1)) (h : ∀ m, m ≤ k → v m = v' m) :
    ∀ m ≤ k.val, v (timeKey T m) = v' (timeKey T m) := by
  intro m hm
  rw [timeKey_of_le (by omega)]
  exact h _ (by rw [Fin.le_def]; simpa using hm)

omit [NeZero K] in
theorem sum_single_le {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (g : ι → ℝ)
    (huniq : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ a ∈ s, P a → g a ≤ B) (hg0 : ∀ a ∈ s, P a → 0 ≤ g a) :
    0 ≤ ∑ a ∈ s, (if P a then g a else 0) ∧ ∑ a ∈ s, (if P a then g a else 0) ≤ B := by
  rw [← Finset.sum_filter]
  have hcard : (s.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact huniq a ha.1 b hb.1 ha.2 hb.2
  constructor
  · exact Finset.sum_nonneg fun a ha => hg0 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  · calc ∑ a ∈ s.filter P, g a ≤ (s.filter P).card • B :=
          Finset.sum_le_card_nsmul _ _ _ fun a ha =>
            hg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      _ ≤ B := by
          rw [nsmul_eq_mul]
          have : ((s.filter P).card : ℝ) ≤ 1 := by exact_mod_cast hcard
          nlinarith

/-- Facts at a round lying in an interval of an admissible family. -/
theorem round_facts (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
    (u : ℕ → Fin K) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family) (v : ChallengeSeed T) (J : Dyad T) (hJ : J ∈ family)
    (t : ℕ) (ht : t ∈ rounds J) :
    let c := cont ell j tau (assemble f v) t
    t ∈ Finset.Icc tau T ∧ simplex c.p ∧ simplex c.state.q ∧ (∀ i, 0 < c.p i) ∧
      (∀ i, c.state.q i ≤ 2 * c.p i) ∧
      c.state.rates J = alpha T * eta K T j / f.rates J ∧ 0 < c.state.rates J ∧
      (∀ i, 0 ≤ ell t i ∧ ell t i ≤ 1) := by
  intro c
  have hJf : J ∈ future T tau := hfamily.1 hJ
  simp only [future, dyadics, Finset.mem_filter, Finset.mem_univ, true_and] at hJf
  simp only [rounds, Finset.mem_Icc] at ht
  have htT : t ∈ Finset.Icc tau T := by
    simp only [Finset.mem_Icc]; constructor <;> omega
  have inv := cont_invariants hK hT ell hell j tau hj htau (assemble f v) t htT
  obtain ⟨-, -, hq, hqlow, hp, hqp, hact, hrate, -⟩ := inv
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hppos : ∀ i, 0 < c.p i := by
    intro i
    have h1 := hqlow i
    have h2 := hqp i
    have : 0 < 1 / ((K : ℝ) * T) := by positivity
    linarith
  have hJact : J ∈ c.state.active := (hact J).mpr ⟨by
      simp only [future, dyadics, Finset.mem_filter, Finset.mem_univ, true_and]; exact hJf,
      ht.1, ht.2⟩
  have hr : c.state.rates J = alpha T * eta K T j / f.rates J := hrate J hJact
  have hcf := constants_facts hK hT
  have hL : (0 : ℝ) < L T := by
    have : (9 : ℝ) ≤ L T := by exact_mod_cast hcf.2.2.2.1
    linarith
  have hal : 0 < alpha T := by unfold alpha; positivity
  have hfr := hf.2 J
  have heta := hcf.2.2.2.2.2.1 j
  refine ⟨htT, hp, hq, hppos, hqp, hr, ?_, ?_⟩
  · rw [hr]; exact div_pos (mul_pos hal heta) hfr.1
  · intro i
    have := hell t (by simp only [Finset.mem_Icc] at htT htau ⊢; omega) i
    exact ⟨this.1, this.2⟩

omit [NeZero K] in
theorem family_uniq {u : ℕ → Fin K} {tau : ℕ} {family : Finset (Dyad T)}
    (hfamily : admissibleFamily tau u family) (t : ℕ) :
    ∀ a ∈ family, ∀ b ∈ family, t ∈ rounds a → t ∈ rounds b → a = b := by
  intro a ha b hb hta htb
  by_contra hne
  exact Finset.disjoint_left.mp (hfamily.2.2 a ha b hb hne) hta htb

end Main
end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

section Props
variable {K T : ℕ} [NeZero K]
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
    (u : ℕ → Fin K) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family)
include hK hT hell hj htau hf hfamily

theorem RR_bounds (t : ℕ) (v : ChallengeSeed T) (i : Fin K) :
    0 ≤ RR ell j tau f family t v i ∧ RR ell j tau f family t v i ≤ 2 * alpha T := by
  have hcf := constants_facts hK hT
  have hal : 0 < alpha T := by
    unfold alpha
    have : (9 : ℝ) ≤ L T := by exact_mod_cast hcf.2.2.2.1
    positivity
  have h := sum_single_le family (fun J => t ∈ rounds J)
    (fun J => (cont ell j tau (assemble f v) t).state.q i * ell t i /
      ((cont ell j tau (assemble f v) t).p i + (cont ell j tau (assemble f v) t).state.rates J))
    (fun a ha b hb => family_uniq hfamily t a ha b hb) 2 (by norm_num) ?_ ?_
  · unfold RR
    exact ⟨mul_nonneg hal.le h.1, by nlinarith [h.2]⟩
  · intro J hJ ht
    obtain ⟨-, -, hq, hppos, hqp, -, hr, hl⟩ :=
      round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ t ht
    rw [div_le_iff₀ (by linarith [hppos i])]
    have := hq.1 i
    nlinarith [hl i, hqp i, hppos i]
  · intro J hJ ht
    obtain ⟨-, -, hq, hppos, hqp, -, hr, hl⟩ :=
      round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ t ht
    exact div_nonneg (mul_nonneg (hq.1 i) (hl i).1) (by linarith [hppos i])

omit hK hT hell hj htau hf hfamily in
theorem mbar_alt (t : ℕ) (v : ChallengeSeed T) :
    ∑ i, (cont ell j tau (assemble f v) t).p i * RR ell j tau f family t v i =
      alpha T * ∑ J ∈ family, (if t ∈ rounds J then
        ∑ i, (cont ell j tau (assemble f v) t).p i *
          ((cont ell j tau (assemble f v) t).state.q i * ell t i /
            ((cont ell j tau (assemble f v) t).p i +
              (cont ell j tau (assemble f v) t).state.rates J)) else 0) := by
  unfold RR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · simp

theorem mbar_bounds (t : ℕ) (v : ChallengeSeed T) :
    0 ≤ mbar ell j tau f family t v ∧ mbar ell j tau f family t v ≤ alpha T := by
  have hcf := constants_facts hK hT
  have hal : 0 < alpha T := by
    unfold alpha
    have : (9 : ℝ) ≤ L T := by exact_mod_cast hcf.2.2.2.1
    positivity
  unfold mbar
  split_ifs
  · rw [mbar_alt]
    have h := sum_single_le family (fun J => t ∈ rounds J)
      (fun J => ∑ i, (cont ell j tau (assemble f v) t).p i *
          ((cont ell j tau (assemble f v) t).state.q i * ell t i /
            ((cont ell j tau (assemble f v) t).p i +
              (cont ell j tau (assemble f v) t).state.rates J)))
      (fun a ha b hb => family_uniq hfamily t a ha b hb) 1 (by norm_num) ?_ ?_
    · exact ⟨mul_nonneg hal.le h.1, by nlinarith [h.2]⟩
    · intro J hJ ht
      obtain ⟨-, -, hq, hppos, hqp, -, hr, hl⟩ :=
        round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ t ht
      calc ∑ i, (cont ell j tau (assemble f v) t).p i *
            ((cont ell j tau (assemble f v) t).state.q i * ell t i /
              ((cont ell j tau (assemble f v) t).p i +
                (cont ell j tau (assemble f v) t).state.rates J))
          ≤ ∑ i, (cont ell j tau (assemble f v) t).state.q i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hp := hppos i
            have hq0 := hq.1 i
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith [hl i, mul_nonneg hq0 hr.le, mul_nonneg (mul_nonneg hp.le hq0) (sub_nonneg.mpr (hl i).2)]
        _ = 1 := hq.2
    · intro J hJ ht
      obtain ⟨-, -, hq, hppos, hqp, -, hr, hl⟩ :=
        round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ t ht
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hppos i).le
        (div_nonneg (mul_nonneg (hq.1 i) (hl i).1) (by linarith [hppos i]))
  · exact ⟨le_refl 0, hal.le⟩

omit hK hT hell hj htau hf hfamily in
theorem mbar_zero (v : ChallengeSeed T) : mbar ell j tau f family 0 v = 0 := by
  unfold mbar RR
  split_ifs
  · apply Finset.sum_eq_zero; intro i _
    rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro J _
    rw [if_neg]
    simp [rounds, first]
  · rfl

end Props
end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

instance uniform01_prob : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01, Real.volume_Ioo]⟩

theorem ix_sum {K : ℕ} (p : Fin K → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (a : Fin K)
    (hpa : 0 < p a) (η : ℝ) (hη : 0 < η) (l : Fin K → ℝ) (hla0 : 0 ≤ l a) (hla1 : l a ≤ 1) :
    ∑ i, p i * Real.exp (η * ((if a = i then l i / (p i + η) else 0) - l a)) ≤ 1 := by
  have hterm : ∀ i, p i * Real.exp (η * ((if a = i then l i / (p i + η) else 0) - l a)) =
      Real.exp (-(η * l a)) * (p i + if a = i then p i * (Real.exp (η * (l i / (p i + η))) - 1)
        else 0) := by
    intro i
    split_ifs with h
    · rw [mul_sub, Real.exp_sub, Real.exp_neg]
      have : Real.exp (η * l a) ≠ 0 := (Real.exp_pos _).ne'
      field_simp; ring
    · simp only [zero_sub, mul_neg, add_zero]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hp1, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have h1 := ix_step hpa hη hla0 hla1
  have h2 : 1 + p a * (Real.exp (η * (l a / (p a + η))) - 1) ≤ 1 + η * l a := by nlinarith
  calc Real.exp (-(η * l a)) * (1 + p a * (Real.exp (η * (l a / (p a + η))) - 1))
      ≤ Real.exp (-(η * l a)) * (1 + η * l a) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp (-(η * l a)) * Real.exp (η * l a) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (η * l a)]
    _ = 1 := by rw [← Real.exp_add]; simp

section Steps
variable {K T : ℕ} [NeZero K]

omit [NeZero K] in
theorem first_pos {T : ℕ} (J : Dyad T) : 1 ≤ first J := by unfold first; omega

theorem RR_measurable (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (t : ℕ) (i : Fin K) : Measurable fun v => RR ell j tau f family t v i := by
  obtain ⟨hp, hq, hr, -, -⟩ := cont_assemble_measurable ell f j tau t
  unfold RR
  refine measurable_const.mul (Finset.measurable_sum _ fun J _ => ?_)
  by_cases h : t ∈ rounds J
  · simp only [h, if_true]
    exact ((hq i).mul measurable_const).div ((hp i).add (hr J))
  · simp only [h, if_false]; exact measurable_const

theorem rhat_measurable (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (t : ℕ) : Measurable fun v => rhat ell j tau f family t v := by
  obtain ⟨hp, hq, hr, harm, hmain⟩ := cont_assemble_measurable ell f j tau t
  unfold rhat
  refine Measurable.ite (hmain (measurableSet_singleton false)) ?_ measurable_const
  exact measurable_dep _ harm (fun i v => RR ell j tau f family t v i)
    (fun i => RR_measurable ell j tau f family t i)

theorem mbar_measurable (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T)
    (family : Finset (Dyad T)) (t : ℕ) : Measurable fun v => mbar ell j tau f family t v := by
  obtain ⟨hp, hq, hr, harm, hmain⟩ := cont_assemble_measurable ell f j tau t
  unfold mbar
  refine Measurable.ite (hmain (measurableSet_singleton false)) ?_ measurable_const
  exact Finset.measurable_sum _ fun i _ => (hp i).mul (RR_measurable ell j tau f family t i)

theorem Yn_measurable (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (f : FixedSeeds T)
    (J : Dyad T) (k : Fin (T + 1)) : Measurable fun v => Yn ell u j tau f J k v := by
  obtain ⟨hp, hq, hr, harm, hmain⟩ := cont_assemble_measurable ell f j tau k.val
  unfold Yn
  by_cases h : k.val ∈ rounds J
  · simp only [h, and_true]
    refine Measurable.ite (hmain (measurableSet_singleton false)) ?_ measurable_const
    refine Measurable.sub ?_ measurable_const
    have := measurable_dep _ harm (fun i v => if u (first J) = i then
      ell k.val i / ((cont ell j tau (assemble f v) k.val).p i +
        (cont ell j tau (assemble f v) k.val).state.rates J) else 0)
      (fun i => by
        by_cases hi : u (first J) = i
        · simp only [hi, if_true]; exact measurable_const.div ((hp i).add (hr J))
        · simp only [hi, if_false]; exact measurable_const)
    exact this
  · simp only [h, and_false, if_false]; exact measurable_const

end Steps
end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

section Adapt
variable {K T : ℕ} [NeZero K]

theorem cont_adapt (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (k : Fin (T + 1))
    (v v' : ChallengeSeed T) (h : ∀ m, m ≤ k → v m = v' m) :
    cont ell j tau (assemble f v) k.val = cont ell j tau (assemble f v') k.val :=
  cont_assemble_eq ell f j tau v v' k.val (agree_of_le v v' k h)

theorem Yb_adapt (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (k : Fin (T + 1)) (v v' : ChallengeSeed T) (h : ∀ m, m ≤ k → v m = v' m) :
    Yb ell j tau f family k v = Yb ell j tau f family k v' := by
  have heq := cont_adapt ell j tau f k v v' h
  simp only [Yb, mbar, rhat, RR, heq]

theorem cb_adapt (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (lam : ℝ) (k : Fin (T + 1)) (v v' : ChallengeSeed T) (h : ∀ m, m ≤ k → v m = v' m) :
    cb ell j tau f family lam k v = cb ell j tau f family lam k v' := by
  have heq := cont_adapt ell j tau f k v v' h
  simp only [cb, mbar, RR, heq]

theorem Yn_adapt (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (f : FixedSeeds T) (J : Dyad T)
    (k : Fin (T + 1)) (v v' : ChallengeSeed T) (h : ∀ m, m ≤ k → v m = v' m) :
    Yn ell u j tau f J k v = Yn ell u j tau f J k v' := by
  have heq := cont_adapt ell j tau f k v v' h
  simp only [Yn, heq]

end Adapt

section HStep
variable {K T : ℕ} [NeZero K]
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
    (u : ℕ → Fin K) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family)
include hK hT hell hj htau hf hfamily

theorem Yn_step (J : Dyad T) (hJ : J ∈ family) (k : Fin (T + 1)) (v : ChallengeSeed T) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (alpha T * eta K T j / f.rates J *
      Yn ell u j tau f J k (Function.update v k x) - (fun _ _ => (0 : ℝ)) k (Function.update v k x)))
      ∂uniform01 ≤ 1 := by
  simp only [sub_zero]
  by_cases hkJ : k.val ∈ rounds J
  · have ht1 : 1 ≤ k.val := le_trans (first_pos J) (Finset.mem_Icc.mp hkJ).1
    have hpre : ∀ x, (cont ell j tau (assemble f (Function.update v k x)) k.val).state =
          (cont ell j tau (assemble f v) k.val).state ∧
        (cont ell j tau (assemble f (Function.update v k x)) k.val).main =
          (cont ell j tau (assemble f v) k.val).main ∧
        (cont ell j tau (assemble f (Function.update v k x)) k.val).p =
          (cont ell j tau (assemble f v) k.val).p := fun x =>
      cont_assemble_pre ell f j tau _ _ k.val ht1 (update_before v k x)
    by_cases hm : (cont ell j tau (assemble f v) k.val).main = false
    · obtain ⟨-, hp, hq, hppos, hqp, hr, hrpos, hl⟩ :=
        round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ k.val hkJ
      set c := cont ell j tau (assemble f v) k.val with hc
      set a := u (first J)
      set η := alpha T * eta K T j / f.rates J
      have hY : ∀ x, alpha T * eta K T j / f.rates J * Yn ell u j tau f J k (Function.update v k x) =
          (fun i => η * ((if a = i then ell k.val i / (c.p i + η) else 0) - ell k.val a))
            (sample c.p x) := by
        intro x
        obtain ⟨hs, hmn, hpp⟩ := hpre x
        have harm := cont_assemble_arm ell f j tau (Function.update v k x) k.val (hmn.trans hm)
        rw [timeKey_val, Function.update_self, hpp] at harm
        simp only [Yn, hmn, hm, hkJ, and_self, if_true, estimate, harm, hpp, hs]
        rw [hr]
      have hη : 0 < η := by rw [← hr]; exact hrpos
      have hmain := lintegral_sample_le_one c.p hp _
        (ix_sum c.p hp.1 hp.2 a (hppos a) η hη (ell k.val) (hl a).1 (hl a).2)
      refine le_trans (le_of_eq ?_) hmain
      congr 1; funext x; rw [hY x]
    · have hm' : (cont ell j tau (assemble f v) k.val).main = true := by simpa using hm
      have : ∀ x, Yn ell u j tau f J k (Function.update v k x) = 0 := fun x => by
        simp [Yn, (hpre x).2.1, hm']
      simp_rw [this]; simp
  · have : ∀ x, Yn ell u j tau f J k (Function.update v k x) = 0 := fun x => by
      simp only [Yn, hkJ, and_false, if_false]
    simp_rw [this]; simp

theorem Yb_step (lam : ℝ) (hlam : 0 ≤ lam) (k : Fin (T + 1)) (v : ChallengeSeed T) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * Yb ell j tau f family k (Function.update v k x) -
      cb ell j tau f family lam k (Function.update v k x))) ∂uniform01 ≤ 1 := by
  by_cases hex : ∃ J ∈ family, k.val ∈ rounds J
  · obtain ⟨J, hJ, hkJ⟩ := hex
    have ht1 : 1 ≤ k.val := le_trans (first_pos J) (Finset.mem_Icc.mp hkJ).1
    have hpre : ∀ x, (cont ell j tau (assemble f (Function.update v k x)) k.val).state =
          (cont ell j tau (assemble f v) k.val).state ∧
        (cont ell j tau (assemble f (Function.update v k x)) k.val).main =
          (cont ell j tau (assemble f v) k.val).main ∧
        (cont ell j tau (assemble f (Function.update v k x)) k.val).p =
          (cont ell j tau (assemble f v) k.val).p := fun x =>
      cont_assemble_pre ell f j tau _ _ k.val ht1 (update_before v k x)
    have hRR : ∀ x i, RR ell j tau f family k.val (Function.update v k x) i =
        RR ell j tau f family k.val v i := by
      intro x i
      obtain ⟨hs, -, hpp⟩ := hpre x
      simp only [RR, hs, hpp]
    by_cases hm : (cont ell j tau (assemble f v) k.val).main = false
    · obtain ⟨-, hp, -⟩ :=
        round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ k.val hkJ
      set c := cont ell j tau (assemble f v) k.val with hc
      set R := fun i => RR ell j tau f family k.val v i
      have hY : ∀ x, lam * Yb ell j tau f family k (Function.update v k x) -
          cb ell j tau f family lam k (Function.update v k x) =
          (fun i => lam * ((∑ k, c.p k * R k) - R i) - lam ^ 2 * alpha T * (∑ k, c.p k * R k))
            (sample c.p x) := by
        intro x
        obtain ⟨hs, hmn, hpp⟩ := hpre x
        have harm := cont_assemble_arm ell f j tau (Function.update v k x) k.val (hmn.trans hm)
        rw [timeKey_val, Function.update_self, hpp] at harm
        simp only [Yb, cb, mbar, rhat, hmn, hm, if_true, harm, hpp, hRR]
        rfl
      have hmain := lintegral_sample_le_one c.p hp _ (lower_mgf c.p R hp.1 hp.2
        (fun i => (RR_bounds hK hT ell hell u j tau hj htau f hf family hfamily k.val v i).1)
        (fun i => (RR_bounds hK hT ell hell u j tau hj htau f hf family hfamily k.val v i).2) hlam)
      refine le_trans (le_of_eq ?_) hmain
      congr 1; funext x; rw [hY x]
    · have : ∀ x, lam * Yb ell j tau f family k (Function.update v k x) -
          cb ell j tau f family lam k (Function.update v k x) = 0 := fun x => by
        have hm' : (cont ell j tau (assemble f v) k.val).main = true := by simpa using hm
        simp [Yb, cb, mbar, rhat, (hpre x).2.1, hm']
      simp_rw [this]; simp
  · push Not at hex
    have hR0 : ∀ w i, RR ell j tau f family k.val w i = 0 := by
      intro w i
      unfold RR
      rw [Finset.sum_eq_zero, mul_zero]
      intro J hJ; rw [if_neg (hex J hJ)]
    have : ∀ x, lam * Yb ell j tau f family k (Function.update v k x) -
        cb ell j tau f family lam k (Function.update v k x) = 0 := fun x => by
      simp only [Yb, cb, mbar, rhat, hR0]; split_ifs <;> simp
    simp_rw [this]; simp

end HStep
end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

theorem fin_range_sum {T : ℕ} (g : ℕ → ℝ) (n : ℕ) (hn : n ≤ T) :
    ∑ m ∈ Finset.univ.filter (· ≤ (⟨n, by omega⟩ : Fin (T + 1))), g m.val =
      ∑ t ∈ Finset.range (n + 1), g t := by
  rw [Finset.sum_filter]
  have : ∀ m : Fin (T + 1), (if m ≤ (⟨n, by omega⟩ : Fin (T + 1)) then g m.val else 0) =
      (fun t => if t ≤ n then g t else 0) m.val := by
    intro m; simp [Fin.le_def]
  rw [Finset.sum_congr rfl fun m _ => this m, Fin.sum_univ_eq_sum_range
    (fun t => if t ≤ n then g t else 0) (T + 1), ← Finset.sum_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem range_filter_sum {T : ℕ} (J : Dyad T) (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (e : ℕ → ℝ) :
    ∑ t ∈ Finset.range (n + 1), (if Q t ∧ t ∈ rounds J then e t else 0) =
      ∑ t ∈ (rounds J).filter (fun t => t ≤ n ∧ Q t), e t := by
  rw [← Finset.sum_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3, h1⟩

theorem dot_estimate {K T : ℕ} (c : Choice K T) (o : ℝ) (J : Dyad T) :
    dot c.state.q (estimate c o J) = c.state.q c.arm * o / (c.p c.arm + c.state.rates J) := by
  unfold dot estimate
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem gamma_term {K : ℕ} (p q l : Fin K → ℝ) (hq : simplex q) (hp : ∀ i, 0 < p i)
    (hqp : ∀ i, q i ≤ 2 * p i) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1) (r α : ℝ) (hr : 0 < r)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    α * (dot q l - ∑ i, p i * (q i * l i / (p i + r))) ≤ min ((K : ℝ) * r) α := by
  have hd : dot q l - ∑ i, p i * (q i * l i / (p i + r)) = ∑ i, q i * l i * r / (p i + r) := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : p i + r ≠ 0 := by linarith [hp i]
    field_simp; ring
  rw [hd]
  have hb1 : ∀ i, q i * l i * r / (p i + r) ≤ q i := by
    intro i
    rw [div_le_iff₀ (by linarith [hp i])]
    have := hq.1 i
    nlinarith [hl i, hp i, mul_nonneg this (sub_nonneg.mpr (hl i).2)]
  have hb2 : ∀ i, q i * l i * r / (p i + r) ≤ 2 * r := by
    intro i
    rw [div_le_iff₀ (by linarith [hp i])]
    have := hq.1 i
    have h1 : q i * l i ≤ 2 * p i := by nlinarith [hl i, hqp i]
    nlinarith [hp i]
  apply le_min
  · have : ∑ i, q i * l i * r / (p i + r) ≤ ∑ i, 2 * r := Finset.sum_le_sum fun i _ => hb2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 := mul_le_mul_of_nonneg_left this hα.le
    have h2 : 0 ≤ (1 / 2 - α) * (K * r) := mul_nonneg (by linarith) (mul_nonneg hK0 hr.le)
    nlinarith
  · have : ∑ i, q i * l i * r / (p i + r) ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => hb1 i
    rw [hq.2] at this
    nlinarith

section Path
variable {K T : ℕ} [NeZero K]

theorem rhat_sum (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (v : ChallengeSeed T) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), rhat ell j tau f family t v =
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false),
        dot (cont ell j tau (assemble f v) t).state.q
          (estimate (cont ell j tau (assemble f v) t)
            (ell t (cont ell j tau (assemble f v) t).arm) J) := by
  have hterm : ∀ t, rhat ell j tau f family t v = alpha T * ∑ J ∈ family,
      (if (cont ell j tau (assemble f v) t).main = false ∧ t ∈ rounds J then
        dot (cont ell j tau (assemble f v) t).state.q
          (estimate (cont ell j tau (assemble f v) t)
            (ell t (cont ell j tau (assemble f v) t).arm) J) else 0) := by
    intro t
    unfold rhat RR
    by_cases hm : (cont ell j tau (assemble f v) t).main = false
    · simp only [hm, true_and, if_true, dot_estimate]
    · simp only [hm, Bool.true_eq_false, false_and, if_false, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  exact range_filter_sum J n _ _

theorem mbar_sum (ell : LossTable K) (j tau : ℕ) (f : FixedSeeds T) (family : Finset (Dyad T))
    (v : ChallengeSeed T) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), mbar ell j tau f family t v =
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false),
        ∑ i, (cont ell j tau (assemble f v) t).p i *
          ((cont ell j tau (assemble f v) t).state.q i * ell t i /
            ((cont ell j tau (assemble f v) t).p i +
              (cont ell j tau (assemble f v) t).state.rates J)) := by
  have hterm : ∀ t, mbar ell j tau f family t v = alpha T * ∑ J ∈ family,
      (if (cont ell j tau (assemble f v) t).main = false ∧ t ∈ rounds J then
        ∑ i, (cont ell j tau (assemble f v) t).p i *
          ((cont ell j tau (assemble f v) t).state.q i * ell t i /
            ((cont ell j tau (assemble f v) t).p i +
              (cont ell j tau (assemble f v) t).state.rates J)) else 0) := by
    intro t
    unfold mbar
    by_cases hm : (cont ell j tau (assemble f v) t).main = false
    · simp only [hm, true_and, if_true]; rw [mbar_alt]
    · simp only [hm, Bool.true_eq_false, false_and, if_false, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  exact range_filter_sum J n _ _

end Path
end SwitchingRegret.Dyadic.A4

namespace SwitchingRegret.Dyadic.A4
open SwitchingRegret.Dyadic

section Final
variable {K T : ℕ} [NeZero K]
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
    (u : ℕ → Fin K) (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family)
include hK hT hell hj htau hf hfamily

theorem pathwise (ε : ℝ) (he : 0 < ε) (he1 : ε < 1 / 2) (v : ChallengeSeed T)
    (h1 : ∀ J ∈ family, ∀ n' : Fin (T + 1),
      ∑ m ∈ Finset.univ.filter (· ≤ n'), Yn ell u j tau f J m v ≤
        Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J))
    (h2 : ∀ n' : Fin (T + 1), ∑ m ∈ Finset.univ.filter (· ≤ n'), Yb ell j tau f family m v ≤
        2 * alpha T * Real.sqrt (T * Real.log (1 / ε)))
    (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    ¬ (familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / ε) -
        Gamma K T j tau (assemble f v) - 2 * alpha T * Real.sqrt (T * Real.log (1 / ε)) -
        alpha T * Real.log (1 / ε) > estimatedAdvantage ell u j tau (assemble f v) family n) := by
  have hnT : n ≤ T := (Finset.mem_Icc.mp hn).2
  set c : ℕ → Choice K T := fun t => cont ell j tau (assemble f v) t with hc
  set RJ : Dyad T → Finset ℕ := fun J => (rounds J).filter
    (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false) with hRJ
  have hcf := constants_facts hK hT
  have hL9 : (9 : ℝ) ≤ L T := by exact_mod_cast hcf.2.2.2.1
  have hal : 0 < alpha T := by unfold alpha; positivity
  have hal2 : alpha T ≤ 1 / 2 := by
    unfold alpha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ he]; linarith)
  -- the main-learner estimate
  have hY2 := h2 ⟨n, by omega⟩
  rw [show (∑ m ∈ Finset.univ.filter (· ≤ (⟨n, by omega⟩ : Fin (T + 1))),
      Yb ell j tau f family m v) = ∑ t ∈ Finset.range (n + 1),
        (mbar ell j tau f family t v - rhat ell j tau f family t v) from
      fin_range_sum (fun t => mbar ell j tau f family t v - rhat ell j tau f family t v) n hnT,
    Finset.sum_sub_distrib, rhat_sum, mbar_sum] at hY2
  -- Gamma bound
  have hG : alpha T * ∑ J ∈ family, ∑ t ∈ RJ J, dot (c t).state.q (ell t) -
      alpha T * ∑ J ∈ family, ∑ t ∈ RJ J, ∑ i, (c t).p i *
        ((c t).state.q i * ell t i / ((c t).p i + (c t).state.rates J)) ≤
      Gamma K T j tau (assemble f v) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc _ ≤ ∑ J ∈ family, ((rounds J).card : ℝ) *
            min ((K : ℝ) * intervalRate K T j (assemble f v) J) (alpha T) := by
          refine Finset.sum_le_sum fun J hJ => ?_
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          calc _ ≤ ∑ t ∈ RJ J, min ((K : ℝ) * intervalRate K T j (assemble f v) J) (alpha T) := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htJ : t ∈ rounds J := (Finset.mem_filter.mp ht).1
                obtain ⟨-, hp, hq, hppos, hqp, hr, hrpos, hl⟩ :=
                  round_facts hK hT ell hell u j tau hj htau f hf family hfamily v J hJ t htJ
                rw [← mul_sub]
                have := gamma_term (c t).p (c t).state.q (ell t) hq hppos hqp hl _ _ hrpos hal hal2
                rw [hr] at this ⊢
                exact this
            _ = ((RJ J).card : ℝ) * min ((K : ℝ) * intervalRate K T j (assemble f v) J) (alpha T) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((rounds J).card : ℝ) * min ((K : ℝ) * intervalRate K T j (assemble f v) J) (alpha T) := by
                apply mul_le_mul_of_nonneg_right _ (le_min (by
                    have : 0 < intervalRate K T j (assemble f v) J := by
                      show 0 < alpha T * eta K T j / f.rates J
                      exact div_pos (mul_pos hal (hcf.2.2.2.2.2.1 j)) (hf.2 J).1
                    positivity) hal.le)
                exact_mod_cast Finset.card_filter_le _ _
      _ ≤ Gamma K T j tau (assemble f v) := by
          unfold Gamma
          apply Finset.sum_le_sum_of_subset_of_nonneg hfamily.1
          intro J _ _
          apply mul_nonneg (Nat.cast_nonneg _)
          apply le_min _ hal.le
          have : 0 < intervalRate K T j (assemble f v) J := by
            show 0 < alpha T * eta K T j / f.rates J
            exact div_pos (mul_pos hal (hcf.2.2.2.2.2.1 j)) (hf.2 J).1
          positivity
  -- Neu bound per interval
  have hN : ∀ J ∈ family, ∑ t ∈ RJ J, estimate (c t) (ell t (c t).arm) J (u (first J)) ≤
      ∑ t ∈ RJ J, ell t (u (first J)) +
        Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J) := by
    intro J hJ
    have h := h1 J hJ ⟨n, by omega⟩
    rw [show (∑ m ∈ Finset.univ.filter (· ≤ (⟨n, by omega⟩ : Fin (T + 1))),
        Yn ell u j tau f J m v) = ∑ t ∈ Finset.range (n + 1),
          (if (cont ell j tau (assemble f v) t).main = false ∧ t ∈ rounds J then
            estimate (cont ell j tau (assemble f v) t)
              (ell t (cont ell j tau (assemble f v) t).arm) J (u (first J)) - ell t (u (first J))
          else 0) from fin_range_sum (fun t => if (cont ell j tau (assemble f v) t).main = false ∧
            t ∈ rounds J then estimate (cont ell j tau (assemble f v) t)
              (ell t (cont ell j tau (assemble f v) t).arm) J (u (first J)) - ell t (u (first J))
          else 0) n hnT, range_filter_sum, Finset.sum_sub_distrib] at h
    linarith
  have hNsum : alpha T * ∑ J ∈ family, ∑ t ∈ RJ J,
      estimate (c t) (ell t (c t).arm) J (u (first J)) ≤
      alpha T * ∑ J ∈ family, ∑ t ∈ RJ J, ell t (u (first J)) +
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / ε) := by
    unfold armPenalty
    calc alpha T * ∑ J ∈ family, ∑ t ∈ RJ J, estimate (c t) (ell t (c t).arm) J (u (first J))
        ≤ alpha T * ∑ J ∈ family, (∑ t ∈ RJ J, ell t (u (first J)) +
            Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hN) hal.le
      _ = _ := by
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum (s := family)
            (f := fun J => Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J))]
          congr 1
          refine Finset.sum_congr rfl fun J _ => ?_
          show alpha T * (Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J)) =
            alpha T / (alpha T * eta K T j / f.rates J) * Real.log (2 * (T : ℝ) * K / ε)
          ring
  have hE : estimatedAdvantage ell u j tau (assemble f v) family n =
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false),
        dot (cont ell j tau (assemble f v) t).state.q
          (estimate (cont ell j tau (assemble f v) t)
            (ell t (cont ell j tau (assemble f v) t).arm) J) -
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false),
        estimate (cont ell j tau (assemble f v) t)
            (ell t (cont ell j tau (assemble f v) t).arm) J (u (first J)) := by
    unfold estimatedAdvantage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hF : familyAdvantage ell u j tau (assemble f v) family n =
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false),
        dot (cont ell j tau (assemble f v) t).state.q (ell t) -
      alpha T * ∑ J ∈ family, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau (assemble f v) t).main = false), ell t (u (first J)) := by
    unfold familyAdvantage advantage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_sub_distrib]
  simp only [hc, hRJ] at hG hNsum
  rw [hE, hF]
  have : 0 < alpha T * Real.log (1 / ε) := mul_pos hal hlog
  intro hcon
  linarith

end Final
end SwitchingRegret.Dyadic.A4

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.A4 in
theorem solution {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1 / 2) :
    (challengeLaw T) {v | ∃ n ∈ Finset.Icc tau T,
      familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / ε) -
        Gamma K T j tau (assemble f v) - 2 * alpha T * Real.sqrt (T * Real.log (1 / ε)) -
        alpha T * Real.log (1 / ε) > estimatedAdvantage ell u j tau (assemble f v) family n}
      ≤ ENNReal.ofReal (2 * ε) := by
  have hcf := constants_facts hK hT
  have hL9 : (9 : ℝ) ≤ L T := by exact_mod_cast hcf.2.2.2.1
  have hal : 0 < alpha T := by unfold alpha; positivity
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ he]; linarith)
  have hlamJ : ∀ J, 0 < alpha T * eta K T j / f.rates J := fun J =>
    div_pos (mul_pos hal (hcf.2.2.2.2.2.1 j)) (hf.2 J).1
  let bJ : Dyad T → ℝ := fun J => Real.log (2 * (T : ℝ) * K / ε) / (alpha T * eta K T j / f.rates J)
  let E1 : Dyad T → Set (ChallengeSeed T) := fun J => {v | ∃ n' : Fin (T + 1),
    bJ J < ∑ m ∈ Finset.univ.filter (· ≤ n'), Yn ell u j tau f J m v}
  let lam2 : ℝ := Real.sqrt (Real.log (1 / ε) / T) / alpha T
  let b2 : ℝ := 2 * alpha T * Real.sqrt (T * Real.log (1 / ε))
  let E2 : Set (ChallengeSeed T) := {v | ∃ n' : Fin (T + 1),
    b2 < ∑ m ∈ Finset.univ.filter (· ≤ n'), Yb ell j tau f family m v}
  have hsub : {v | ∃ n ∈ Finset.Icc tau T,
      familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / ε) -
        Gamma K T j tau (assemble f v) - 2 * alpha T * Real.sqrt (T * Real.log (1 / ε)) -
        alpha T * Real.log (1 / ε) > estimatedAdvantage ell u j tau (assemble f v) family n} ⊆
      (⋃ J ∈ family, E1 J) ∪ E2 := by
    rintro v ⟨n, hn, hbad⟩
    by_contra hv
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hv
    obtain ⟨hv1, hv2⟩ := hv
    refine pathwise hK hT ell hell u j tau hj htau f hf family hfamily ε he he1 v ?_ ?_ n hn hbad
    · intro J hJ n'
      have := hv1 J hJ
      simp only [E1, Set.mem_ofPred_eq, not_exists, not_lt] at this
      exact this n'
    · intro n'
      simp only [E2, Set.mem_ofPred_eq, not_exists, not_lt] at hv2
      exact hv2 n'
  have hE1 : ∀ J ∈ family, challengeLaw T (E1 J) ≤ ENNReal.ofReal (ε / (2 * T * K)) := by
    intro J hJ
    have h := maximal_bound uniform01 (Yn ell u j tau f J) (fun _ _ => 0)
      (fun k => Yn_measurable ell u j tau f J k) (fun _ => measurable_const)
      (fun k v v' h => Yn_adapt ell u j tau f J k v v' h) (fun _ _ _ _ => rfl)
      (fun _ _ => le_rfl) 0 (fun _ => by simp) _ (hlamJ J)
      (fun k v => Yn_step hK hT ell hell u j tau hj htau f hf family hfamily J hJ k v) (bJ J)
    refine le_trans h (le_of_eq ?_)
    congr 1
    have hx : 0 < 2 * (T : ℝ) * K / ε := by positivity
    simp only [bJ]
    rw [mul_div_cancel₀ _ (hlamJ J).ne', zero_sub, Real.exp_neg, Real.exp_log hx]
    field_simp
  have hE2 : challengeLaw T E2 ≤ ENNReal.ofReal ε := by
    have hs0 : 0 ≤ Real.sqrt (Real.log (1 / ε) / T) := Real.sqrt_nonneg _
    have hlam2 : 0 < lam2 := div_pos (Real.sqrt_pos.mpr (div_pos hlog hTpos)) hal
    have h := maximal_bound uniform01 (Yb ell j tau f family) (cb ell j tau f family lam2)
      (fun k => by
        unfold Yb; exact (mbar_measurable ell j tau f family k.val).sub
          (rhat_measurable ell j tau f family k.val))
      (fun k => by unfold cb; exact (mbar_measurable ell j tau f family k.val).const_mul _)
      (fun k v v' h => Yb_adapt ell j tau f family k v v' h)
      (fun k v v' h => cb_adapt ell j tau f family lam2 k v v' h)
      (fun k v => by
        unfold cb
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hal.le)
          (mbar_bounds hK hT ell hell u j tau hj htau f hf family hfamily k.val v).1)
      (lam2 ^ 2 * alpha T * (alpha T * T))
      (fun v => by
        rw [Fin.sum_univ_succ]
        simp only [cb, Fin.val_zero, mbar_zero, mul_zero, zero_add]
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hal.le)
        calc ∑ i : Fin T, mbar ell j tau f family (Fin.succ i).val v ≤ ∑ _i : Fin T, alpha T :=
              Finset.sum_le_sum fun i _ =>
                (mbar_bounds hK hT ell hell u j tau hj htau f hf family hfamily _ v).2
          _ = alpha T * T := by simp [mul_comm])
      lam2 hlam2
      (fun k v => Yb_step hK hT ell hell u j tau hj htau f hf family hfamily lam2 hlam2.le k v) b2
    refine le_trans h (le_of_eq ?_)
    congr 1
    have hC : lam2 ^ 2 * alpha T * (alpha T * T) = Real.log (1 / ε) := by
      simp only [lam2]
      rw [div_pow, Real.sq_sqrt (div_nonneg hlog.le hTpos.le)]
      field_simp
    have hB : lam2 * b2 = 2 * Real.log (1 / ε) := by
      simp only [lam2, b2]
      have : Real.sqrt (Real.log (1 / ε) / T) * Real.sqrt (T * Real.log (1 / ε)) =
          Real.log (1 / ε) := by
        rw [← Real.sqrt_mul (div_nonneg hlog.le hTpos.le)]
        rw [show Real.log (1 / ε) / T * (T * Real.log (1 / ε)) = Real.log (1 / ε) * Real.log (1 / ε) by
          field_simp]
        exact Real.sqrt_mul_self hlog.le
      calc Real.sqrt (Real.log (1 / ε) / T) / alpha T * (2 * alpha T * Real.sqrt (T * Real.log (1 / ε)))
          = 2 * (Real.sqrt (Real.log (1 / ε) / T) * Real.sqrt (T * Real.log (1 / ε))) *
              (alpha T / alpha T) := by ring
        _ = 2 * Real.log (1 / ε) := by rw [div_self hal.ne', this]; ring
    rw [hC, hB, show Real.log (1 / ε) - 2 * Real.log (1 / ε) = -Real.log (1 / ε) by ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    simp
  have hcard : (family.card : ℝ) ≤ 2 * T := by
    have h1 : family ⊆ dyadics T := fun J hJ => (Finset.mem_filter.mp (hfamily.1 hJ)).1
    have h2 := (dyadic_counts T (by omega)).1
    exact_mod_cast (Finset.card_le_card h1).trans h2
  calc challengeLaw T _ ≤ challengeLaw T ((⋃ J ∈ family, E1 J) ∪ E2) := measure_mono hsub
    _ ≤ challengeLaw T (⋃ J ∈ family, E1 J) + challengeLaw T E2 := measure_union_le _ _
    _ ≤ ∑ J ∈ family, challengeLaw T (E1 J) + challengeLaw T E2 :=
        add_le_add (measure_biUnion_finset_le _ _) le_rfl
    _ ≤ ∑ J ∈ family, ENNReal.ofReal (ε / (2 * T * K)) + ENNReal.ofReal ε :=
        add_le_add (Finset.sum_le_sum hE1) hE2
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
        refine add_le_add ?_ le_rfl
        rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]
        apply ENNReal.ofReal_le_ofReal
        rw [nsmul_eq_mul]
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
        calc (family.card : ℝ) * (ε / (2 * T * K)) ≤ (2 * T) * (ε / (2 * T * K)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ε / K := by field_simp
          _ ≤ ε := div_le_self he.le hK1
    _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add he.le he.le]; ring_nf
