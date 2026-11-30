-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:19.21934+00:00
-- url     : https://prove2.me/submissions/1370f809-034e-4b86-b4a9-ae7e1a064a54

import Theorems.hex_b1.hex_17.Thm_SwitchingRegret_Dyadic_seq_mgf
import Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.A3

theorem stateAfter_succ {K T : ℕ} [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (restart : Bool) (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
          (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
          (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

theorem choose_congr {K T : ℕ} [NeZero K] (s : State K T) (t : ℕ) (xi xi' : EpochSeed T)
    (hr : ∀ J, xi (.inr (.inr (.inr J))) = xi' (.inr (.inr (.inr J))))
    (hb : xi (.inl (timeKey T t)) = xi' (.inl (timeKey T t)))
    (hm : xi (.inr (.inl (timeKey T t))) = xi' (.inr (.inl (timeKey T t))))
    (hc : xi (.inr (.inr (.inl (timeKey T t)))) = xi' (.inr (.inr (.inl (timeKey T t))))) :
    choose s t xi = choose s t xi' := by
  have h1 : launch s t xi = launch s t xi' := by
    simp only [launch, intervalRate, rateSeed, hr]
  unfold choose
  rw [h1]
  simp only [mainRound, mainSeed, chalSeed, hb, hm, hc]
  rfl

theorem meas_assemble {T : ℕ} (f : FixedSeeds T) :
    Measurable (fun v : ChallengeSeed T => assemble f v) := by
  rw [measurable_pi_iff]
  intro k
  rcases k with t | t | t | J
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply t
  · exact measurable_const

theorem local_state {K T : ℕ} [NeZero K] (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v v' : ChallengeSeed T) (n : ℕ) (hn : n ≤ T)
    (h : ∀ m : Fin (T + 1), m.val ≤ n → v m = v' m) :
    stateAfter ell (fun _ => assemble f v) false tau j n =
      stateAfter ell (fun _ => assemble f v') false tau j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAfter_succ, stateAfter_succ, ih (by omega) (fun m hm => h m (by omega))]
    have hc : choose (stateAfter ell (fun _ => assemble f v') false tau j n) (n + 1) (assemble f v)
        = choose (stateAfter ell (fun _ => assemble f v') false tau j n) (n + 1) (assemble f v') := by
      apply choose_congr
      · intro J; rfl
      · rfl
      · rfl
      · show v (timeKey T (n + 1)) = v' (timeKey T (n + 1))
        apply h
        simp only [timeKey]
        exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.mod_le _ _))
    simp only [hc]


theorem L1 {p r a : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    r * (a / (p * (p + r))) ≤ a / p := by
  have hpr : 0 < p + r := by linarith
  rw [show r * (a / (p * (p + r))) = (a / p) * (r / (p + r)) by field_simp]
  have : r / (p + r) ≤ 1 := by rw [div_le_one hpr]; linarith
  have : 0 ≤ a / p := div_nonneg ha hp.le
  nlinarith

theorem L2 {p r b : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    r * (b / (2 * (p + r) ^ 2)) ≤ b / (8 * p) := by
  have hpr : 0 < p + r := by linarith
  rw [show r * (b / (2 * (p + r) ^ 2)) = b * (r / (2 * (p + r) ^ 2)) by ring,
    show b / (8 * p) = b * (1 / (8 * p)) by ring]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p - r)]

theorem L3a {p r a α : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (ha : 0 ≤ a) (hα : 0 ≤ α) :
    α * (p * (r * (a / (p * (p + r))))) ≤ α * a := by
  have hpr : 0 < p + r := by linarith
  rw [show p * (r * (a / (p * (p + r)))) = a * (r / (p + r)) by field_simp]
  have : r / (p + r) ≤ 1 := by rw [div_le_one hpr]; linarith
  have : 0 ≤ α * a := mul_nonneg hα ha
  nlinarith

theorem L3b {p r a α : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (ha : 0 ≤ a) (hα : 0 ≤ α) (hap : α * a ≤ p) :
    α * (p * (r * (a / (p * (p + r))))) ≤ r := by
  have hpr : 0 < p + r := by linarith
  rw [show α * (p * (r * (a / (p * (p + r))))) = r * ((α * a) / (p + r)) by field_simp]
  have : (α * a) / (p + r) ≤ 1 := by rw [div_le_one hpr]; linarith
  nlinarith

theorem L4a {p r b α : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    α * (p * (r * (b / (2 * (p + r) ^ 2)))) ≤ α * b / 8 := by
  have hpr : 0 < p + r := by linarith
  rw [show α * (p * (r * (b / (2 * (p + r) ^ 2)))) = (α * b) * (p * r / (2 * (p + r) ^ 2)) by ring,
    show α * b / 8 = (α * b) * (1 / 8) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hα hb)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p - r)]

theorem L4b {p r b α : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hb : 0 ≤ b) (hα : 0 ≤ α) (hbp : α * b ≤ p) :
    α * (p * (r * (b / (2 * (p + r) ^ 2)))) ≤ r / 2 := by
  have hpr : 0 < p + r := by linarith
  rw [show α * (p * (r * (b / (2 * (p + r) ^ 2)))) = r * ((α * b) * p / (2 * (p + r) ^ 2)) by ring]
  have : (α * b) * p / (2 * (p + r) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (α * b) * p ≤ p * p := mul_le_mul_of_nonneg_right hbp hp.le
    nlinarith
  nlinarith

theorem dbound {K T : ℕ} (A : Finset (Dyad T)) (α : ℝ) (hα : 0 ≤ α) (q p : Vec K)
    (x : Dyad T → Vec K) (r : Dyad T → ℝ)
    (hp : ∀ i, 0 < p i) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hx : ∀ J i, 0 ≤ x J i)
    (hm : ∀ J, mass (x J) ≤ 1) (hr : ∀ J ∈ A, 0 ≤ r J)
    (hmix : ∀ i, α * ∑ J ∈ A, ((1 - mass (x J)) * q i + x J i) ≤ p i) :
    (∀ i, 0 ≤ α * ∑ J ∈ A, r J * (x J i / (p i * (p i + r J)) +
        ((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)) ∧
      α * ∑ J ∈ A, r J * (x J i / (p i * (p i + r J)) +
        ((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)) ≤ 9 / 8) ∧
    ∑ i, p i * (α * ∑ J ∈ A, r J * (x J i / (p i * (p i + r J)) +
        ((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2))) ≤
      3 / 2 * ∑ J ∈ A, min ((K : ℝ) * r J) α := by
  have hw : ∀ J i, 0 ≤ (1 - mass (x J)) * q i + x J i := fun J i =>
    add_nonneg (mul_nonneg (by linarith [hm J]) (hq0 i)) (hx J i)
  have hsingle : ∀ i, ∀ J ∈ A, α * ((1 - mass (x J)) * q i + x J i) ≤ p i := by
    intro i J hJ
    refine le_trans ?_ (hmix i)
    apply mul_le_mul_of_nonneg_left _ hα
    exact Finset.single_le_sum (f := fun J => (1 - mass (x J)) * q i + x J i)
      (fun J _ => hw J i) hJ
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · apply mul_nonneg hα
    apply Finset.sum_nonneg
    intro J hJ
    have := hr J hJ
    have := hp i
    have := hx J i
    have := hw J i
    positivity
  · have h1 : ∀ J ∈ A, r J * (x J i / (p i * (p i + r J)) +
        ((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)) ≤
        (9 / 8) * (((1 - mass (x J)) * q i + x J i) / p i) := by
      intro J hJ
      rw [mul_add]
      have e1 := L1 (hp i) (hr J hJ) (hx J i)
      have e2 := L2 (hp i) (hr J hJ) (hw J i)
      have : x J i / p i ≤ ((1 - mass (x J)) * q i + x J i) / p i := by
        apply div_le_div_of_nonneg_right _ (hp i).le
        linarith [mul_nonneg (by linarith [hm J] : (0:ℝ) ≤ 1 - mass (x J)) (hq0 i)]
      have : ((1 - mass (x J)) * q i + x J i) / (8 * p i) =
          (1/8) * (((1 - mass (x J)) * q i + x J i) / p i) := by field_simp
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, ← Finset.sum_div] at h2
    have h3 : α * ((∑ J ∈ A, ((1 - mass (x J)) * q i + x J i)) / p i) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (hp i)]; exact hmix i
    calc _ ≤ α * (9 / 8 * ((∑ J ∈ A, ((1 - mass (x J)) * q i + x J i)) / p i)) :=
          mul_le_mul_of_nonneg_left h2 hα
      _ = 9 / 8 * (α * ((∑ J ∈ A, ((1 - mass (x J)) * q i + x J i)) / p i)) := by ring
      _ ≤ 9 / 8 := by linarith
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro J hJ
    have hrJ := hr J hJ
    have hsplit : ∀ i, p i * (α * (r J * (x J i / (p i * (p i + r J)) +
        ((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)))) =
        α * (p i * (r J * (x J i / (p i * (p i + r J))))) +
          α * (p i * (r J * (((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)))) := by
      intro i; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hxw : ∀ i, α * x J i ≤ p i := fun i => by
      refine le_trans ?_ (hsingle i J hJ)
      apply mul_le_mul_of_nonneg_left _ hα
      linarith [mul_nonneg (by linarith [hm J] : (0:ℝ) ≤ 1 - mass (x J)) (hq0 i)]
    have hwsum : ∑ i, ((1 - mass (x J)) * q i + x J i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq1]; simp [mass]
    have a1 : ∑ i, α * (p i * (r J * (x J i / (p i * (p i + r J))))) ≤ α := by
      calc _ ≤ ∑ i, α * x J i := Finset.sum_le_sum fun i _ => L3a (hp i) hrJ (hx J i) hα
        _ = α * mass (x J) := by rw [← Finset.mul_sum]; rfl
        _ ≤ α := by nlinarith [hm J]
    have a2 : ∑ i, α * (p i * (r J * (x J i / (p i * (p i + r J))))) ≤ K * r J := by
      calc _ ≤ ∑ _i : Fin K, r J := Finset.sum_le_sum fun i _ => L3b (hp i) hrJ (hx J i) hα (hxw i)
        _ = K * r J := by simp
    have b1 : ∑ i, α * (p i * (r J * (((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)))) ≤
        α / 8 := by
      calc _ ≤ ∑ i, α * ((1 - mass (x J)) * q i + x J i) / 8 :=
            Finset.sum_le_sum fun i _ => L4a (hp i) hrJ (hw J i) hα
        _ = α / 8 := by rw [← Finset.sum_div, ← Finset.mul_sum, hwsum, mul_one]
    have b2 : ∑ i, α * (p i * (r J * (((1 - mass (x J)) * q i + x J i) / (2 * (p i + r J) ^ 2)))) ≤
        K * r J / 2 := by
      calc _ ≤ ∑ _i : Fin K, r J / 2 :=
            Finset.sum_le_sum fun i _ => L4b (hp i) hrJ (hw J i) hα (hsingle i J hJ)
        _ = K * r J / 2 := by simp; ring
    rcases le_total ((K : ℝ) * r J) α with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

noncomputable def dT {K T : ℕ} (c : Choice K T) (i : Fin K) : ℝ :=
  alpha T * ∑ J ∈ c.state.active, c.state.rates J *
    (c.state.x J i / (c.p i * (c.p i + c.state.rates J)) +
      ((1 - mass (c.state.x J)) * c.state.q i + c.state.x J i) / (2 * (c.p i + c.state.rates J) ^ 2))

theorem denom_eq {K T : ℕ} (c : Choice K T) :
    denominatorTerm c = if c.main then 0 else dT c c.arm := rfl

theorem cont_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) :
    cont ell j tau xi t = choose (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi := rfl

theorem timeKey_eq {T t : ℕ} (k : Fin (T + 1)) (hk : k.val = t) : timeKey T t = k := by
  apply Fin.ext; simp only [timeKey]; rw [← hk]; exact Nat.mod_eq_of_lt k.isLt

theorem cont_local {K T : ℕ} [NeZero K] (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v v' : ChallengeSeed T) (t : ℕ) (ht : t ≤ T)
    (h : ∀ m : Fin (T + 1), m.val ≤ t → v m = v' m) :
    cont ell j tau (assemble f v) t = cont ell j tau (assemble f v') t := by
  rw [cont_eq, cont_eq, local_state ell f j tau v v' (t - 1) (by omega)
    (fun m hm => h m (by omega))]
  apply choose_congr
  · intro J; rfl
  · rfl
  · rfl
  · show v (timeKey T t) = v' (timeKey T t)
    apply h; simp only [timeKey]; exact Nat.mod_le _ _

theorem cont_update_facts {K T : ℕ} [NeZero K] (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v : ChallengeSeed T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : Fin (T + 1)) (hk : k.val = t)
    (x : ℝ) :
    (cont ell j tau (assemble f (Function.update v k x)) t).state =
        (cont ell j tau (assemble f v) t).state ∧
      (cont ell j tau (assemble f (Function.update v k x)) t).main =
        (cont ell j tau (assemble f v) t).main ∧
      (cont ell j tau (assemble f (Function.update v k x)) t).p =
        (cont ell j tau (assemble f v) t).p ∧
      ((cont ell j tau (assemble f v) t).main = false →
        (cont ell j tau (assemble f (Function.update v k x)) t).arm =
          sample (cont ell j tau (assemble f v) t).p x) := by
  rw [cont_eq, cont_eq, local_state ell f j tau (Function.update v k x) v (t - 1) (by omega)
    (fun m hm => by rw [Function.update_of_ne]; intro hmk; rw [hmk] at hm; omega)]
  have hchal : chalSeed (assemble f (Function.update v k x)) t = x := by
    show Function.update v k x (timeKey T t) = x
    rw [timeKey_eq k hk, Function.update_self]
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have h' : mainRound (assemble f (Function.update v k x)) t = false := h
  set s0 := stateAfter ell (fun _ => assemble f v) false tau j (t - 1)
  have hp : (choose s0 t (assemble f (Function.update v k x))).p = (choose s0 t (assemble f v)).p := rfl
  show sample (choose s0 t (assemble f (Function.update v k x))).p
    (if mainRound (assemble f (Function.update v k x)) t then
      mainSeed (assemble f (Function.update v k x)) t else
    chalSeed (assemble f (Function.update v k x)) t) = _
  rw [hp, h', hchal]
  simp

theorem dT_congr {K T : ℕ} (c c' : Choice K T) (hs : c.state = c'.state) (hp : c.p = c'.p)
    (i : Fin K) : dT c i = dT c' i := by
  simp only [dT, hs, hp]

theorem D_update {K T : ℕ} [NeZero K] (ell : LossTable K) (f : FixedSeeds T) (j tau : ℕ)
    (v : ChallengeSeed T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (k : Fin (T + 1)) (hk : k.val = t)
    (x : ℝ) :
    denominatorTerm (cont ell j tau (assemble f (Function.update v k x)) t) =
      if (cont ell j tau (assemble f v) t).main then 0
      else dT (cont ell j tau (assemble f v) t) (sample (cont ell j tau (assemble f v) t).p x) := by
  obtain ⟨h1, h2, h3, h4⟩ := cont_update_facts ell f j tau v t ht1 htT k hk x
  rw [denom_eq, h2]
  cases hm : (cont ell j tau (assemble f v) t).main
  · simp only [Bool.false_eq_true, if_false]
    rw [h4 hm]; exact dT_congr _ _ h1 h3 _
  · simp

instance uniform01_prob : IsProbabilityMeasure uniform01 := ⟨by simp [uniform01]⟩

theorem exp_le_one_add_two {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 9 / 8) : Real.exp d ≤ 1 + 2 * d := by
  have he : Real.exp (9 / 8) ≤ 13 / 4 := by
    have h18 : Real.exp (1 / 8) ≤ 8 / 7 := by
      have := Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ] at this
      linarith
    have : Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) := by rw [← Real.exp_add]; norm_num
    rw [this]
    have := Real.exp_one_lt_d9
    have h0 : 0 < Real.exp (1/8) := Real.exp_pos _
    nlinarith
  set θ := d / (9 / 8) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by norm_num)]; exact h1
  have hconv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (9/8 : ℝ))
    (by linarith : (0:ℝ) ≤ 1 - θ) hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hd : θ * (9 / 8) = d := by rw [hθ]; field_simp
  rw [hd] at hconv
  have : θ * Real.exp (9 / 8) ≤ θ * (13 / 4) := mul_le_mul_of_nonneg_left he hθ0
  nlinarith

theorem real_step {K : ℕ} (p d : Fin K → ℝ) (nu : ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 9 / 8) (hpd : ∑ i, p i * d i ≤ nu) :
    ∑ i, Real.exp (d i - 2 * nu) * p i ≤ 1 := by
  have h1 : ∀ i, Real.exp (d i - 2 * nu) * p i ≤ Real.exp (-(2 * nu)) * (p i + 2 * (p i * d i)) := by
    intro i
    rw [sub_eq_add_neg, Real.exp_add]
    have := exp_le_one_add_two (hd i).1 (hd i).2
    have hpos := Real.exp_pos (-(2 * nu))
    have : Real.exp (d i) * p i ≤ (1 + 2 * d i) * p i := mul_le_mul_of_nonneg_right this (hp i)
    nlinarith
  calc _ ≤ ∑ i, Real.exp (-(2 * nu)) * (p i + 2 * (p i * d i)) := Finset.sum_le_sum fun i _ => h1 i
    _ = Real.exp (-(2 * nu)) * (1 + 2 * ∑ i, p i * d i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    _ ≤ Real.exp (-(2 * nu)) * (1 + 2 * nu) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; linarith
    _ ≤ 1 := by
        have := Real.add_one_le_exp (2 * nu)
        rw [Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith

theorem denomSum_succ {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (t : ℕ) (ht : tau ≤ t) (ht1 : 1 ≤ t) :
    denominatorSum ell j tau xi t =
      denominatorSum ell j tau xi (t - 1) + denominatorTerm (cont ell j tau xi t) := by
  unfold denominatorSum
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

theorem step_facts {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (v : ChallengeSeed T) (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    let c := cont ell j tau (assemble f v) t
    simplex c.p ∧ (∀ i, 0 < c.p i) ∧
    (c.main = false → (∀ i, 0 ≤ dT c i ∧ dT c i ≤ 9 / 8) ∧
      ∑ i, c.p i * dT c i ≤ 3 / 2 * ∑ J ∈ (future T tau).filter (fun J => first J ≤ t ∧ t ≤ last J),
        min ((K : ℝ) * (alpha T * eta K T j / f.rates J)) (alpha T)) := by
  intro c
  obtain ⟨_, _, hqs, hqlb, hps, hq2p, hact, hrates, hxpos, hmass, _, hmix, _, _⟩ :=
    cont_invariants hK hT ell hell j tau hj htau (assemble f v) t ht
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hppos : ∀ i, 0 < c.p i := by
    intro i
    have h1 := hqlb i
    have h2 := hq2p i
    have : 0 < 1 / ((K : ℝ) * T) := by positivity
    linarith
  refine ⟨hps, hppos, fun hmain => ?_⟩
  have hα : 0 ≤ alpha T := by unfold alpha; positivity
  have heta : 0 ≤ eta K T j := by unfold eta; positivity
  have hr : ∀ J ∈ c.state.active, 0 ≤ c.state.rates J := by
    intro J hJ
    rw [hrates J hJ]
    show 0 ≤ alpha T * eta K T j / f.rates J
    have := (hf.2 J).1
    positivity
  obtain ⟨hb1, hb2⟩ := dbound c.state.active (alpha T) hα c.state.q c.p c.state.x c.state.rates
    hppos hqs.1 hqs.2 (fun J i => (hxpos J i).le) (fun J => (hmass J).le) hr (hmix hmain)
  refine ⟨hb1, le_trans hb2 (le_of_eq ?_)⟩
  congr 1
  have hset : c.state.active = (future T tau).filter (fun J => first J ≤ t ∧ t ≤ last J) := by
    ext J; rw [hact J, Finset.mem_filter]
  rw [hset]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [hrates J (by rw [hset]; exact hJ)]
  rfl

end SwitchingRegret.Dyadic.A3

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.A3

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    (challengeLaw T) {v | ∃ n ∈ Finset.Icc tau T,
      3 * Gamma K T j tau (assemble f v) + (3 / 2 : ℝ) * Real.log (1 / ε) <
        denominatorSum ell j tau (assemble f v) n} ≤ ENNReal.ofReal ε := by
  classical
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.1 htau).1
  have htauT : tau ≤ T := (Finset.mem_Icc.1 htau).2
  set m : Dyad T → ℝ := fun J => min ((K : ℝ) * (alpha T * eta K T j / f.rates J)) (alpha T) with hm
  have hα : 0 ≤ alpha T := by unfold alpha; positivity
  have heta : 0 ≤ eta K T j := by unfold eta; positivity
  have hm0 : ∀ J, 0 ≤ m J := by
    intro J; have := (hf.2 J).1; simp only [hm]; apply le_min _ hα; positivity
  set nu : ℕ → ℝ := fun t => 3 / 2 * ∑ J ∈ (future T tau).filter (fun J => first J ≤ t ∧ t ≤ last J),
    m J with hnu_def
  have hnu0 : ∀ t, 0 ≤ nu t := fun t => by
    simp only [hnu_def]; have := Finset.sum_nonneg (fun J (_ : J ∈ (future T tau).filter
      (fun J => first J ≤ t ∧ t ≤ last J)) => hm0 J); positivity
  set G : ℝ := ∑ J ∈ future T tau, ((rounds J).card : ℝ) * m J with hG_def
  have hG : ∀ v, Gamma K T j tau (assemble f v) = G := fun v => rfl
  set D : ℕ → ChallengeSeed T → ℝ := fun t v => denominatorTerm (cont ell j tau (assemble f v) t)
    with hD_def
  have hDnn : ∀ v, ∀ t ∈ Finset.Icc tau T, 0 ≤ D t v := by
    intro v t ht
    obtain ⟨_, _, hb⟩ := step_facts hK hT ell hell j tau hj htau f hf v t ht
    simp only [hD_def, denom_eq]
    cases hmain : (cont ell j tau (assemble f v) t).main
    · simp only [Bool.false_eq_true, if_false]; exact ((hb hmain).1 _).1
    · simp
  have hDmeas : ∀ t ∈ Finset.Icc tau T, Measurable (D t) := by
    intro t ht
    have ht' := Finset.mem_Icc.1 ht
    obtain ⟨-, -, -, -, -, -, -, -, -, hds, -⟩ := cont_measurable (T := T) ell (fun _ => 0) j tau
    have : D t = fun v => denominatorSum ell j tau (assemble f v) t -
        denominatorSum ell j tau (assemble f v) (t - 1) := by
      funext v; simp only [hD_def]; rw [denomSum_succ ell j tau _ t ht'.1 (by omega)]; ring
    rw [this]
    exact ((hds t).comp (meas_assemble f)).sub ((hds (t - 1)).comp (meas_assemble f))
  set X : Fin (T + 1) → ChallengeSeed T → ℝ := fun k v =>
    if k.val ∈ Finset.Icc tau T then D k.val v - 2 * nu k.val else 0 with hX_def
  have hXmeas : ∀ k, Measurable (X k) := by
    intro k; simp only [hX_def]
    split_ifs with hk
    · exact (hDmeas _ hk).sub measurable_const
    · exact measurable_const
  have hadapt : ∀ k (ω ω' : Fin (T + 1) → ℝ), (∀ m, m ≤ k → ω m = ω' m) → X k ω = X k ω' := by
    intro k ω ω' h
    simp only [hX_def, hD_def]
    split_ifs with hk
    · rw [cont_local ell f j tau ω ω' k.val (Finset.mem_Icc.1 hk).2
        (fun m' hm' => h m' (Fin.le_def.2 hm'))]
    · rfl
  have hstep : ∀ k (ω : Fin (T + 1) → ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (X k (Function.update ω k x))) ∂uniform01 ≤ 1 := by
    intro k ω
    by_cases hk : k.val ∈ Finset.Icc tau T
    · have hk' := Finset.mem_Icc.1 hk
      have hX : ∀ x, X k (Function.update ω k x) = D k.val (Function.update ω k x) - 2 * nu k.val := by
        intro x; simp only [hX_def, hk, if_true]
      simp_rw [hX]
      simp only [hD_def]
      simp_rw [D_update ell f j tau ω k.val (by omega) hk'.2 k rfl]
      set c0 := cont ell j tau (assemble f ω) k.val
      obtain ⟨hps, hppos, hb⟩ := step_facts hK hT ell hell j tau hj htau f hf ω k.val hk
      cases hmain : c0.main
      · simp only [Bool.false_eq_true, if_false]
        obtain ⟨hd, hpd⟩ := hb hmain
        have hsm : Measurable (sample (K := K) c0.p) :=
          sample_spec.1.comp (measurable_const.prodMk measurable_id)
        rw [show (∫⁻ x, ENNReal.ofReal (Real.exp (dT c0 (sample c0.p x) - 2 * nu k.val)) ∂uniform01) =
            ∫⁻ i, ENNReal.ofReal (Real.exp (dT c0 i - 2 * nu k.val)) ∂(Measure.map (sample c0.p) uniform01)
            from (lintegral_map (f := fun i => ENNReal.ofReal (Real.exp (dT c0 i - 2 * nu k.val)))
              (measurable_of_finite _) hsm).symm, lintegral_fintype]
        have hlaw : ∀ i, (Measure.map (sample c0.p) uniform01) {i} = ENNReal.ofReal (c0.p i) := by
          intro i
          rw [Measure.map_apply hsm (measurableSet_singleton i)]
          exact sample_spec.2 c0.p hps i
        simp_rw [hlaw]
        rw [show ∑ i, ENNReal.ofReal (Real.exp (dT c0 i - 2 * nu k.val)) * ENNReal.ofReal (c0.p i) =
            ENNReal.ofReal (∑ i, Real.exp (dT c0 i - 2 * nu k.val) * c0.p i) by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (hppos i).le)]
          apply Finset.sum_congr rfl; intro i _
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]]
        rw [ENNReal.ofReal_le_one]
        exact real_step c0.p (dT c0) (nu k.val) (fun i => (hppos i).le) hps.2 hd hpd
      · simp only [if_true]
        rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        linarith [hnu0 k.val]
    · simp only [hX_def, hk, if_false, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
        measure_univ, mul_one, le_refl]
  have hmgf := seq_mgf uniform01 X hXmeas hadapt hstep
  have hsumX : ∀ v, ∑ k, X k v =
      denominatorSum ell j tau (assemble f v) T - 2 * ∑ t ∈ Finset.Icc tau T, nu t := by
    intro v
    simp only [hX_def]
    rw [Fin.sum_univ_eq_sum_range (fun t => if t ∈ Finset.Icc tau T then D t v - 2 * nu t else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.2 (by
        intro t ht; rw [Finset.mem_range]; have := (Finset.mem_Icc.1 ht).2; omega),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hnusum : ∑ t ∈ Finset.Icc tau T, nu t ≤ 3 / 2 * G := by
    simp only [hnu_def, hG_def]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro J _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hm0 J)
    exact_mod_cast Finset.card_le_card (fun t ht => by
      rw [Finset.mem_filter] at ht; simp only [rounds, Finset.mem_Icc]; exact ht.2)
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ he]; linarith)
  have hsub : {v | ∃ n ∈ Finset.Icc tau T,
      3 * Gamma K T j tau (assemble f v) + (3 / 2 : ℝ) * Real.log (1 / ε) <
        denominatorSum ell j tau (assemble f v) n} ⊆
      {v | ENNReal.ofReal (1 / ε) ≤ ENNReal.ofReal (Real.exp (∑ k, X k v))} := by
    intro v ⟨n, hn, hlt⟩
    rw [hG] at hlt
    have hmono : denominatorSum ell j tau (assemble f v) n ≤ denominatorSum ell j tau (assemble f v) T := by
      unfold denominatorSum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht; simp only [Finset.mem_Icc] at ht hn ⊢; omega
      · intro t ht _; exact hDnn v t ht
    show ENNReal.ofReal (1 / ε) ≤ ENNReal.ofReal (Real.exp (∑ k, X k v))
    apply ENNReal.ofReal_le_ofReal
    rw [hsumX v, ← Real.exp_log (by positivity : (0:ℝ) < 1 / ε)]
    apply Real.exp_le_exp.2
    linarith
  calc (challengeLaw T) _ ≤ (challengeLaw T)
        {v | ENNReal.ofReal (1 / ε) ≤ ENNReal.ofReal (Real.exp (∑ k, X k v))} := measure_mono hsub
    _ ≤ (∫⁻ v, ENNReal.ofReal (Real.exp (∑ k, X k v)) ∂challengeLaw T) / ENNReal.ofReal (1 / ε) := by
        apply meas_ge_le_lintegral_div
        · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (Finset.measurable_sum _ fun k _ => hXmeas k))).aemeasurable
        · simp [he]
        · simp
    _ ≤ 1 / ENNReal.ofReal (1 / ε) := ENNReal.div_le_div_right hmgf _
    _ = ENNReal.ofReal ε := by
        rw [one_div (ENNReal.ofReal _), ← ENNReal.ofReal_inv_of_pos (by positivity)]
        simp
