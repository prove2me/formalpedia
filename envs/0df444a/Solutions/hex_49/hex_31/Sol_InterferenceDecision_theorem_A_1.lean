-- Prove2me | solution 1 for InterferenceDecision.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:52:32.57298+00:00
-- url     : https://prove2.me/submissions/71602ed6-28fe-4ddd-b3ab-23a68b3a48eb

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB
import Theorems.hex_19.hex_a5.Thm_InterferenceDecision_fmc_lln_irred
import Theorems.hex_2f.hex_13.Thm_InterferenceDecision_fmc_mart_clt
import Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2
import Theorems.hex_4f.hex_d2.Thm_InterferenceDecision_conv_inLaw_mul
import Theorems.hex_80.hex_42.Thm_InterferenceDecision_conv_inLaw_congr

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix

namespace A1p
open InterferenceDecision
open InterferenceDecision

/-! ## Matrix facts -/

section mat
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma pow_nonneg' (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma pow_mono' (A B : Matrix S S ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) (n : ℕ) :
    ∀ i j, (B ^ n) i j ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; exact le_rfl
  | succ n ih =>
    intro i j; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul (ih i k) (hBA k j) (hB k j) (le_trans (pow_nonneg' B hB n i k) (ih i k))

lemma exists_pos_of_stoch (P : Matrix S S ℝ) (hP : IsStochastic P) (x : S) : ∃ y, 0 < P x y := by
  by_contra h
  push Not at h
  have : ∑ y, P x y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hP.1 x y)
  rw [hP.2 x] at this; norm_num at this

end mat

/-! ## The joint chain of states and assignments -/

section joint
variable {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)

/-- The kernel of the joint chain `(X_i, Z_i)`. -/
def J : Matrix (S × Bool) (S × Bool) ℝ :=
  Matrix.of fun p q => E.Pz p.2 p.1 q.1 * bernPmf a q.2

lemma bern_sum (z : Bool → ℝ) : ∑ w, bernPmf a w * z w = a * z true + (1 - a) * z false := by
  simp [bernPmf]

lemma Pa_apply (x y : S) : E.Pa a x y = a * E.P1 x y + (1 - a) * E.P0 x y := by
  simp [MarkovAB.Pa]

lemma sum_bern_Pz (y y' : S) : ∑ w, bernPmf a w * E.Pz w y y' = E.Pa a y y' := by
  rw [bern_sum, Pa_apply]; simp [MarkovAB.Pz]

lemma J_pow (n : ℕ) (p q : S × Bool) :
    (J E a ^ (n + 1)) p q = (E.Pz p.2 * E.Pa a ^ n) p.1 q.1 * bernPmf a q.2 := by
  induction n generalizing q with
  | zero => simp [J]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [ih]
    simp only [J, Matrix.of_apply]
    rw [pow_succ, ← mul_assoc, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_bern_Pz E a y q.1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

variable {E a}

lemma Pa_stoch (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsStochastic (E.Pa a) := by
  obtain ⟨_, h0, h1, _, _⟩ := hE
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Pa_apply]
    have := h1.1 x y; have := h0.1 x y
    nlinarith
  · simp only [Pa_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2 x, h0.2 x]; ring

lemma Pz_stoch (hE : E.Valid) (z : Bool) : IsStochastic (E.Pz z) := by
  obtain ⟨_, h0, h1, _, _⟩ := hE
  cases z <;> simpa [MarkovAB.Pz]

lemma bern_pos (ha0 : 0 < a) (ha1 : a < 1) (z : Bool) : 0 < bernPmf a z := by
  cases z <;> simp [bernPmf] <;> linarith

lemma Pa_irred (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsIrreducible (E.Pa a) := by
  obtain ⟨_, h0, h1, _, hi1⟩ := hE
  intro x x'
  obtain ⟨n, hn⟩ := hi1 x x'
  refine ⟨n, lt_of_lt_of_le ?_ (pow_mono' (E.Pa a) (a • E.P1) ?_ ?_ n x x')⟩
  · rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; positivity
  · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ha0.le (h1.1 i j)
  · intro i j; simp only [Matrix.smul_apply, smul_eq_mul, Pa_apply]
    have := h0.1 i j; nlinarith

lemma J_stoch (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsStochastic (J E a) := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · simp only [J, Matrix.of_apply]
    exact mul_nonneg ((Pz_stoch hE p.2).1 _ _) (bern_pos ha0 ha1 _).le
  · simp only [J, Matrix.of_apply, Fintype.sum_prod_type, ← Finset.mul_sum]
    have : ∑ w : Bool, bernPmf a w = 1 := by simp [bernPmf]
    simp only [this, mul_one, (Pz_stoch hE p.2).2]

lemma J_irred (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsIrreducible (J E a) := by
  intro p q
  obtain ⟨y, hy⟩ := exists_pos_of_stoch _ (Pz_stoch hE p.2) p.1
  obtain ⟨m, hm⟩ := Pa_irred hE ha0 ha1 y q.1
  refine ⟨m + 1, ?_⟩
  rw [J_pow]
  refine mul_pos ?_ (bern_pos ha0 ha1 _)
  rw [Matrix.mul_apply]
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ E.Pz p.2 p.1 k * (E.Pa a ^ m) k q.1 := fun k _ =>
    mul_nonneg ((Pz_stoch hE p.2).1 _ _) (pow_nonneg' _ (Pa_stoch hE ha0 ha1).1 m k q.1)
  exact lt_of_lt_of_le (mul_pos hy hm) (Finset.single_le_sum hnn (Finset.mem_univ y))

/-- The product stationary law `φ_a ⊗ Bernoulli(a)`. -/
def psi (φ : S → ℝ) : S × Bool → ℝ := fun p => φ p.1 * bernPmf a p.2

lemma psi_stat (ha0 : 0 < a) (ha1 : a < 1) (φ : S → ℝ) (hφ : IsStationaryDist (E.Pa a) φ) :
    IsStationaryDist (J E a) (psi (a := a) φ) := by
  obtain ⟨h0, h1, h2⟩ := hφ
  refine ⟨fun p => mul_nonneg (h0 _) (bern_pos ha0 ha1 _).le, ?_, fun q => ?_⟩
  · simp only [psi, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp [bernPmf, h1]
  · simp only [psi, J, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← h2 q.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_bern_Pz E a x q.1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end joint

/-! ## Generic finite-law helpers -/

section generic
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ≃ X) (w : X → ℝ) (w' : Y → ℝ)
    (hw : ∀ y, w (e y) = w' y) (E : X → Prop) : probOf w E = probOf w' (fun y => E (e y)) := by
  classical
  unfold probOf
  rw [← Equiv.sum_comp e]
  simp only [hw]

lemma convInProb_equiv {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (w : ∀ N, Ω N → ℝ)
    (w' : ∀ N, Ω' N → ℝ) (e : ∀ N, Ω' N ≃ Ω N) (hw : ∀ N s, w N (e N s) = w' N s)
    (f : ∀ N, Ω N → ℝ) (c : ℝ) (h : ConvInProb w' (fun N s => f N (e N s)) c) :
    ConvInProb w f c := by
  intro ε hε
  have := h ε hε
  simpa only [probOf_equiv (e _) (w _) (w' _) (hw _)] using this

lemma convInProb_eventually (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (c : ℝ)
    (hfg : ∀ N, 0 < N → ∀ ω, f N ω = g N ω) (h : ConvInProb w f c) : ConvInProb w g c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [hfg N hN]

lemma convInProb_const' (w : ∀ N, Ω N → ℝ) : ConvInProb w (fun N _ => 1 / (N : ℝ)) 0 := by
  classical
  intro ε hε
  have hd : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hd) ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N0] with N hN
  have h1 := hN0 N hN
  rw [Real.dist_eq, sub_zero] at h1
  unfold probOf
  symm
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg]; rw [sub_zero]; exact not_lt.2 h1.le

/-- `G(t,u,v,e) = (v − u²/t)/(t(t − e))`: one arm of `N·V̂ar_N` in terms of sample averages. -/
noncomputable def G (t u v e : ℝ) : ℝ := (v - u ^ 2 / t) / (t * (t - e))

lemma convInProb_G (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (t u v : ∀ N, Ω N → ℝ)
    (t0 u0 v0 : ℝ) (ht0 : t0 ≠ 0) (ht : ConvInProb w t t0) (hu : ConvInProb w u u0)
    (hv : ConvInProb w v v0) :
    ConvInProb w (fun N ω => G (t N ω) (u N ω) (v N ω) (1 / (N : ℝ))) (G t0 u0 v0 0) := by
  have h1 := conv_inProb_comp2 w hw0 t u t0 u0 (fun x y => y ^ 2 / x)
    (show ContinuousAt (fun p : ℝ × ℝ => p.2 ^ 2 / p.1) (t0, u0) from
      ContinuousAt.div (continuous_snd.pow 2).continuousAt continuous_fst.continuousAt ht0) ht hu
  have h2 := conv_inProb_comp2 w hw0 v _ v0 _ (fun x y => x - y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 - p.2) _ from
      (continuous_fst.sub continuous_snd).continuousAt) hv h1
  have h3 := conv_inProb_comp2 w hw0 t _ t0 0 (fun x y => x * (x - y))
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 * (p.1 - p.2)) _ from
      (continuous_fst.mul (continuous_fst.sub continuous_snd)).continuousAt) ht
    (convInProb_const' w)
  have h4 := conv_inProb_comp2 w hw0 _ _ _ _ (fun x y => x / y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) _ from
      ContinuousAt.div continuous_fst.continuousAt continuous_snd.continuousAt
        (by simp only [sub_zero]; exact mul_ne_zero ht0 ht0)) h2 h3
  exact h4

lemma convInProb_add (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ)
    (c d : ℝ) (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => f N ω + g N ω) (c + d) :=
  conv_inProb_comp2 w hw0 f g c d (fun x y => x + y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 + p.2) _ from
      (continuous_fst.add continuous_snd).continuousAt) hf hg

end generic

/-! ## Algebra of one arm of `V̂ar_N` -/

lemma alg (N n U W : ℝ) (hN : 0 < N) :
    N * ((W - 2 * (U / n) * U + (U / n) ^ 2 * n) / (n * (n - 1))) =
      G (n / N) (U / N) (W / N) (1 / N) := by
  unfold G
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hn1 : n = 1
  · subst hn1; simp
  have hn1' : n - 1 ≠ 0 := sub_ne_zero.2 hn1
  have hN' : N ≠ 0 := hN.ne'
  rw [show n / N - 1 / N = (n - 1) / N by ring]
  field_simp
  ring

lemma arm {N : ℕ} (hN : 0 < N) (c Y : Fin N → ℝ) :
    (N : ℝ) * ((∑ i, c i * (Y i - (∑ i, c i * Y i) / (∑ i, c i)) ^ 2) /
        ((∑ i, c i) * ((∑ i, c i) - 1))) =
      G ((∑ i, c i) / N) ((∑ i, c i * Y i) / N) ((∑ i, c i * Y i ^ 2) / N) (1 / N) := by
  have hexp : ∑ i, c i * (Y i - (∑ i, c i * Y i) / (∑ i, c i)) ^ 2 =
      (∑ i, c i * Y i ^ 2) - 2 * ((∑ i, c i * Y i) / (∑ i, c i)) * (∑ i, c i * Y i) +
        ((∑ i, c i * Y i) / (∑ i, c i)) ^ 2 * (∑ i, c i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hexp]
  exact alg _ _ _ _ (by exact_mod_cast hN)

lemma nTreat_eq {N : ℕ} (ζ : Fin N → Bool) : (nTreat ζ : ℝ) = ∑ i, zr (ζ i) := by
  unfold nTreat; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nCtrl_eq {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = ∑ i, (1 - zr (ζ i)) := by
  unfold nCtrl; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma varHat_eq {N : ℕ} (hN : 0 < N) (Z : Fin N → Bool) (Y : Fin N → ℝ) :
    (N : ℝ) * varHat Z Y =
      G ((∑ i, zr (Z i)) / N) ((∑ i, zr (Z i) * Y i) / N) ((∑ i, zr (Z i) * Y i ^ 2) / N) (1 / N) +
      G ((∑ i, (1 - zr (Z i))) / N) ((∑ i, (1 - zr (Z i)) * Y i) / N)
        ((∑ i, (1 - zr (Z i)) * Y i ^ 2) / N) (1 / N) := by
  rw [← arm hN, ← arm hN, ← mul_add]
  unfold varHat ybar1 ybar0
  rw [nTreat_eq, nCtrl_eq]

/-! ## Transport of the trajectory law to the joint chain -/

section traj
variable {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)

/-- `(Fin N → S × Bool) ≃ Outcome S N`. -/
def eqv (N : ℕ) : (Fin N → S × Bool) ≃ MarkovAB.Outcome S N where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv s := rfl
  right_inv p := rfl

/-- Initial law of the joint chain. -/
def nu (μ : S → ℝ) : S × Bool → ℝ := fun p => μ p.1 * bernPmf a p.2

/-- The path weight of the joint chain. -/
noncomputable def pw (μ : S → ℝ) (N : ℕ) (s : Fin N → S × Bool) : ℝ :=
  (if h : 0 < N then nu a μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then J E a (s i) (s ⟨i + 1, h⟩) else 1

lemma traj_eq (μ : S → ℝ) (N : ℕ) (s : Fin N → S × Bool) :
    E.trajWeight a μ N (eqv N s) = pw E a μ N s := by
  cases N with
  | zero => simp [MarkovAB.trajWeight, pw, bernWeight]
  | succ n =>
    simp only [MarkovAB.trajWeight, pw, nu, J, Matrix.of_apply, eqv, Equiv.coe_fn_mk,
      dif_pos (Nat.succ_pos n), bernWeight]
    have split : (∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then
          E.Pz (s i).2 (s i).1 (s ⟨i + 1, h⟩).1 * bernPmf a (s ⟨i + 1, h⟩).2 else 1) =
        (∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then
          E.Pz (s i).2 (s i).1 (s ⟨i + 1, h⟩).1 else 1) *
        ∏ i : Fin (n + 1), (if h : (i : ℕ) + 1 < n + 1 then bernPmf a (s ⟨i + 1, h⟩).2 else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hb : bernPmf a (s 0).2 * ∏ i : Fin (n + 1),
        (if h : (i : ℕ) + 1 < n + 1 then bernPmf a (s ⟨i + 1, h⟩).2 else 1) =
        ∏ i : Fin (n + 1), bernPmf a (s i).2 := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have h1 : ∀ i : Fin n, (if h : ((Fin.castSucc i : Fin (n + 1)) : ℕ) + 1 < n + 1 then
          bernPmf a (s ⟨(Fin.castSucc i : ℕ) + 1, h⟩).2 else 1) = bernPmf a (s i.succ).2 :=
        fun i => by rw [dif_pos (by simp)]; rfl
      simp only [h1]
      rw [dif_neg (by simp), mul_one]
    rw [split, ← hb]
    show μ (s ⟨0, _⟩).1 * _ * _ = _
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0]
    ring

end traj

lemma V_eq {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)
    (h1 : ∑ x, E.phiA a x = 1) (z : Bool) :
    E.V a z = (∑ x, E.phiA a x * E.g x z ^ 2) - (∑ x, E.phiA a x * E.g x z) ^ 2 := by
  unfold MarkovAB.V MarkovAB.meanA
  have : ∀ x, E.phiA a x * (E.g x z - ∑ x', E.phiA a x' * E.g x' z) ^ 2 =
      E.phiA a x * E.g x z ^ 2 - 2 * (∑ x', E.phiA a x' * E.g x' z) * (E.phiA a x * E.g x z) +
        (∑ x', E.phiA a x' * E.g x' z) ^ 2 * E.phiA a x := fun x => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

lemma G_val (t m s : ℝ) (ht : t ≠ 0) : G t (t * m) (t * s) 0 = (s - m ^ 2) / t := by
  unfold G; field_simp; ring

lemma pw_nonneg {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) (N : ℕ) (s : Fin N → S × Bool) :
    0 ≤ pw E a μ N s := by
  unfold pw
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact mul_nonneg (hμ.1 _) (bern_pos ha0 ha1 _).le
    · norm_num
  · split_ifs
    · exact (J_stoch hE ha0 ha1).1 _ _
    · norm_num

section irr
variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Powers of a stochastic matrix -/

theorem pow_stoch {T : Matrix S S ℝ} (hT : IsStochastic T) (n : ℕ) : IsStochastic (T ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 _ _) (hT.1 _ _)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hT.2, mul_one]
      exact ih.2 x

theorem inv_pow {T : Matrix S S ℝ} {φ : S → ℝ} (hφ : ∀ x', ∑ x, φ x * T x x' = φ x') (n : ℕ) :
    ∀ x', ∑ x, φ x * (T ^ n) x x' = φ x' := by
  induction n with
  | zero => intro x'; simp [Matrix.one_apply]
  | succ n ih =>
    intro x'
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
    exact hφ x'

theorem harm_pow {T : Matrix S S ℝ} {u : S → ℝ} (hu : T *ᵥ u = u) (n : ℕ) : (T ^ n) *ᵥ u = u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hu]

/-- Harmonic functions of an irreducible stochastic matrix are constant. -/
theorem harm_const [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {u : S → ℝ} (hu : T *ᵥ u = u) : ∀ y, u y = u (Classical.arbitrary S) := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have key : ∀ y, u y = u x0 := by
    intro y
    obtain ⟨n, hn⟩ := hirr x0 y
    have hP := pow_stoch hT n
    have h1 : u x0 = ∑ z, (T ^ n) x0 z * u z := by
      have := congrFun (harm_pow hu n) x0
      rw [← this]; rfl
    have h2 : ∑ z, (T ^ n) x0 z * (u x0 - u z) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul]
      linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (hP.1 x0 z) (sub_nonneg.2 (hx0 z (Finset.mem_univ _))))).1 h2 y
      (Finset.mem_univ _)
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hn.ne'
    · linarith
  intro y; rw [key y, key (Classical.arbitrary S)]

/-! ### Invariant vectors -/

/-- If `v T = v` then `|v| T = |v|`. -/
theorem abs_inv {T : Matrix S S ℝ} (hT : IsStochastic T) {v : S → ℝ}
    (hv : ∀ x', ∑ x, v x * T x x' = v x') : ∀ x', ∑ x, |v x| * T x x' = |v x'| := by
  have hle : ∀ x', |v x'| ≤ ∑ x, |v x| * T x x' := by
    intro x'
    rw [← hv x']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (hT.1 x x')]
  have hsum : ∑ x', (∑ x, |v x| * T x x' - |v x'|) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hT.2, mul_one]; ring
  intro x'
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.2 (hle y))).1 hsum x'
    (Finset.mem_univ _)
  linarith

theorem pos_spread {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hv : ∀ x', ∑ x, v x * T x x' = v x') {x : S}
    (hx : 0 < v x) : ∀ y, 0 < v y := by
  intro y
  obtain ⟨n, hn⟩ := hirr x y
  rw [← inv_pow hv n y]
  have hP := pow_stoch hT n
  calc 0 < v x * (T ^ n) x y := mul_pos hx hn
    _ ≤ ∑ z, v z * (T ^ n) z y :=
      Finset.single_le_sum (f := fun z => v z * (T ^ n) z y)
        (fun z _ => mul_nonneg (hv0 z) (hP.1 z y)) (Finset.mem_univ x)

theorem exists_stat [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) :
    ∃ φ, IsStationaryDist T φ := by
  have hdet : (1 - T).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => ?_, ?_⟩
    · have := congrFun h (Classical.arbitrary S); simp at this
    · funext x
      simp [Matrix.sub_mulVec, Matrix.mulVec, dotProduct, Matrix.one_apply, hT.2 x]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hinv : ∀ x', ∑ x, v x * T x x' = v x' := by
    intro x'
    have := congrFun hv x'
    simp only [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct] at this
    linarith
  have ha := abs_inv hT hinv
  obtain ⟨x0, hx0⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hpos : 0 < ∑ x, |v x| :=
    lt_of_lt_of_le (abs_pos.2 hx0)
      (Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x0))
  refine ⟨fun x => |v x| / ∑ y, |v y|, fun x => by positivity, ?_, fun x' => ?_⟩
  · rw [← Finset.sum_div]; exact div_self hpos.ne'
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ha]

theorem stat_unique [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {φ ψ : S → ℝ} (hφ : IsStationaryDist T φ) (hψ : IsStationaryDist T ψ) : φ = ψ := by
  set w : S → ℝ := fun x => φ x - ψ x with hw
  have hwinv : ∀ x', ∑ x, w x * T x x' = w x' := by
    intro x'; simp only [hw, sub_mul, Finset.sum_sub_distrib, hφ.2.2, hψ.2.2]
  have hwsum : ∑ x, w x = 0 := by simp [hw, Finset.sum_sub_distrib, hφ.2.1, hψ.2.1]
  -- the positive part is invariant
  have hpinv : ∀ x', ∑ x, ((|w x| + w x) / 2) * T x x' = (|w x'| + w x') / 2 := by
    intro x'
    simp only [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib,
      abs_inv hT hwinv, hwinv]
  have hnp : ∀ x, w x ≤ 0 := by
    intro x
    by_contra hx; push Not at hx
    have hp : 0 < (|w x| + w x) / 2 := by rw [abs_of_pos hx]; linarith
    have hall := pos_spread hT hirr (v := fun x => (|w x| + w x) / 2)
      (fun y => by have := neg_abs_le (w y); linarith) hpinv hp
    have : ∀ y, 0 < w y := by
      intro y
      have h := hall y
      by_contra hy; push Not at hy
      rw [abs_of_nonpos hy] at h; linarith
    have : 0 < ∑ y, w y := Finset.sum_pos (fun y _ => this y) Finset.univ_nonempty
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun x _ => hnp x)).1 hwsum
  funext x
  have := hz x (Finset.mem_univ _)
  simp only [hw] at this; linarith

/-- Solution of the Poisson equation `h − T h = g` when `φ · g = 0`. -/
theorem poisson [Nonempty S] {T : Matrix S S ℝ} (hT : IsStochastic T) (hirr : IsIrreducible T)
    {φ : S → ℝ} (hφ : IsStationaryDist T φ) (g : S → ℝ) (hg : ∑ x, φ x * g x = 0) :
    ∃ h : S → ℝ, ∀ x, h x - (T *ᵥ h) x = g x := by
  set A : Matrix S S ℝ := 1 - T + Matrix.of (fun (_ : S) y => φ y) with hA
  have hAv : ∀ u : S → ℝ, ∀ x, (A *ᵥ u) x = u x - (T *ᵥ u) x + ∑ y, φ y * u y := by
    intro u x
    simp [hA, Matrix.mulVec, dotProduct, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Matrix.one_apply]
  have hφA : ∀ u : S → ℝ, ∑ x, φ x * (A *ᵥ u) x = ∑ x, φ x * u x := by
    intro u
    simp only [hAv, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ x, φ x * (T *ᵥ u) x = ∑ y, φ y * u y := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hφ.2.2]
    rw [e1, ← Finset.sum_mul, hφ.2.1, one_mul]; ring
  have hdet : A.det ≠ 0 := by
    intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have hphiu : ∑ x, φ x * u x = 0 := by
      rw [← hφA u, hu]; simp
    have harm : T *ᵥ u = u := by
      funext x
      have := hAv u x
      rw [hu, hphiu] at this
      simp at this; linarith
    have hc := harm_const hT hirr harm
    apply hu0
    funext y
    have : ∑ x, φ x * u x = u (Classical.arbitrary S) := by
      simp_rw [hc, ← Finset.sum_mul, hφ.2.1, one_mul]
    rw [hc y, ← this, hphiu]; rfl
  refine ⟨A⁻¹ *ᵥ g, fun x => ?_⟩
  have hAh : A *ᵥ (A⁻¹ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have h0 : ∑ y, φ y * (A⁻¹ *ᵥ g) y = 0 := by rw [← hφA, hAh, hg]
  have := hAv (A⁻¹ *ᵥ g) x
  rw [hAh, h0] at this; linarith

/-! ### Path laws -/

/-- The path weight of `X₀, …, X_n` (`n + 1` states). -/
noncomputable def pwI (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) : ℝ :=
  μ (s 0) * ∏ j : Fin n, T (s (Fin.castSucc j)) (s (Fin.succ j))

theorem weight_eq (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) :
    ((if h : 0 < n + 1 then μ (s ⟨0, h⟩) else 1) *
      ∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then T (s i) (s ⟨i + 1, h⟩) else 1) =
      pwI μ T n s := by
  unfold pwI
  rw [dif_pos (Nat.succ_pos n), Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, dite_false, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos (by simp)]
  rfl

theorem sum_split {n : ℕ} (F : (Fin (n + 2) → S) → ℝ) :
    ∑ s, F s = ∑ s : Fin (n + 1) → S, ∑ x, F (Fin.snoc s x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem pwI_snoc (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) (x : S) :
    pwI μ T (n + 1) (Fin.snoc s x) = pwI μ T n s * T (s (Fin.last n)) x := by
  unfold pwI
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc s x : Fin (n + 2) → S) 0 = s 0 := by
    have : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  have : ∀ j : Fin n, (Fin.snoc s x : Fin (n + 2) → S) (Fin.succ (Fin.castSucc j)) = s (Fin.succ j) := by
    intro j
    rw [← Fin.castSucc_fin_succ, Fin.snoc_castSucc]
  simp only [this]
  ring

theorem pwI_nonneg {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ)
    (s : Fin (n + 1) → S) : 0 ≤ pwI μ T n s :=
  mul_nonneg (hμ.1 _) (Finset.prod_nonneg fun j _ => hT.1 _ _)

theorem pwI_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ) :
    ∑ s, pwI μ T n s = 1 := by
  induction n with
  | zero =>
    rw [← hμ.2]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ (fun s => ?_)
    simp [pwI]
  | succ n ih =>
    rw [sum_split]
    simp_rw [pwI_snoc, ← Finset.mul_sum, hT.2, mul_one]
    exact ih

end irr

section t42gen
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_nonneg {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E : X → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

lemma probOf_mono {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E F : X → Prop)
    (h : ∀ x, E x → F x) : probOf w E ≤ probOf w F := by
  classical
  unfold probOf
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x
  · simp [hE, h x hE]
  · simp only [hE, if_false]; split_ifs <;> simp [hw x]

lemma probOf_or_le {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E F : X → Prop) :
    probOf w (fun x => E x ∨ F x) ≤ probOf w E + probOf w F := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF, hw x]

lemma probOf_le_sum {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E : X → Prop) :
    probOf w E ≤ ∑ x, w x := by
  classical
  unfold probOf
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> simp [hw x]

lemma probOf_false {X : Type*} [Fintype X] (w : X → ℝ) : probOf w (fun _ => False) = 0 := by
  classical
  simp [probOf]

/-- Two statistics that agree outside events of vanishing probability have the same limit in
probability. -/
lemma convInProb_congr (w : ∀ N, Ω N → ℝ) (hw : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c : ℝ)
    (B : ∀ N, Ω N → Prop) (hfg : ∀ N ω, ¬ B N ω → f N ω = g N ω)
    (hB : Tendsto (fun N => probOf (w N) (B N)) atTop (𝓝 0)) (hf : ConvInProb w f c) :
    ConvInProb w g c := by
  intro ε hε
  have h1 := hf ε hε
  have hsum : Tendsto (fun N => probOf (w N) (fun ω => ε < |f N ω - c|) + probOf (w N) (B N))
      atTop (𝓝 0) := by simpa using h1.add hB
  refine squeeze_zero (fun N => probOf_nonneg _ (hw N) _) (fun N => ?_) hsum
  refine le_trans (probOf_mono _ (hw N) _ (fun ω => ε < |f N ω - c| ∨ B N ω) ?_)
    (probOf_or_le _ (hw N) _ _)
  intro ω hω
  by_cases hb : B N ω
  · exact Or.inr hb
  · left; rwa [hfg N ω hb]

lemma convInProb_const (w : ∀ N, Ω N → ℝ) (d : ℕ → ℝ) (c : ℝ) (hd : Tendsto d atTop (𝓝 c)) :
    ConvInProb w (fun N _ => d N) c := by
  intro ε hε
  have : ∀ᶠ N in atTop, |d N - c| < ε := by
    have := (Metric.tendsto_atTop.1 hd) ε hε
    obtain ⟨N0, hN0⟩ := this
    exact eventually_atTop.2 ⟨N0, fun N hN => by simpa [Real.dist_eq] using hN0 N hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with N hN
  have : (fun _ : Ω N => ε < |d N - c|) = fun _ => False := by
    funext _; simp only [eq_iff_iff, iff_false, not_lt]; exact hN.le
  rw [this, probOf_false]

/-- Expectation of a bounded function continuous at the limit point converges. -/
lemma tendsto_sum_of_convInProb (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω)
    (hw1 : ∀ N, ∑ ω, w N ω = 1) (f : ∀ N, Ω N → ℝ) (c : ℝ) (G : ℝ → ℝ) (hG : ContinuousAt G c)
    (B : ℝ) (hB : ∀ x, |G x| ≤ B) (hf : ConvInProb w f c) :
    Tendsto (fun N => ∑ ω, w N ω * G (f N ω)) atTop (𝓝 (G c)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hG (ε / 2) (by positivity)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hp := hf (δ / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hp) (ε / (4 * B + 4)) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have hP := hN0 N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOf_nonneg _ (hw0 N) _)] at hP
  rw [Real.dist_eq]
  have hrw : ∑ ω, w N ω * G (f N ω) - G c = ∑ ω, w N ω * (G (f N ω) - G c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1 N, one_mul]
  rw [hrw]
  calc |∑ ω, w N ω * (G (f N ω) - G c)| ≤ ∑ ω, |w N ω * (G (f N ω) - G c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (w N ω * (ε / 2) + (if δ / 2 < |f N ω - c| then w N ω else 0) * (2 * B)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw0 N ω)]
        have hGG : |G (f N ω) - G c| ≤ 2 * B := by
          calc |G (f N ω) - G c| ≤ |G (f N ω)| + |G c| := abs_sub _ _
            _ ≤ 2 * B := by linarith [hB (f N ω), hB c]
        by_cases hc : δ / 2 < |f N ω - c|
        · rw [if_pos hc]
          nlinarith [hw0 N ω, mul_le_mul_of_nonneg_left hGG (hw0 N ω)]
        · rw [if_neg hc, zero_mul, add_zero]
          push Not at hc
          have : dist (f N ω) c < δ := by rw [Real.dist_eq]; linarith
          have h2 := hδG this
          rw [Real.dist_eq] at h2
          exact mul_le_mul_of_nonneg_left h2.le (hw0 N ω)
    _ = ε / 2 + probOf (w N) (fun ω => δ / 2 < |f N ω - c|) * (2 * B) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1 N, one_mul]
        rfl
    _ < ε := by
        have : probOf (w N) (fun ω => δ / 2 < |f N ω - c|) * (2 * B) ≤
            ε / (4 * B + 4) * (2 * B) := mul_le_mul_of_nonneg_right hP.le (by linarith)
        have h3 : ε / (4 * B + 4) * (2 * B) < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

lemma convInLaw_congr_eventually (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (μ : Measure ℝ)
    (hf : ConvInLaw w f μ) (hfg : ∀ᶠ N in atTop, ∀ ω, f N ω = g N ω) : ConvInLaw w g μ := by
  intro h
  refine (hf h).congr' ?_
  filter_upwards [hfg] with N hN
  simp only [hN]

end t42gen

end A1p


open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix BoundedContinuousFunction

namespace A1p
open InterferenceDecision

section gen
variable {S' : Type*} [Fintype S'] [DecidableEq S']

/-- The path weight in the form used by the platform statements. -/
noncomputable def fw (μ : S' → ℝ) (T : Matrix S' S' ℝ) (N : ℕ) (s : Fin N → S') : ℝ :=
  (if hN : 0 < N then μ (s ⟨0, hN⟩) else 1) *
    ∏ i : Fin N, if hi : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, hi⟩) else 1

lemma fw_nonneg {μ : S' → ℝ} {T : Matrix S' S' ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T)
    (N : ℕ) (s : Fin N → S') : 0 ≤ fw μ T N s := by
  unfold fw
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact hμ.1 _
    · exact zero_le_one
  · split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

lemma fw_sum {μ : S' → ℝ} {T : Matrix S' S' ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T)
    (N : ℕ) : ∑ s, fw μ T N s = 1 := by
  cases N with
  | zero => simp [fw]
  | succ n =>
    rw [← pwI_sum hμ hT n]
    exact Finset.sum_congr rfl fun s _ => weight_eq μ T n s

/-- Conditional variance `T(h²) − (Th)²`. -/
noncomputable def cvar (T : Matrix S' S' ℝ) (h : S' → ℝ) (x : S') : ℝ :=
  ∑ x', T x x' * h x' ^ 2 - (∑ x', T x x' * h x') ^ 2

lemma cvar_eq (T : Matrix S' S' ℝ) (hT : IsStochastic T) (h : S' → ℝ) (x : S') :
    cvar T h x = ∑ x', T x x' * (h x' - ∑ y, T x y * h y) ^ 2 := by
  unfold cvar
  have e : ∀ m : ℝ, ∑ x', T x x' * (h x' - m) ^ 2 =
      ∑ x', T x x' * h x' ^ 2 - 2 * m * ∑ x', T x x' * h x' + m ^ 2 * ∑ x', T x x' := by
    intro m
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hT.2 x]; ring

lemma cvar_nonneg (T : Matrix S' S' ℝ) (hT : IsStochastic T) (h : S' → ℝ) (x : S') :
    0 ≤ cvar T h x := by
  rw [cvar_eq T hT]
  exact Finset.sum_nonneg fun x' _ => mul_nonneg (hT.1 x x') (sq_nonneg _)

/-- CLT for a function given in Poisson form `G = h − Th`. -/
lemma clt_centered [Nonempty S'] (T : Matrix S' S' ℝ) (hT : IsStochastic T)
    (hirr : IsIrreducible T) (μ : S' → ℝ) (hμ : IsProbVec μ) (G h : S' → ℝ)
    (hh : ∀ x, h x - (T *ᵥ h) x = G x) :
    ConvInLaw (fw μ T) (fun N s => (∑ i, G (s i)) / Real.sqrt N)
      (gaussianReal 0 (∑ x, stationaryDist T x * cvar T h x).toNNReal) := by
  have H := fmc_lln_irred T hT hirr μ hμ (cvar T h)
  have hσ : 0 ≤ ∑ x, stationaryDist T x * cvar T h x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (H.1.1 x) (cvar_nonneg T hT h x)
  have := fmc_mart_clt T hT μ hμ h _ hσ H.2.2
  have e : (fun (N : ℕ) (s : Fin N → S') => (∑ i, G (s i)) / Real.sqrt N) =
      fun (N : ℕ) (s : Fin N → S') => (∑ i, (h (s i) - ∑ x', T (s i) x' * h x')) / Real.sqrt N := by
    funext N s
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hh (s i)).symm
  rw [e]
  exact this

end gen

section conv
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma law_dirac_prob (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f : ∀ N, Ω N → ℝ)
    (hf : ConvInLaw w f (Measure.dirac 0)) : ConvInProb w f 0 := by
  classical
  intro ε hε
  have hb01 : ∀ x : ℝ, 0 ≤ min 1 (|x| / ε) ∧ min 1 (|x| / ε) ≤ 1 := fun x =>
    ⟨le_min zero_le_one (div_nonneg (abs_nonneg x) hε.le), min_le_left _ _⟩
  let hb : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (|x| / ε), continuous_const.min (continuous_abs.div_const ε)⟩ 1
    (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hb01 x, hb01 y])
  have h := hf hb
  have h0 : ∫ x, hb x ∂(Measure.dirac (0 : ℝ)) = 0 := by
    rw [integral_dirac]; simp [hb]
  rw [h0] at h
  refine squeeze_zero (fun N => probOf_nonneg _ (hw0 N) _) (fun N => ?_) h
  unfold probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hc
  · have : hb (f N ω) = 1 := by
      simp only [hb, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      simp only [sub_zero] at hc
      exact min_eq_left ((one_le_div hε).2 hc.le)
    rw [this, mul_one]
  · exact mul_nonneg (hw0 N ω) (hb01 _).1

lemma mul_to_zero (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (U R : ∀ N, Ω N → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hU : ConvInLaw w U μ)
    (hR : ConvInProb w R 0) : ConvInProb w (fun N ω => U N ω * R N ω) 0 := by
  have h := conv_inLaw_mul w U R hw0 hw1 μ 0 hU hR
  have e : μ.map (fun x => x * (0 : ℝ)) = Measure.dirac 0 := by
    simp only [mul_zero]; rw [Measure.map_const, measure_univ, one_smul]
  rw [e] at h
  exact law_dirac_prob w hw0 _ h

lemma convInLaw_equiv {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (w : ∀ N, Ω N → ℝ)
    (w' : ∀ N, Ω' N → ℝ) (e : ∀ N, Ω' N ≃ Ω N) (hw : ∀ N s, w N (e N s) = w' N s)
    (f : ∀ N, Ω N → ℝ) (μ : Measure ℝ) (h : ConvInLaw w' (fun N s => f N (e N s)) μ) :
    ConvInLaw w f μ := by
  intro b
  refine (h b).congr fun N => ?_
  rw [← (e N).sum_comp (fun ω => w N ω * b (f N ω))]
  simp only [hw]

lemma convInProb_sub (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ)
    (c d : ℝ) (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => f N ω - g N ω) (c - d) :=
  conv_inProb_comp2 w hw0 f g c d (fun x y => x - y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 - p.2) _ from
      (continuous_fst.sub continuous_snd).continuousAt) hf hg

lemma convInProb_div (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ)
    (c d : ℝ) (hd : d ≠ 0) (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => f N ω / g N ω) (c / d) :=
  conv_inProb_comp2 w hw0 f g c d (fun x y => x / y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) _ from
      ContinuousAt.div continuous_fst.continuousAt continuous_snd.continuousAt hd) hf hg

lemma convInProb_map (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f : ∀ N, Ω N → ℝ)
    (c : ℝ) (F : ℝ → ℝ) (hF : ContinuousAt F c) (hf : ConvInProb w f c) :
    ConvInProb w (fun N ω => F (f N ω)) (F c) :=
  conv_inProb_comp2 w hw0 f f c c (fun x _ => F x)
    (show ContinuousAt (fun p : ℝ × ℝ => F p.1) _ from
      hF.comp continuous_fst.continuousAt) hf hf

lemma convInProb_zero_const (w : ∀ N, Ω N → ℝ) : ConvInProb w (fun _ _ => (0 : ℝ)) 0 := by
  have := convInProb_const w (fun _ => (0 : ℝ)) 0 tendsto_const_nhds
  exact this

end conv

end A1p


open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix

namespace A1p
open InterferenceDecision

section ces
variable {S' : Type*} [Fintype S'] [DecidableEq S']

lemma mulVec_apply' (T : Matrix S' S' ℝ) (u : S' → ℝ) (x : S') :
    (T *ᵥ u) x = ∑ y, T x y * u y := rfl

lemma pow_mulVec_const {T : Matrix S' S' ℝ} (hT : IsStochastic T) (n : ℕ) (c : ℝ) :
    (T ^ n) *ᵥ (fun _ => c) = fun _ => c := by
  funext x
  rw [mulVec_apply', ← Finset.sum_mul, (pow_stoch hT n).2 x, one_mul]

lemma pow_mulVec_bound {T : Matrix S' S' ℝ} (hT : IsStochastic T) (n : ℕ) (w : S' → ℝ)
    (x : S') : |((T ^ n) *ᵥ w) x| ≤ ∑ y, |w y| := by
  have hP := pow_stoch hT n
  rw [mulVec_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hP.1 x y)]
  have : (T ^ n) x y ≤ 1 := by
    rw [← hP.2 x]
    exact Finset.single_le_sum (f := fun y => (T ^ n) x y) (fun y _ => hP.1 x y)
      (Finset.mem_univ y)
  exact mul_le_of_le_one_left (abs_nonneg _) this

/-- `T^n` applied to `h − T h`. -/
lemma pow_mulVec_poisson (T : Matrix S' S' ℝ) (F h : S' → ℝ)
    (hh : ∀ x, h x - (T *ᵥ h) x = F x) (n : ℕ) (x : S') :
    ((T ^ n) *ᵥ F) x = ((T ^ n) *ᵥ h) x - ((T ^ (n + 1)) *ᵥ h) x := by
  have hF : F = h - T *ᵥ h := by funext y; rw [← hh y]; rfl
  rw [hF, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ]
  rfl

/-- Weighted correlation sums `e n = ∑ φ F (Tⁿ u)`. -/
noncomputable def corr (T : Matrix S' S' ℝ) (φ F u : S' → ℝ) (n : ℕ) : ℝ :=
  ∑ x, φ x * F x * ((T ^ n) *ᵥ u) x

lemma corr_poisson (T : Matrix S' S' ℝ) (φ F u q : S' → ℝ)
    (hh : ∀ x, u x - (T *ᵥ u) x = q x) (n : ℕ) :
    corr T φ F q n = corr T φ F u n - corr T φ F u (n + 1) := by
  unfold corr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pow_mulVec_poisson T q u hh n x]; ring

lemma corr_bound {T : Matrix S' S' ℝ} (hT : IsStochastic T) (φ F w : S' → ℝ) (n : ℕ) :
    |corr T φ F w n| ≤ (∑ x, |φ x * F x|) * ∑ y, |w y| := by
  unfold corr
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (pow_mulVec_bound hT n w x) (abs_nonneg _)

/-- The Cesàro identity for the autocorrelation series. -/
lemma cesaro_generic [Nonempty S'] (T : Matrix S' S' ℝ) (hT : IsStochastic T)
    (hirr : IsIrreducible T) (φ : S' → ℝ) (hφ : IsStationaryDist T φ) (F h : S' → ℝ)
    (hh : ∀ x, h x - (T *ᵥ h) x = F x) (hF0 : ∑ x, φ x * F x = 0) :
    HasCesaroSum (fun j => corr T φ F F (j + 1)) (corr T φ F h 1) := by
  -- partial sums
  have hpart : ∀ m, ∑ j ∈ range m, corr T φ F F (j + 1) =
      corr T φ F h 1 - corr T φ F h (m + 1) := by
    intro m
    have := Finset.sum_range_sub' (fun i => corr T φ F h (i + 1)) m
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => corr_poisson T φ F h F hh (j + 1)
  -- centring of h
  set c0 := ∑ x, φ x * h x with hc0
  have hq0 : ∑ x, φ x * (h x - c0) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hφ.2.1, one_mul, hc0]; ring
  obtain ⟨w, hw⟩ := poisson hT hirr hφ (fun x => h x - c0) hq0
  have hk : ∀ m, corr T φ F h m = corr T φ F (fun x => h x - c0) m := by
    intro m
    unfold corr
    have e : (T ^ m) *ᵥ (fun x => h x - c0) = (T ^ m) *ᵥ h - fun _ => c0 := by
      rw [show (fun x => h x - c0) = h - fun _ => c0 from rfl, Matrix.mulVec_sub,
        pow_mulVec_const hT]
    rw [e]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hF0, zero_mul,
      sub_zero]
  have hsumk : ∀ n, ∑ m ∈ range (n + 1), corr T φ F h (m + 1) =
      corr T φ F w 1 - corr T φ F w (n + 2) := by
    intro n
    have := Finset.sum_range_sub' (fun i => corr T φ F w (i + 1)) (n + 1)
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk]; exact corr_poisson T φ F w _ hw (j + 1)
  set C := (∑ x, |φ x * F x|) * ∑ y, |w y|
  unfold HasCesaroSum
  have hrw : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) * ∑ m ∈ range (n + 1),
      ∑ j ∈ range m, corr T φ F F (j + 1) =
      corr T φ F h 1 - (corr T φ F w 1 - corr T φ F w (n + 2)) / ((n : ℝ) + 1) := by
    intro n
    simp only [hpart, Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, hsumk]
    push_cast
    field_simp
  simp only [hrw]
  have hlim : Tendsto (fun n : ℕ => (corr T φ F w 1 - corr T φ F w (n + 2)) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (2 * C) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_one_div (2 * C)] using this.const_mul (2 * C)
    refine squeeze_zero_norm (fun n => ?_) h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := corr_bound hT φ F w 1
    have h2 := corr_bound hT φ F w (n + 2)
    calc |corr T φ F w 1 - corr T φ F w (n + 2)|
        ≤ |corr T φ F w 1| + |corr T φ F w (n + 2)| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  simpa using (tendsto_const_nhds (x := corr T φ F h 1)).sub hlim

/-- The asymptotic variance of the martingale part. -/
lemma var_generic (T : Matrix S' S' ℝ) (φ : S' → ℝ) (hφ : IsStationaryDist T φ)
    (F h : S' → ℝ) (hh : ∀ x, h x - (T *ᵥ h) x = F x) :
    ∑ x, φ x * cvar T h x = ∑ x, φ x * F x ^ 2 + 2 * corr T φ F h 1 := by
  unfold cvar corr
  simp only [pow_one]
  have hstat : ∑ x, φ x * ∑ x', T x x' * h x' ^ 2 = ∑ x, φ x * h x ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hφ.2.2]
  have hsplit : ∀ x, h x = F x + (T *ᵥ h) x := fun x => by rw [← hh x]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, hstat]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsplit x, mulVec_apply']
  ring

end ces

end A1p


open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix

namespace A1p
open InterferenceDecision

section main
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Centred treated observation `Z (g(X,1) − m₁)`. -/
noncomputable def G1 (E : MarkovAB S) (a : ℝ) (p : S × Bool) : ℝ :=
  zr p.2 * (E.g p.1 true - E.meanA a true)

/-- Centred control observation `(1 − Z)(g(X,0) − m₀)`. -/
noncomputable def G0 (E : MarkovAB S) (a : ℝ) (p : S × Bool) : ℝ :=
  (1 - zr p.2) * (E.g p.1 false - E.meanA a false)

/-- The influence function `F = G₁/a − G₀/(1−a)`. -/
noncomputable def Fc (E : MarkovAB S) (a : ℝ) (p : S × Bool) : ℝ :=
  G1 E a p / a - G0 E a p / (1 - a)

lemma psi_sum (a : ℝ) (φ : S → ℝ) (f : S × Bool → ℝ) :
    ∑ p, psi (a := a) φ p * f p = ∑ x, φ x * (a * f (x, true) + (1 - a) * f (x, false)) := by
  simp only [psi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [bernPmf]; ring

lemma dev_sum (E : MarkovAB S) (a : ℝ) (h1 : ∑ x, E.phiA a x = 1) (z : Bool) :
    ∑ x, E.phiA a x * (E.g x z - E.meanA a z) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  simp [MarkovAB.meanA]

lemma G1_mean (E : MarkovAB S) (a : ℝ) (h1 : ∑ x, E.phiA a x = 1) :
    ∑ p, psi (a := a) (E.phiA a) p * G1 E a p = 0 := by
  rw [psi_sum]
  have : ∀ x, E.phiA a x * (a * G1 E a (x, true) + (1 - a) * G1 E a (x, false)) =
      a * (E.phiA a x * (E.g x true - E.meanA a true)) := fun x => by simp [G1, zr]; ring
  simp only [this, ← Finset.mul_sum, dev_sum E a h1, mul_zero]

lemma G0_mean (E : MarkovAB S) (a : ℝ) (h1 : ∑ x, E.phiA a x = 1) :
    ∑ p, psi (a := a) (E.phiA a) p * G0 E a p = 0 := by
  rw [psi_sum]
  have : ∀ x, E.phiA a x * (a * G0 E a (x, true) + (1 - a) * G0 E a (x, false)) =
      (1 - a) * (E.phiA a x * (E.g x false - E.meanA a false)) := fun x => by simp [G0, zr]; ring
  simp only [this, ← Finset.mul_sum, dev_sum E a h1, mul_zero]

lemma Fc_mean (E : MarkovAB S) (a : ℝ) (h1 : ∑ x, E.phiA a x = 1) :
    ∑ p, psi (a := a) (E.phiA a) p * Fc E a p = 0 := by
  have : ∀ p, psi (a := a) (E.phiA a) p * Fc E a p =
      psi (a := a) (E.phiA a) p * G1 E a p / a - psi (a := a) (E.phiA a) p * G0 E a p / (1 - a) :=
    fun p => by unfold Fc; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div, G1_mean E a h1, G0_mean E a h1]
  simp

lemma Fc_sq (E : MarkovAB S) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∑ p, psi (a := a) (E.phiA a) p * Fc E a p ^ 2 = E.V a true / a + E.V a false / (1 - a) := by
  rw [psi_sum]
  have hb : (1 - a) ≠ 0 := by linarith
  have : ∀ x, E.phiA a x * (a * Fc E a (x, true) ^ 2 + (1 - a) * Fc E a (x, false) ^ 2) =
      E.phiA a x * (E.g x true - E.meanA a true) ^ 2 / a +
        E.phiA a x * (E.g x false - E.meanA a false) ^ 2 / (1 - a) := fun x => by
    simp only [Fc, G1, G0, zr, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_div]
  rfl

lemma covTerm_eq (E : MarkovAB S) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    E.covTerm a (j + 2) =
      corr (J E a) (psi (a := a) (E.phiA a)) (Fc E a) (Fc E a) (j + 1) := by
  have hb : (1 - a) ≠ 0 := by linarith
  have hL : corr (J E a) (psi (a := a) (E.phiA a)) (Fc E a) (Fc E a) (j + 1) =
      ∑ x, ∑ x', (E.phiA a x * (E.g x true - E.meanA a true) * (E.Pz true * E.Pa a ^ j) x x' *
          ((E.g x' true - E.meanA a true) - (E.g x' false - E.meanA a false)) -
        E.phiA a x * (E.g x false - E.meanA a false) * (E.Pz false * E.Pa a ^ j) x x' *
          ((E.g x' true - E.meanA a true) - (E.g x' false - E.meanA a false))) := by
    unfold corr
    simp only [mulVec_apply', Fintype.sum_prod_type, J_pow, Fintype.sum_bool]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [psi, Fc, G1, G0, zr, bernPmf, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  rw [hL]
  unfold MarkovAB.covTerm MarkovAB.C
  simp only [Nat.add_sub_cancel]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- Part (ii) and the variance identity. -/
lemma part2 (E : MarkovAB S) (hE : E.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hφ : IsStationaryDist (E.Pa a) (E.phiA a)) (hF : S × Bool → ℝ)
    (hhF : ∀ p, hF p - (J E a *ᵥ hF) p = Fc E a p) :
    HasCesaroSum (fun j => E.covTerm a (j + 2)) (cesaroSum (fun j => E.covTerm a (j + 2))) ∧
      E.sigmaTildeSq a = ∑ p, psi (a := a) (E.phiA a) p * cvar (J E a) hF p := by
  haveI : Nonempty S := hE.1
  have hψ := psi_stat ha0 ha1 _ hφ
  have hC := cesaro_generic (J E a) (J_stoch hE ha0 ha1) (J_irred hE ha0 ha1) _ hψ (Fc E a) hF
    hhF (Fc_mean E a hφ.2.1)
  have e : (fun j => E.covTerm a (j + 2)) =
      fun j => corr (J E a) (psi (a := a) (E.phiA a)) (Fc E a) (Fc E a) (j + 1) :=
    funext fun j => covTerm_eq E a ha0 ha1 j
  have hval : cesaroSum (fun j => E.covTerm a (j + 2)) =
      corr (J E a) (psi (a := a) (E.phiA a)) (Fc E a) hF 1 := by
    rw [e]
    exact Tendsto.limUnder_eq hC
  refine ⟨?_, ?_⟩
  · rw [hval, e]; exact hC
  · unfold MarkovAB.sigmaTildeSq
    rw [hval, var_generic _ _ hψ _ _ hhF, Fc_sq E a ha0 ha1]
    ring

lemma lin_alg (N r A1 n1 A0 n0 m1 m0 : ℝ) (hr : r * r = N) (hr0 : 0 < r) (h1 : n1 ≠ 0)
    (h0 : n0 ≠ 0) :
    r * ((A1 / n1 - A0 / n0) - (m1 - m0)) =
      ((A1 - m1 * n1) / r) / (n1 / N) - ((A0 - m0 * n0) / r) / (n0 / N) := by
  subst hr
  have : r ≠ 0 := hr0.ne'
  field_simp
  ring

lemma ddc (x y N : ℝ) (hN : N ≠ 0) : (x / N) / (y / N) = x / y := by
  field_simp

end main

end A1p


open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal Matrix

namespace A1p
open InterferenceDecision

section fin
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma gte_formula (E : MarkovAB S) (N : ℕ) (s : Fin N → S × Bool) :
    E.gte (eqv N s) = (∑ i, zr (s i).2 * E.g (s i).1 true) / (∑ i, zr (s i).2) -
      (∑ i, (1 - zr (s i).2) * E.g (s i).1 false) / (∑ i, (1 - zr (s i).2)) := by
  show gteHat (fun i => (s i).2) (fun i => E.g (s i).1 (s i).2) = _
  unfold gteHat ybar1 ybar0
  rw [nTreat_eq, nCtrl_eq]
  have e1 : ∀ i, zr (s i).2 * E.g (s i).1 (s i).2 = zr (s i).2 * E.g (s i).1 true := fun i => by
    cases (s i).2 <;> simp [zr]
  have e2 : ∀ i, (1 - zr (s i).2) * E.g (s i).1 (s i).2 =
      (1 - zr (s i).2) * E.g (s i).1 false := fun i => by cases (s i).2 <;> simp [zr]
  simp only [e1, e2]

theorem main_A1 (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun _ ω => E.gte ω) (E.ADE a) ∧
    HasCesaroSum (fun j => E.covTerm a (j + 2)) (cesaroSum (fun j => E.covTerm a (j + 2))) ∧
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun N ω => Real.sqrt N * (E.gte ω - E.ADE a)) (gaussianReal 0 (E.sigmaTildeSq a).toNNReal) ∧
    0 ≤ E.sigmaTildeSq a := by
  haveI : Nonempty S := hE.1
  have hφ : IsStationaryDist (E.Pa a) (E.phiA a) :=
    (fmc_lln_irred (E.Pa a) (Pa_stoch hE ha0 ha1) (Pa_irred hE ha0 ha1) μ hμ (fun _ => 0)).1
  have h1 : ∑ x, E.phiA a x = 1 := hφ.2.1
  have hb : (1 - a) ≠ 0 := by linarith
  have hν : IsProbVec (nu a μ) := by
    refine ⟨fun p => mul_nonneg (hμ.1 _) (bern_pos ha0 ha1 _).le, ?_⟩
    simp only [nu, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp [bernPmf, hμ.2]
  have hJs := J_stoch hE ha0 ha1
  have hJi := J_irred hE ha0 ha1
  have hψ := psi_stat ha0 ha1 _ hφ
  have hstat : stationaryDist (J E a) = psi (a := a) (E.phiA a) :=
    ((fmc_lln_irred (J E a) hJs hJi (nu a μ) hν (fun _ => 0)).2.1 _ hψ).symm
  have hw0 : ∀ N s, 0 ≤ fw (nu a μ) (J E a) N s := fw_nonneg hν hJs
  have hw1 : ∀ N, ∑ s, fw (nu a μ) (J E a) N s = 1 := fw_sum hν hJs
  have htr : ∀ N s, E.trajWeight a μ N (eqv N s) = fw (nu a μ) (J E a) N s :=
    fun N s => traj_eq E a μ N s
  have lln : ∀ f : S × Bool → ℝ, ConvInProb (Ω := fun N => Fin N → S × Bool)
      (fw (nu a μ) (J E a)) (fun N s => (∑ i, f (s i)) / N)
      (∑ x, E.phiA a x * (a * f (x, true) + (1 - a) * f (x, false))) := by
    intro f
    have := (fmc_lln_irred (J E a) hJs hJi (nu a μ) hν f).2.2
    rw [hstat, psi_sum] at this
    exact this
  have hz1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => (∑ i, zr (s i).2) / N) a := by
    convert lln (fun p => zr p.2) using 1
    simp [zr, ← Finset.sum_mul, h1]
  have hz0 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => (∑ i, (1 - zr (s i).2)) / N) (1 - a) := by
    convert lln (fun p => 1 - zr p.2) using 1
    simp [zr, ← Finset.sum_mul, h1]
  have hu1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => (∑ i, zr (s i).2 * E.g (s i).1 true) / N) (a * E.meanA a true) := by
    convert lln (fun p => zr p.2 * E.g p.1 true) using 1
    simp only [zr, MarkovAB.meanA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  have hu0 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => (∑ i, (1 - zr (s i).2) * E.g (s i).1 false) / N)
      ((1 - a) * E.meanA a false) := by
    convert lln (fun p => (1 - zr p.2) * E.g p.1 false) using 1
    simp only [zr, MarkovAB.meanA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  -- Part (i): consistency
  have part1 : ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun _ ω => E.gte ω) (E.ADE a) := by
    have hY1 := convInProb_div _ hw0 _ _ _ _ ha0.ne' hu1 hz1
    have hY0 := convInProb_div _ hw0 _ _ _ _ hb hu0 hz0
    have hD := convInProb_sub _ hw0 _ _ _ _ hY1 hY0
    rw [mul_div_cancel_left₀ _ ha0.ne', mul_div_cancel_left₀ _ hb] at hD
    refine convInProb_equiv (fun N => E.trajWeight a μ N) (fw (nu a μ) (J E a)) eqv htr _ _ ?_
    refine convInProb_eventually _ _ _ _ (fun N hN s => ?_) hD
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [gte_formula, ddc _ _ _ hN', ddc _ _ _ hN']
  -- Part (ii) and the variance identity
  obtain ⟨hF, hhF⟩ := poisson hJs hJi hψ (Fc E a) (Fc_mean E a h1)
  obtain ⟨k1, hk1⟩ := poisson hJs hJi hψ (G1 E a) (G1_mean E a h1)
  obtain ⟨k0, hk0⟩ := poisson hJs hJi hψ (G0 E a) (G0_mean E a h1)
  obtain ⟨hces, hsig⟩ := part2 E hE a ha0 ha1 hφ hF hhF
  -- Part (iii): the CLT
  have hMain := clt_centered (J E a) hJs hJi (nu a μ) hν (Fc E a) hF hhF
  rw [hstat] at hMain
  have hU := clt_centered (J E a) hJs hJi (nu a μ) hν (G1 E a) k1 hk1
  have hV := clt_centered (J E a) hJs hJi (nu a μ) hν (G0 E a) k0 hk0
  have hR1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => 1 / ((∑ i, zr (s i).2) / N) - 1 / a) 0 := by
    have := convInProb_map _ hw0 _ a (fun x => 1 / x - 1 / a)
      ((continuousAt_const.div continuousAt_id ha0.ne').sub continuousAt_const) hz1
    convert this using 1
    simp
  have hR0 : ConvInProb (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => 1 / ((∑ i, (1 - zr (s i).2)) / N) - 1 / (1 - a)) 0 := by
    have := convInProb_map _ hw0 _ (1 - a) (fun x => 1 / x - 1 / (1 - a))
      ((continuousAt_const.div continuousAt_id hb).sub continuousAt_const) hz0
    convert this using 1
    simp
  have hP1 := mul_to_zero _ hw0 hw1 _ _ _ hU hR1
  have hP0 := mul_to_zero _ hw0 hw1 _ _ _ hV hR0
  have hdiff := convInProb_sub _ hw0 _ _ _ _ hP1 hP0
  rw [sub_zero] at hdiff
  have hLin : ConvInLaw (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => ((∑ i, G1 E a (s i)) / Real.sqrt N) / ((∑ i, zr (s i).2) / N) -
        ((∑ i, G0 E a (s i)) / Real.sqrt N) / ((∑ i, (1 - zr (s i).2)) / N))
      (gaussianReal 0 (∑ p, psi (a := a) (E.phiA a) p * cvar (J E a) hF p).toNNReal) := by
    refine conv_inLaw_congr _ _ _ hw0 hw1 _ hMain ?_
    refine convInProb_eventually _ _ _ _ (fun N _ s => ?_) hdiff
    simp only [Fc, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hT : ConvInLaw (Ω := fun N => Fin N → S × Bool) (fw (nu a μ) (J E a))
      (fun N s => Real.sqrt N * (E.gte (eqv N s) - E.ADE a))
      (gaussianReal 0 (∑ p, psi (a := a) (E.phiA a) p * cvar (J E a) hF p).toNNReal) := by
    refine conv_inLaw_congr _ _ _ hw0 hw1 _ hLin ?_
    refine convInProb_congr _ hw0 (fun _ _ => 0) _ 0
      (fun N s => N = 0 ∨ (∑ i, zr (s i).2) = 0 ∨ (∑ i, (1 - zr (s i).2)) = 0) ?_ ?_
      (convInProb_zero_const _)
    · intro N s hB
      simp only [not_or] at hB
      obtain ⟨hN, hn1, hn0⟩ := hB
      rw [gte_formula]
      have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
      have hpos : 0 < Real.sqrt N :=
        Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
      have hADE : E.ADE a = E.meanA a true - E.meanA a false := rfl
      rw [hADE, lin_alg (N : ℝ) _ _ _ _ _ _ _ hsN hpos hn1 hn0]
      simp only [G1, G0, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    · have hz1' := hz1 (a / 2) (by positivity)
      have hz0' := hz0 ((1 - a) / 2) (by linarith)
      have hsum := hz1'.add hz0'
      rw [add_zero] at hsum
      refine squeeze_zero' (Eventually.of_forall fun N => probOf_nonneg _ (hw0 N) _) ?_ hsum
      filter_upwards [eventually_gt_atTop 0] with N hN
      refine le_trans (probOf_mono _ (hw0 N) _ (fun s => a / 2 < |(∑ i, zr (s i).2) / N - a| ∨
        (1 - a) / 2 < |(∑ i, (1 - zr (s i).2)) / N - (1 - a)|) ?_) (probOf_or_le _ (hw0 N) _ _)
      intro s hs
      rcases hs with h | h | h
      · exact absurd h hN.ne'
      · left; rw [h, zero_div, zero_sub, abs_neg, abs_of_pos ha0]; linarith
      · right; rw [h, zero_div, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
  have hσ : 0 ≤ ∑ p, psi (a := a) (E.phiA a) p * cvar (J E a) hF p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hψ.1 p) (cvar_nonneg _ hJs _ _)
  refine ⟨part1, hces, ?_, ?_⟩
  · rw [hsig]
    exact convInLaw_equiv (fun N => E.trajWeight a μ N) (fw (nu a μ) (J E a)) eqv htr
      (fun N ω => Real.sqrt N * (E.gte ω - E.ADE a)) _ hT
  · rw [hsig]; exact hσ

end fin

end A1p

open InterferenceDecision

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun _ ω => E.gte ω) (E.ADE a) ∧
    HasCesaroSum (fun j => E.covTerm a (j + 2)) (cesaroSum (fun j => E.covTerm a (j + 2))) ∧
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun N ω => Real.sqrt N * (E.gte ω - E.ADE a)) (gaussianReal 0 (E.sigmaTildeSq a).toNNReal) ∧
    0 ≤ E.sigmaTildeSq a :=
  A1p.main_A1 E hE a ha0 ha1 μ hμ
