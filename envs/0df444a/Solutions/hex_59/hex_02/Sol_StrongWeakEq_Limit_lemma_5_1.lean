-- Prove2me | solution 1 for StrongWeakEq.Limit.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:57:39.813619+00:00
-- url     : https://prove2.me/submissions/7f4fa2cf-d553-4521-8dae-d8e0018f61c0

import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_67.hex_91.Def_StrongWeakEq_Discrete_DiscreteModel
import Definitions.hex_cd.hex_36.Def_StrongWeakEq_Limit_Discretization

set_option linter.style.haveILetI false

open Filter Topology

namespace SWInfra


variable {N : ℕ}

def IsStoch (P : Matrix (Fin N) (Fin N) ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

lemma stoch_one : IsStoch (1 : Matrix (Fin N) (Fin N) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · simp [Matrix.one_apply]

lemma stoch_mul {P R : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (hR : IsStoch R) :
    IsStoch (P * R) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hP.1 _ _) (hR.1 _ _)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hR.2, mul_one, hP.2]

lemma stoch_pow {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (k : ℕ) : IsStoch (P ^ k) := by
  induction k with
  | zero => simpa using stoch_one
  | succ k ih => rw [pow_succ]; exact stoch_mul ih hP

lemma isClosed_stoch : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | IsStoch P} := by
  have h1 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i j, 0 ≤ P i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have h2 : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ i, ∑ j, P i j = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const
  exact h1.inter h2

lemma stoch_norm_le {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) :
    @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm P ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i : Fin N => ∑ j : Fin N, ‖P i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    rw [← hP.2 i]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => abs_of_nonneg (hP.1 i j))
  exact_mod_cast this

lemma abs_stoch_sum_le {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) (i : Fin N)
    (x : Fin N → ℝ) (B : ℝ) (hx : ∀ j, |x j| ≤ B) : |∑ j, P i j * x j| ≤ B := by
  calc |∑ j, P i j * x j| ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * B := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hP.1 i j)]
        exact mul_le_mul_of_nonneg_left (hx j) (hP.1 i j)
    _ = B := by rw [← Finset.sum_mul, hP.2 i, one_mul]

/-- generator matrix -/
def IsGenM (Q : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

lemma exp_nonneg_of_nonneg {B : Matrix (Fin N) (Fin N) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ NormedSpace.exp B i j := by
  have hpow : ∀ n : ℕ, ∀ i j, 0 ≤ (B ^ n) i j := by
    intro n
    induction n with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _) (hB _ _)
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • B ^ n)) (NormedSpace.exp B) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  intro i j
  have hij := Pi.hasSum.1 (Pi.hasSum.1 hs i) j
  refine hij.nonneg fun n => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hpow n i j)

lemma exp_rowsum {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i, ∑ j, A i j = 0) :
    ∀ i, ∑ j, NormedSpace.exp A i j = 1 := by
  set J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1 with hJ
  have hAJ : A * J = 0 := by
    ext i j; simp [hJ, Matrix.mul_apply, hA i]
  have hs0 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n)) (NormedSpace.exp A) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hs := hs0.mul_right J
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n) * J) J := by
    have : (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • A ^ n) * J) = fun n => if n = 0 then J else 0 := by
      funext n
      rcases n with _ | n
      · simp
      · simp [pow_succ, mul_assoc, hAJ]
    rw [this]; exact hasSum_ite_eq 0 J
  have he := hs.unique hs2
  intro i
  have := congrFun (congrFun he i) i
  simpa [hJ, Matrix.mul_apply] using this

lemma exp_stoch {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : IsGenM Q) {t : ℝ} (ht : 0 ≤ t) :
    IsStoch (NormedSpace.exp (t • Q)) := by
  refine ⟨?_, exp_rowsum fun i => by simp [Matrix.smul_apply, ← Finset.mul_sum, hQ.2 i]⟩
  set c : ℝ := ∑ l, |Q l l| with hc
  have hsplit : t • Q = t • (Q + c • 1) + (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [smul_add, smul_smul, add_assoc, ← add_smul]; simp
  have hcomm : Commute (t • (Q + c • 1)) ((-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    (Commute.one_right _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hscal : NormedSpace.exp ((-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      Real.exp (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    letI : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  rw [hscal, Matrix.mul_smul, mul_one]
  have hnn : ∀ i j, 0 ≤ (t • (Q + c • (1 : Matrix (Fin N) (Fin N) ℝ))) i j := by
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    apply mul_nonneg ht
    by_cases hij : i = j
    · subst hij
      have : |Q i i| ≤ c := Finset.single_le_sum (f := fun l => |Q l l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [if_true, mul_one]
      linarith [neg_abs_le (Q i i)]
    · simp only [hij, if_false, mul_zero, add_zero]
      exact hQ.1 i j hij
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_of_nonneg hnn i j)

lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] (a b : R) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ∀ k : ℕ, ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    have h2 : ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · calc ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * ‖b ^ k‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ * 1 := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              exact (norm_pow_le' b hk).trans (pow_le_one₀ (norm_nonneg _) hb)
          _ = ‖a - b‖ := mul_one _
    calc ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖
        ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ := add_le_add (norm_mul_le _ _) h2
      _ ≤ 1 * (k * ‖a - b‖) + ‖a - b‖ := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

lemma gen_of_stoch {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsStoch a) {d : ℝ} (hd : 0 < d) :
    IsGenM (d⁻¹ • (a - 1)) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [Matrix.one_apply, hij]
    exact mul_nonneg (inv_nonneg.2 hd.le) (ha.1 i j)
  · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ha.2 i]
    simp [Matrix.one_apply]

/-- Euler scheme, abstract Banach-algebra version. -/
lemma euler_abstract {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (a G : ℕ → 𝔸) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (haG : ∀ n, a n = 1 + d n • G n) (Q : 𝔸) (hQ : Tendsto G atTop (𝓝 Q))
    (m : ℕ → ℕ) (t : ℝ) (hm : Tendsto (fun n => (m n : ℝ) * d n) atTop (𝓝 t))
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖NormedSpace.exp (d n • G n)‖ ≤ 1) :
    Tendsto (fun n => a n ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set x : ℕ → 𝔸 := fun n => d n • G n with hx
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have := hd0.smul hQ
    simpa [hx] using this
  have h2 : Tendsto (fun n => NormedSpace.exp (x n) ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
    have e : ∀ n, NormedSpace.exp (x n) ^ m n = NormedSpace.exp (((m n : ℝ) * d n) • G n) := by
      intro n
      rw [← NormedSpace.exp_nsmul, hx]; simp only [mul_smul, Nat.cast_smul_eq_nsmul]
    simp_rw [e]
    exact (NormedSpace.exp_continuous.tendsto _).comp (hm.smul hQ)
  have hlo := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isLittleO
  have hlo' : (fun n => NormedSpace.exp (x n) - 1 - x n) =o[atTop] x := by
    have := hlo.comp_tendsto hx0
    simpa [Function.comp_def, NormedSpace.exp_zero] using this
  have hbound : Tendsto (fun n => (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K : ℝ := (|t| + 1) * (‖Q‖ + 1) with hK
    have hKpos : 0 < K := by positivity
    have hc : 0 < ε / (2 * K) := by positivity
    have e1 := hlo'.def hc
    have e2 : ∀ᶠ n in atTop, (m n : ℝ) * d n ≤ |t| + 1 :=
      hm.eventually (ge_mem_nhds (by linarith [le_abs_self t]))
    have e3 : ∀ᶠ n in atTop, ‖G n‖ ≤ ‖Q‖ + 1 := by
      have := (continuous_norm.tendsto Q).comp hQ
      exact this.eventually (ge_mem_nhds (by linarith))
    obtain ⟨n0, hn0⟩ := (e1.and (e2.and e3)).exists_forall_of_atTop
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hn0 n hn
    rw [Real.dist_eq, sub_zero]
    have hxn : ‖x n‖ ≤ d n * ‖G n‖ := by
      rw [hx]; simp only; rw [norm_smul, Real.norm_of_nonneg (hd n).le]
    have hpos : 0 ≤ (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖ := by positivity
    rw [abs_of_nonneg hpos]
    calc (m n : ℝ) * ‖NormedSpace.exp (x n) - 1 - x n‖
        ≤ (m n : ℝ) * (ε / (2 * K) * (d n * ‖G n‖)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left hxn hc.le)
      _ = ε / (2 * K) * (((m n : ℝ) * d n) * ‖G n‖) := by ring
      _ ≤ ε / (2 * K) * ((|t| + 1) * (‖Q‖ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by rw [← hK]; field_simp
      _ < ε := by linarith
  have h1 : Tendsto (fun n => a n ^ m n - NormedSpace.exp (x n) ^ m n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hbound
    have := norm_pow_sub_pow_le (a n) (NormedSpace.exp (x n)) (ha n) (hb n) (m n)
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [haG n, ← norm_neg]; congr 1; simp only [hx]; abel
  have := h1.add h2
  simpa using this

lemma stoch_norm_le' {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsStoch P) :
    (open scoped Matrix.Norms.Operator in ‖P‖) ≤ 1 := stoch_norm_le hP

set_option backward.isDefEq.respectTransparency false in
/-- Euler scheme: if `aₙ` are stochastic, `dₙ → 0⁺`, `(aₙ - 1)/dₙ → Q` and `mₙ dₙ → t`,
then `aₙ ^ mₙ → exp (t Q)`. -/
lemma euler_limit {a : ℕ → Matrix (Fin N) (Fin N) ℝ} (ha : ∀ n, IsStoch (a n))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Tendsto (fun n => (d n)⁻¹ • (a n - 1)) atTop (𝓝 Q))
    {m : ℕ → ℕ} {t : ℝ} (hm : Tendsto (fun n => (m n : ℝ) * d n) atTop (𝓝 t)) :
    Tendsto (fun n => a n ^ m n) atTop (𝓝 (NormedSpace.exp (t • Q))) := by
  have haG : ∀ n, a n = 1 + d n • ((d n)⁻¹ • (a n - 1)) := by
    intro n; simp only [smul_smul, mul_inv_cancel₀ (hd n).ne', one_smul]; abel
  have hbstoch : ∀ n, IsStoch (NormedSpace.exp (d n • ((d n)⁻¹ • (a n - 1)))) := by
    intro n
    exact exp_stoch (gen_of_stoch (ha n) (hd n)) (hd n).le
  exact open scoped Matrix.Norms.Operator in
    euler_abstract a (fun n => (d n)⁻¹ • (a n - 1)) d hd hd0 haG Q hQ m t hm
      (fun n => stoch_norm_le' (ha n)) (fun n => stoch_norm_le' (hbstoch n))

lemma floor_mul_le {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) : (⌊t / d⌋₊ : ℝ) * d ≤ t := by
  have := Nat.floor_le (div_nonneg ht hd.le)
  calc (⌊t / d⌋₊ : ℝ) * d ≤ t / d * d := mul_le_mul_of_nonneg_right this hd.le
    _ = t := by field_simp

lemma lt_floor_add_one_mul {d t : ℝ} (hd : 0 < d) : t < ((⌊t / d⌋₊ : ℝ) + 1) * d := by
  have := Nat.lt_floor_add_one (t / d)
  calc t = t / d * d := by field_simp
    _ < ((⌊t / d⌋₊ : ℝ) + 1) * d := mul_lt_mul_of_pos_right this hd

lemma mem_Ico_iff_floor {d t : ℝ} (hd : 0 < d) (m : ℕ) :
    t ∈ Set.Ico ((m : ℝ) * d) (((m : ℝ) + 1) * d) ↔ 0 ≤ t ∧ ⌊t / d⌋₊ = m := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : 0 ≤ t := le_trans (by positivity) h1
    refine ⟨ht, (Nat.floor_eq_iff (div_nonneg ht hd.le)).2 ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hd]; exact h1
    · rw [div_lt_iff₀ hd]; exact h2
  · rintro ⟨ht, hm⟩
    rw [← hm]
    exact ⟨floor_mul_le hd ht, lt_floor_add_one_mul hd⟩

lemma hasSum_step_integral {d : ℝ} (hd : 0 < d) (A : ℕ → ℝ)
    (hint : MeasureTheory.IntegrableOn (fun t => A ⌊t / d⌋₊) (Set.Ioi 0)) :
    HasSum (fun m => A m * d) (∫ t in Set.Ioi 0, A ⌊t / d⌋₊) := by
  set s : ℕ → Set ℝ := fun m => Set.Ico ((m : ℝ) * d) (((m : ℝ) + 1) * d) with hs
  have hU : (⋃ m, s m) = Set.Ici 0 := by
    ext t
    simp only [Set.mem_iUnion, hs, mem_Ico_iff_floor hd, Set.mem_Ici]
    constructor
    · rintro ⟨m, h, _⟩; exact h
    · intro h; exact ⟨_, h, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro m m' hmm'
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    rw [hs, mem_Ico_iff_floor hd] at h1 h2
    exact hmm' (h1.2.symm.trans h2.2)
  have hint' : MeasureTheory.IntegrableOn (fun t => A ⌊t / d⌋₊) (⋃ m, s m) := by
    rw [hU]; exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hint
  have h := MeasureTheory.hasSum_integral_iUnion (fun m => measurableSet_Ico) hdisj hint'
  rw [hU, MeasureTheory.integral_Ici_eq_integral_Ioi] at h
  have e : (fun m : ℕ => A m * d) = fun n : ℕ => ∫ x in s n, A ⌊x / d⌋₊ := by
    funext m
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico (g := fun _ => A m)]
    · rw [MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le (by nlinarith)]
      simp only [smul_eq_mul]; ring
    · intro t ht
      rw [mem_Ico_iff_floor hd] at ht
      simp [ht.2]
  rw [e]; exact h

lemma measurable_step {d : ℝ} (A : ℕ → ℝ) : Measurable (fun t : ℝ => A ⌊t / d⌋₊) :=
  measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const _))

end SWInfra
open StrongWeakEq.Limit StrongWeakEq.Existence StrongWeakEq.Discrete SWInfra MeasureTheory

theorem solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : StrongWeakEq.Existence.Standing D f)
    (h58 : EventuallyNonincreasing D f)
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × (Fin N → ℝ) => f p.1 i p.2) (Set.Ici 0 ×ˢ D i))
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n) (hδanti : Antitone δ) (hδlim : Tendsto δ atTop (𝓝 0))
    (u : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hu : ∀ n, StrongWeakEq.Discrete.IsDEquilibrium (admRows D (δ n)) (kappaN f (δ n)) (u n))
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ StrongWeakEq.Existence.Controls D) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : Tendsto (fun k => genOf (δ (φ k)) (u (φ k))) atTop (𝓝 Qs)) :
    ∀ i, Tendsto (fun k => StrongWeakEq.Discrete.dH (kappaN f (δ (φ k))) (u (φ k)) i) atTop (𝓝 (StrongWeakEq.Existence.payoff f Qs i)) := by
  intro i
  have hone : ∀ l : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) l = Pi.single l (1 : ℝ) := by
    intro l; funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  set d : ℕ → ℝ := fun k => δ (φ k) with hd_def
  set a : ℕ → Matrix (Fin N) (Fin N) ℝ := fun k => u (φ k) with ha_def
  set G : ℕ → Matrix (Fin N) (Fin N) ℝ := fun k => genOf (d k) (a k) with hG_def
  have hd : ∀ k, 0 < d k := fun k => hδpos _
  have hd0 : Tendsto d atTop (𝓝 0) := hδlim.comp hφ.tendsto_atTop
  have ha : ∀ k, IsStoch (a k) := by
    intro k
    refine ⟨fun l j => ((hu (φ k)).1 l).1.1 j, fun l => ((hu (φ k)).1 l).1.2⟩
  have hGrow : ∀ k l, G k l = (d k)⁻¹ • (a k l - Pi.single l 1) := by
    intro k l; simp only [hG_def, genOf, ← hone l]; rfl
  have hGmem : ∀ k l, G k l ∈ D l := by
    intro k l; rw [hGrow]; exact ((hu (φ k)).1 l).2
  have hGconv : Tendsto G atTop (𝓝 Qs) := hconv
  -- constants
  set c : ℝ := ∑ j, ‖Qs j‖ + 1 with hc
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ j, ‖Qs j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  obtain ⟨gc, hgc_int, hgc⟩ := hS.integ c hcpos
  obtain ⟨T, hTpos, hT⟩ := h58
  have hK : ∀ j, ∃ B : ℝ, ∀ p ∈ Set.Icc (0:ℝ) (T + 1) ×ˢ insert (Qs j) (Set.range fun k => G k j),
      ‖f p.1 j p.2‖ ≤ B := by
    intro j
    have hcomp : IsCompact (Set.Icc (0:ℝ) (T + 1) ×ˢ insert (Qs j) (Set.range fun k => G k j)) :=
      isCompact_Icc.prod (tendsto_pi_nhds.1 hGconv j).isCompact_insert_range
    refine hcomp.exists_bound_of_continuousOn ((hcont j).mono ?_)
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    refine ⟨ht.1, ?_⟩
    rcases hq with hq | ⟨k, rfl⟩
    · rw [hq]; exact hQs j
    · exact hGmem k j
  choose B hB using hK
  set Bm : ℝ := ∑ j, |B j| with hBm
  have hBm_ge : ∀ j, B j ≤ Bm := fun j =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j))
  have hBm_nn : 0 ≤ Bm := Finset.sum_nonneg fun j _ => abs_nonneg _
  -- step functions
  set A : ℕ → ℕ → ℝ := fun k m => ∑ j, (a k ^ m) i j * f (((m + 1 : ℕ) : ℝ) * d k) j (G k j)
    with hA_def
  set g : ℕ → ℝ → ℝ := fun k t => A k ⌊t / d k⌋₊ with hg_def
  set bound : ℝ → ℝ := fun t => (Set.Iio T).indicator (fun _ => Bm) t + |gc t| with hbound_def
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iio]
      refine integrableOn_const ?_ ?_
      · rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
      · simp
    · exact (hgc_int.mono_set Set.Ioi_subset_Ici_self).abs
  -- eventual bound
  have hev_d : ∀ᶠ k in atTop, d k ≤ 1 := hd0.eventually (ge_mem_nhds one_pos)
  have hev_G : ∀ᶠ k in atTop, ∀ j, ‖G k j‖ ≤ c := by
    rw [Filter.eventually_all]
    intro j
    have h1 := ((continuous_norm.tendsto _).comp (tendsto_pi_nhds.1 hGconv j))
    have h2 : ‖Qs j‖ < c := by
      have : ‖Qs j‖ ≤ ∑ j, ‖Qs j‖ := Finset.single_le_sum (f := fun j => ‖Qs j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ j)
      linarith
    exact (h1.eventually (gt_mem_nhds h2)).mono fun k hk => hk.le
  have hbnd : ∀ᶠ k in atTop, ∀ t, 0 < t → |g k t| ≤ bound t := by
    filter_upwards [hev_d, hev_G] with k hk1 hk2
    intro t ht
    simp only [hg_def, hA_def]
    apply abs_stoch_sum_le (stoch_pow (ha k) _)
    intro j
    set m := ⌊t / d k⌋₊
    have hs1 : t < (((m + 1 : ℕ) : ℝ)) * d k := by
      push_cast; exact lt_floor_add_one_mul (hd k)
    have hs2 : (((m + 1 : ℕ) : ℝ)) * d k ≤ t + d k := by
      push_cast; rw [add_mul, one_mul]; linarith [floor_mul_le (hd k) ht.le]
    have hs0 : 0 ≤ (((m + 1 : ℕ) : ℝ)) * d k := mul_nonneg (Nat.cast_nonneg _) (hd k).le
    by_cases htT : t < T
    · have h1 : |f (((m + 1 : ℕ) : ℝ) * d k) j (G k j)| ≤ Bm := by
        have := hB j ((((m + 1 : ℕ) : ℝ)) * d k, G k j)
          ⟨⟨hs0, by linarith⟩, Or.inr ⟨k, rfl⟩⟩
        exact (Real.norm_eq_abs _ ▸ this).trans (hBm_ge j)
      have : bound t = Bm + |gc t| := by
        simp [hbound_def, Set.indicator_of_mem (show t ∈ Set.Iio T from htT)]
      rw [this]; linarith [abs_nonneg (gc t)]
    · push Not at htT
      have hmono : |f (((m + 1 : ℕ) : ℝ) * d k) j (G k j)| ≤ |f t j (G k j)| :=
        hT j (G k j) (hGmem k j) (Set.mem_Ici.2 htT) (Set.mem_Ici.2 (by linarith)) hs1.le
      have h2 : |f t j (G k j)| ≤ gc t := hgc t ht.le j (G k j) (hGmem k j) (hk2 j)
      have : bound t = |gc t| := by
        simp [hbound_def, Set.indicator_of_notMem (show t ∉ Set.Iio T from not_lt.2 htT)]
      rw [this]; exact hmono.trans (h2.trans (le_abs_self _))
  -- dH as an integral
  have hdH : ∀ᶠ k in atTop, dH (kappaN f (δ (φ k))) (u (φ k)) i = ∫ t in Set.Ioi 0, g k t := by
    filter_upwards [hbnd] with k hk
    have hint : IntegrableOn (fun t => A k ⌊t / d k⌋₊) (Set.Ioi 0) := by
      refine Integrable.mono' hbound_int (measurable_step _).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]; exact hk t ht
    have hsum := hasSum_step_integral (hd k) (A k) hint
    rw [dH]
    refine Eq.trans ?_ hsum.tsum_eq
    congr 1; funext m
    simp only [hA_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kappaN, hGrow]
    ring
  -- pointwise limit
  have hlim : ∀ t, 0 < t → Tendsto (fun k => g k t) atTop
      (𝓝 (∑ j, NormedSpace.exp (t • Qs) i j * f t j (Qs j))) := by
    intro t ht
    set m : ℕ → ℕ := fun k => ⌊t / d k⌋₊ with hm_def
    have hm1 : Tendsto (fun k => (m k : ℝ) * d k) atTop (𝓝 t) := by
      have lo : Tendsto (fun k => t - d k) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).sub hd0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds (fun k => ?_)
        (fun k => floor_mul_le (hd k) ht.le)
      have := lt_floor_add_one_mul (t := t) (hd k)
      simp only [hm_def]; linarith
    have hm2 : Tendsto (fun k => (((m k + 1 : ℕ) : ℝ)) * d k) atTop (𝓝 t) := by
      have : (fun k => (((m k + 1 : ℕ) : ℝ)) * d k) = fun k => (m k : ℝ) * d k + d k := by
        funext k; push_cast; ring
      rw [this]; simpa using hm1.add hd0
    have hpow : Tendsto (fun k => a k ^ m k) atTop (𝓝 (NormedSpace.exp (t • Qs))) :=
      euler_limit ha hd hd0 hGconv hm1
    simp only [hg_def, hA_def]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hpow i) j).mul ?_
    have hc := hcont j (t, Qs j) ⟨Set.mem_Ici.2 ht.le, hQs j⟩
    have h2 : Tendsto (fun k => ((((m k + 1 : ℕ) : ℝ)) * d k, G k j)) atTop
        (𝓝[Set.Ici 0 ×ˢ D j] (t, Qs j)) :=
      tendsto_nhdsWithin_iff.2 ⟨hm2.prodMk_nhds (tendsto_pi_nhds.1 hGconv j),
        Eventually.of_forall fun k =>
          ⟨Set.mem_Ici.2 (mul_nonneg (Nat.cast_nonneg _) (hd k).le), hGmem k j⟩⟩
    exact hc.tendsto.comp h2
  have hDCT : Tendsto (fun k => ∫ t in Set.Ioi 0, g k t) atTop
      (𝓝 (∫ t in Set.Ioi 0, ∑ j, NormedSpace.exp (t • Qs) i j * f t j (Qs j))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun k => (measurable_step _).aestronglyMeasurable) ?_ hbound_int ?_
    · filter_upwards [hbnd] with k hk
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]; exact hk t ht
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hlim)
  exact hDCT.congr' (hdH.mono fun k hk => hk.symm)
