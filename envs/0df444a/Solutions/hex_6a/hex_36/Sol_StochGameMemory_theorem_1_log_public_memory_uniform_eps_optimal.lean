-- Prove2me | solution 1 for StochGameMemory.theorem_1_log_public_memory_uniform_eps_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:38:36.957513+00:00
-- url     : https://prove2.me/submissions/47784e1f-f5f4-4c79-86e4-2fb10970e296

import Mathlib
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate
import Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec
import Theorems.hex_be.hex_4f.Thm_StochGameMemory_discValue_holder_at_zero
import Theorems.hex_20.hex_2a.Thm_StochGameMemory_lamLog_value_conditions
import Theorems.hex_4f.hex_c9.Thm_StochGameMemory_general_memory_bound
import Theorems.hex_72.hex_e3.Thm_StochGameMemory_general_payoff_bound

open MeasureTheory ProbabilityTheory Filter Finset
namespace StochGameMemory
namespace T1
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
lemma pmf_sum_toReal (μ : PMF Z) : ∑ z, (μ z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ => μ.apply_ne_top _)]
  have : ∑ z, μ z = 1 := by rw [← μ.tsum_coe, tsum_fintype]
  rw [this]; rfl
lemma isMatVal_affine {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) (w c R : ℝ)
    (hR : 0 < R) (hB : ∀ i j, B i j = (A i j - c) / R) (h : ShapleySnowSG.Kernel.IsMatVal A w) :
    ShapleySnowSG.Kernel.IsMatVal B ((w - c) / R) := by
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  refine ⟨x, hx, y, hy, fun j => ?_, fun i => ?_⟩
  · have hs : ∑ i, x i * B i j = (∑ i, x i * A i j - c) / R := by
      simp_rw [hB]
      have : ∑ i, x i * ((A i j - c) / R) = (∑ i, x i * A i j - c * ∑ i, x i) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hx.2, mul_one]
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith [h1 j]) hR.le
  · have hs : ∑ j, B i j * y j = (∑ j, A i j * y j - c) / R := by
      simp_rw [hB]
      have : ∑ j, (A i j - c) / R * y j = (∑ j, A i j * y j - c * ∑ j, y j) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hy.2, mul_one]
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith [h2 i]) hR.le
noncomputable def normGame (Γ : StochasticGame Z I J) (c R : ℝ) : StochasticGame Z I J :=
  ⟨fun z a b => (Γ.r z a b - c) / R, Γ.p⟩
lemma discValue_normGame (Γ : StochasticGame Z I J) (c R : ℝ) (hR : 0 < R) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (z : Z) :
    (normGame Γ c R).discValue lam z = (Γ.discValue lam z - c) / R := by
  have hspec := discValue_spec Γ lam h0 h1
  have hspec' := discValue_spec (normGame Γ c R) lam h0 h1
  have hfix : (normGame Γ c R).IsShapleyFixed lam (fun z => (Γ.discValue lam z - c) / R) := by
    intro z
    refine isMatVal_affine _ _ _ c R hR (fun i j => ?_) (hspec.1 z)
    simp only [StochasticGame.localGame, Matrix.of_apply, normGame]
    have hsum : ∑ z', ((Γ.p z i j) z').toReal * ((Γ.discValue lam z' - c) / R)
        = (∑ z', ((Γ.p z i j) z').toReal * Γ.discValue lam z' - c) / R := by
      have : ∑ z', ((Γ.p z i j) z').toReal * ((Γ.discValue lam z' - c) / R)
          = (∑ z', ((Γ.p z i j) z').toReal * Γ.discValue lam z'
              - c * ∑ z', ((Γ.p z i j) z').toReal) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, pmf_sum_toReal, mul_one]
    rw [hsum]; field_simp; ring
  have := hspec'.2.1 _ hfix
  rw [← this]
end T1
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter Finset
namespace StochGameMemory
namespace T1
lemma rpow_K0 (γ : ℝ) (hγ : 1 < γ) (n : ℕ) (hn : 1 ≤ n) :
    γ ^ (4 / Real.log γ * Real.log n) = (n : ℝ) ^ 4 := by
  have hl : 0 < Real.log γ := Real.log_pos hγ
  rw [Real.rpow_def_of_pos (by linarith)]
  have : Real.log γ * (4 / Real.log γ * Real.log n) = ((4 : ℕ) : ℝ) * Real.log n := by
    field_simp; push_cast; ring
  rw [this, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
lemma pow_ge_of_le (γ : ℝ) (hγ : 1 < γ) (x : ℝ) (k : ℕ) (hk : x ≤ k) : γ ^ x ≤ γ ^ k := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hγ.le hk
variable {Z I J : Type*}
lemma mem_tail_b (P : Measure (Play Z ℕ I J)) [IsProbabilityMeasure P] (γ M : ℝ) (hγ : 1 < γ)
    (hM : 2 ≤ M) (N : ℕ) (hN : 0 < N) (κ : ℕ → ℕ) (hmem : ∀ m : ℕ, (m : ℝ) ≤ N * ((κ m : ℝ) + 1))
    (hGM : ∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (γ ^ k * M)))
    (n : ℕ) (hn : 1 ≤ n) :
    P {ω | N * (4 / Real.log γ + 2) * Real.log n ≤ (maxMem ω n : ℝ)} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; simp
  set K₀ := 4 / Real.log γ with hK₀
  have hl : 0 < Real.log γ := Real.log_pos hγ
  have hK₀pos : 0 < K₀ := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
  have hlogn : 1 / 2 < Real.log n := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    linarith
  set k := ⌈K₀ * Real.log n⌉₊ with hk
  have hsub : {ω : Play Z ℕ I J | N * (K₀ + 2) * Real.log n ≤ (maxMem ω n : ℝ)} ⊆
      ⋃ i ∈ Icc 1 n, {ω | k ≤ κ (memAt ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Icc 1 n) ⟨1, by simp; omega⟩ (memAt ω)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨i, hi, ?_⟩
    have h1 : (maxMem ω n : ℝ) = (memAt ω i : ℕ) := by
      unfold maxMem; rw [heq]
    have h2 := hmem (memAt ω i)
    have h3 : N * (K₀ + 2) * Real.log n ≤ N * ((κ (memAt ω i) : ℝ) + 1) := by linarith
    have h4 : (K₀ + 2) * Real.log n ≤ (κ (memAt ω i) : ℝ) + 1 := by
      have := (mul_le_mul_iff_right₀ hNr).1 (by linarith [h3] : (N:ℝ) * ((K₀ + 2) * Real.log n) ≤ N * ((κ (memAt ω i) : ℝ) + 1))
      exact this
    apply Nat.ceil_le.2
    nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hγk : (n : ℝ) ^ 4 ≤ γ ^ k := by
    rw [← rpow_K0 γ hγ n (by omega)]; exact pow_ge_of_le γ hγ _ k (Nat.le_ceil _)
  have hterm : ∀ i ∈ Icc 1 n, P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((n : ℝ) - 1)) / ((n : ℝ) ^ 4 * M)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    refine (hGM i k hi.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.2
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    apply div_le_div₀ (by nlinarith) (by nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hγk (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : (M + 2 * ((n : ℝ) - 1)) ≤ n * M := by nlinarith
  have hn0 : (0:ℝ) < n := by linarith
  have : (n : ℝ) * (M + 2 * ((n : ℝ) - 1)) * (n : ℝ) ^ 2 ≤ (n:ℝ) * (n * M) * n ^ 2 := by
    gcongr
  nlinarith [this]
lemma mem_as_c (P : Measure (Play Z ℕ I J)) [IsProbabilityMeasure P] (K : ℝ)
    (hb : ∀ n : ℕ, 1 ≤ n → P {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2)) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ => (((maxMem ω n : ℝ) / Real.log n : ℝ) : EReal)) atTop ≤
      (K : EReal) := by
  set s : ℕ → Set (Play Z ℕ I J) := fun n =>
    if n = 0 then ∅ else {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} with hs
  have hsle : ∀ n, P (s n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hs, hn]
    · simp only [hs, hn, if_false]; exact hb n (Nat.one_le_iff_ne_zero.2 hn)
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 (by norm_num)
  have htop : ∑' n, P (s n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htop] with ω hω
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω, eventually_ge_atTop 2] with n hn hn2
  have hn0 : n ≠ 0 := by omega
  simp only [hs, hn0, if_false, Set.mem_ofPred_eq, not_le] at hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hlog]
  linarith
lemma mem_unif_d (P : Measure (Play Z ℕ I J)) [IsProbabilityMeasure P] (γ M : ℝ) (hγ : 1 < γ)
    (hM : 2 ≤ M) (N : ℕ) (hN : 0 < N) (κ : ℕ → ℕ) (hmem : ∀ m : ℕ, (m : ℝ) ≤ N * ((κ m : ℝ) + 1))
    (hGM : ∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (γ ^ k * M)))
    (ε : ℝ) (hε : 0 < ε) (nε : ℝ)
    (hnε : N * (1 + max 0 (Real.log (2 * ((∑' n : ℕ, 1 / (n : ℝ) ^ 2) + 1) / ε) / Real.log γ)) ≤ nε) :
    P {ω | ∃ n : ℕ, 1 ≤ n ∧ nε + N * (4 / Real.log γ + 2) * Real.log n < ((memAt ω n : ℕ) : ℝ)} <
      ENNReal.ofReal ε := by
  set S := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hS
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set T := 2 * (S + 1) / ε with hT
  have hT0 : 0 < T := by positivity
  set K₀ := 4 / Real.log γ with hK₀
  have hl : 0 < Real.log γ := Real.log_pos hγ
  have hK₀pos : 0 < K₀ := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set u := nε / N - 1 with hu
  have hu0 : max 0 (Real.log T / Real.log γ) ≤ u := by
    rw [hu, le_sub_iff_add_le, le_div_iff₀ hNr]; linarith
  have hγu : T ≤ γ ^ u := by
    calc T = γ ^ (Real.log T / Real.log γ) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl.ne', Real.exp_log hT0]
      _ ≤ γ ^ u := Real.rpow_le_rpow_of_exponent_le hγ.le ((le_max_right _ _).trans hu0)
  set kn : ℕ → ℕ := fun n => ⌈u + K₀ * Real.log n⌉₊ with hkn
  set A : ℕ → Set (Play Z ℕ I J) := fun n => if n = 0 then ∅ else {ω | kn n ≤ κ (memAt ω n)}
    with hA
  have hsub : {ω : Play Z ℕ I J | ∃ n : ℕ, 1 ≤ n ∧
      nε + N * (K₀ + 2) * Real.log n < ((memAt ω n : ℕ) : ℝ)} ⊆ ⋃ n, A n := by
    intro ω ⟨n, hn, hlt⟩
    simp only [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    have hn0 : n ≠ 0 := by omega
    simp only [hA, hn0, if_false, Set.mem_ofPred_eq, hkn]
    apply Nat.ceil_le.2
    have h2 := hmem (memAt ω n)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h3 : nε + N * (K₀ + 2) * Real.log n < N * ((κ (memAt ω n) : ℝ) + 1) := by linarith
    have h4 : nε / N + (K₀ + 2) * Real.log n < (κ (memAt ω n) : ℝ) + 1 := by
      rw [div_add' _ _ _ hNr.ne', div_lt_iff₀ hNr]; nlinarith
    rw [hu]; nlinarith
  have hAle : ∀ n, P (A n) ≤ ENNReal.ofReal ((1 / T) * (1 / (n : ℝ) ^ 2)) := by
    intro n
    by_cases hn0 : n = 0
    · simp [hA, hn0]
    simp only [hA, hn0, if_false]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    refine (hGM n (kn n) hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : T * (n : ℝ) ^ 4 ≤ γ ^ (kn n) := by
      calc T * (n : ℝ) ^ 4 ≤ γ ^ u * γ ^ (K₀ * Real.log n) := by
              rw [rpow_K0 γ hγ n hn]; gcongr
        _ = γ ^ (u + K₀ * Real.log n) := (Real.rpow_add (by linarith) _ _).symm
        _ ≤ γ ^ (kn n) := pow_ge_of_le γ hγ _ _ (Nat.le_ceil _)
    have hMn : M + 2 * ((n : ℝ) - 1) ≤ n * M := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc M + 2 * ((n : ℝ) - 1) ≤ n * M := hMn
      _ ≤ (1 / T) * (1 / (n : ℝ) ^ 2) * (T * (n : ℝ) ^ 4 * M) := by
          field_simp; nlinarith
      _ ≤ (1 / T) * (1 / (n : ℝ) ^ 2) * (γ ^ (kn n) * M) := by gcongr
  calc P _ ≤ P (⋃ n, A n) := measure_mono hsub
    _ ≤ ∑' n, P (A n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / T) * (1 / (n : ℝ) ^ 2)) := ENNReal.tsum_le_tsum hAle
    _ = ENNReal.ofReal ((1 / T) * S) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left _),
            tsum_mul_left]
    _ < ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_lt_ofReal_iff hε, hT]
          rw [one_div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
end T1
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter Finset Topology
namespace StochGameMemory
namespace T1
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
lemma gammaN_norm (Γ : StochasticGame Z I J) (c R : ℝ) (hR : 0 < R) {Mem : Type*}
    (P : Measure (Play Z Mem I J)) [IsProbabilityMeasure P] (B : ℝ)
    (hB : ∀ z a b, |(normGame Γ c R).r z a b| ≤ B) (n : ℕ) (hn : 1 ≤ n) :
    gammaN Γ P n = R * gammaN (normGame Γ c R) P n + c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpt : ∀ ω : Play Z Mem I J, avgPayoff Γ ω n = R * avgPayoff (normGame Γ c R) ω n + c := by
    intro ω
    unfold avgPayoff stagePayoff
    have h1 : ∀ t ∈ Icc 1 n, Γ.r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j
        = R * (normGame Γ c R).r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j + c := by
      intro t _; simp only [normGame]; field_simp; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  have hint : Integrable (fun ω => avgPayoff (normGame Γ c R) ω n) P := by
    unfold avgPayoff
    refine Integrable.const_mul (integrable_finset_sum _ fun t _ => ?_) _
    refine Integrable.of_bound ?_ B (Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := fun s : Stage Z Mem I J =>
        (normGame Γ c R).r s.z s.i s.j)).comp (measurable_pi_apply (t - 1))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hB _ _ _
  unfold gammaN
  simp_rw [hpt]
  rw [integral_add (hint.const_mul R) (integrable_const c), integral_const_mul, integral_const]
  simp
lemma playMeasure_normGame (Γ : StochasticGame Z I J) (c R : ℝ) {Mem : Type*} [Countable Mem]
    (m₁ : Mem) (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) :
    (normGame Γ c R).playMeasure m₁ upd act τ z₁ = Γ.playMeasure m₁ upd act τ z₁ := rfl
lemma lamLog_mem (s : ℝ) (hs : 4 ≤ s) : 0 < lamLog s ∧ lamLog s < 1 := by
  have hl : 1 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  unfold lamLog
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; nlinarith
lemma sOf_ge (ε M : ℝ) (hε : 0 < ε) (hM : 0 ≤ M) (k : ℕ) : M ≤ sOf ε M k := by
  unfold sOf gammaEps
  have : (1 : ℝ) ≤ (1 + ε / 9) ^ k := one_le_pow₀ (by linarith [div_pos hε (by norm_num : (0:ℝ) < 9)])
  nlinarith
theorem main
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : StationaryMemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤
              gammaN Γ (Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁) n) ∧
          (∀ n : ℕ, 1 ≤ n →
            Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
                {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
              ENNReal.ofReal (1 / (n : ℝ) ^ 2)) ∧
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁),
            limsup (fun n : ℕ => (((maxMem ω n : ℝ) / Real.log n : ℝ) : EReal)) atTop ≤
              (K : EReal)) ∧
          Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
              {ω | ∃ n : ℕ, 1 ≤ n ∧ nε + K * Real.log n < ((memAt ω n : ℕ) : ℝ)} <
            ENNReal.ofReal ε := by
  classical
  set rmin : ℝ := (Finset.univ : Finset (Z × I × J)).inf' Finset.univ_nonempty
    (fun x => Γ.r x.1 x.2.1 x.2.2) with hrmin_def
  set rmax : ℝ := (Finset.univ : Finset (Z × I × J)).sup' Finset.univ_nonempty
    (fun x => Γ.r x.1 x.2.1 x.2.2) with hrmax_def
  have hlo : ∀ z a b, rmin ≤ Γ.r z a b := fun z a b =>
    Finset.inf'_le (fun x : Z × I × J => Γ.r x.1 x.2.1 x.2.2) (Finset.mem_univ (z, a, b))
  have hhi : ∀ z a b, Γ.r z a b ≤ rmax := fun z a b =>
    Finset.le_sup' (fun x : Z × I × J => Γ.r x.1 x.2.1 x.2.2) (Finset.mem_univ (z, a, b))
  set R : ℝ := max (rmax - rmin) 1 with hR_def
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  set Γ' := normGame Γ rmin R with hΓ'
  have hr' : ∀ z a b, 0 ≤ Γ'.r z a b ∧ Γ'.r z a b ≤ 1 := by
    intro z a b
    show 0 ≤ (Γ.r z a b - rmin) / R ∧ (Γ.r z a b - rmin) / R ≤ 1
    constructor
    · exact div_nonneg (by linarith [hlo z a b]) hR.le
    · rw [div_le_one hR]; linarith [hhi z a b, le_max_left (rmax - rmin) 1]
  have hv01' : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ'.discValue lam z ∧ Γ'.discValue lam z ≤ 1 := by
    intro lam h0 h1 z
    have hs := discValue_spec Γ' lam h0 h1.le
    exact ⟨hs.2.2.2.1 0 (fun z a b => (hr' z a b).1) z, hs.2.2.2.2 1 (fun z a b => (hr' z a b).2) z⟩
  set N := Fintype.card Z with hN_def
  have hN : 0 < N := Fintype.card_pos
  set e := Fintype.equivFin Z with he
  refine ⟨N * (320 * R + 2), by positivity, ?_⟩
  intro ε hε
  set ε' := min (ε / R) (1 / 8) with hε'_def
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'R : R * ε' ≤ ε := by
    have := min_le_left (ε / R) (1 / 8); rw [← hε'_def, le_div_iff₀ hR] at this; linarith
  obtain ⟨β, C, lam₁, hβ, hC, hlam₁, hhol⟩ := discValue_holder_at_zero Γ
  set V : Z → ℝ := fun z => (Γ.limValue z - rmin) / R with hV
  have hlam1' : 0 < min lam₁ 1 := lt_min hlam₁ one_pos
  have hw : ∀ lam : ℝ, 0 < lam → lam < min lam₁ 1 → ∀ z,
      |(fun lam z => Γ'.discValue lam z) lam z - V z| ≤ C * lam ^ β := by
    intro lam h0 h1 z
    show |Γ'.discValue lam z - V z| ≤ C * lam ^ β
    rw [hΓ', discValue_normGame Γ rmin R hR lam h0 (h1.trans_le (min_le_right _ _)).le z]
    have : (Γ.discValue lam z - rmin) / R - V z = (Γ.discValue lam z - Γ.limValue z) / R := by
      simp only [hV]; ring
    rw [this, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have h := hhol lam h0 (h1.trans_le (min_le_left _ _)) z
    have : 0 ≤ C * lam ^ β := by positivity
    nlinarith
  have hV0 : ∀ z, 0 ≤ V z := by
    intro z
    simp only [hV]
    apply div_nonneg _ hR.le
    by_contra hneg
    push Not at hneg
    have hδ : 0 < rmin - Γ.limValue z := by linarith
    have ht : Tendsto (fun lam : ℝ => C * lam ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun lam : ℝ => lam ^ β) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto
        rwa [Real.zero_rpow hβ.ne'] at this
      have := h0.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), C * lam ^ β < rmin - Γ.limValue z ∧
        lam ∈ Set.Ioo 0 (min lam₁ 1) :=
      (ht.eventually (gt_mem_nhds hδ)).and (Ioo_mem_nhdsGT hlam1')
    obtain ⟨lam, h1, h2, h3⟩ := hev.exists
    have hh := hhol lam h2 (h3.trans_le (min_le_left _ _)) z
    have hge := (discValue_spec Γ lam h2 (h3.le.trans (min_le_right _ _))).2.2.2.1 rmin hlo z
    have := (abs_le.1 hh).2
    linarith
  obtain ⟨M₁, hM₁0, hM₁⟩ := lamLog_value_conditions (fun lam z => Γ'.discValue lam z) V β C
    (min lam₁ 1) hβ hC hlam1' hw ε' hε'0 hε'1
  obtain ⟨M₀, hM₀0, hGA⟩ := general_payoff_bound Γ' hr' hv01' ε' hε'0 hε'1
  set M := max (max M₀ M₁) 4 with hM_def
  have hM4 : 4 ≤ M := le_max_right _ _
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMM₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hxex : ∀ lam : ℝ, ∃ x : Z → PMF I, 0 < lam → lam < 1 → Γ'.IsDiscOptimalStationary lam x := by
    intro lam
    by_cases h : 0 < lam ∧ lam < 1
    · obtain ⟨x, hx⟩ := (discValue_spec Γ' lam h.1 h.2.le).2.2.1
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨fun _ => PMF.pure (Classical.arbitrary I), fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose x hx using hxex
  let enc : ℕ → Z → ℕ := fun k z => 1 + k * N + ((e z : Fin N) : ℕ)
  let κ : ℕ → ℕ := fun m => if m = 0 then 0 else (m - 1) / N
  let zh : ℕ → Z := fun m => e.symm ⟨(m - 1) % N, Nat.mod_lt _ hN⟩
  let xhat : Z → ℕ → I → J → ℝ := fun _ m a b => if m = 0 then 1 else Γ'.r (zh m) a b
  have henc0 : ∀ k z, enc k z ≠ 0 := fun k z => by simp [enc]
  have hencsub : ∀ k z, enc k z - 1 = ((e z : Fin N) : ℕ) + k * N := fun k z => by
    simp only [enc]; omega
  have hκenc : ∀ k z, κ (enc k z) = k := by
    intro k z
    simp only [κ, henc0 k z, if_false, hencsub]
    rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (e z).isLt, zero_add]
  have hzh : ∀ k z, zh (enc k z) = z := by
    intro k z
    simp only [zh, hencsub]
    have : (⟨(((e z : Fin N) : ℕ) + k * N) % N, Nat.mod_lt _ hN⟩ : Fin N) = e z := by
      ext; simp only [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (e z).isLt
    rw [this, Equiv.symm_apply_apply]
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hmem : ∀ m : ℕ, (m : ℝ) ≤ N * ((κ m : ℝ) + 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 := Nat.lt_mul_div_succ (m - 1) hN
      have h2 : m ≤ N * ((m - 1) / N + 1) := by omega
      simp only [κ, hm, if_false]
      exact_mod_cast h2
  have hx01 : ∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1 := by
    intro z m a b
    by_cases hm : m = 0
    · simp [xhat, hm]
    · simp only [xhat, hm, if_false]; exact hr' _ _ _
  have hxenc : ∀ k z a b, xhat z (enc k z) a b = Γ'.r z a b := by
    intro k z a b; simp only [xhat, henc0 k z, if_false, hzh]
  have hxm1 : ∀ z a b, Γ'.r z a b ≤ xhat z 0 a b := by
    intro z a b; simp only [xhat, if_true]; exact (hr' z a b).2
  let σm : StationaryMemoryProcess Z I J ℕ := fun m a b z' =>
    Γ'.encUpdate ε' M lamLog κ enc xhat 0 z' m a b z'
  let σα : StationaryMemStrategy Z I ℕ := fun z m => x (lamLog (sOf ε' M (κ m))) z
  have hγ' : 1 < gammaEps ε' := by unfold gammaEps; linarith [div_pos hε'0 (by norm_num : (0:ℝ) < 9)]
  have hlogγ : 0 < Real.log (gammaEps ε') := Real.log_pos hγ'
  set S := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hS
  set nε : ℝ := max (max (72 / (ε' ^ 2 * lamLog M))
    (N * (1 + max 0 (Real.log (2 * (S + 1) / ε) / Real.log (gammaEps ε'))))) 1 with hnε_def
  have hlamM := lamLog_mem M hM4
  refine ⟨σm, σα, N * (4 / Real.log (gammaEps ε') + 2), nε,
    mul_pos (Nat.cast_pos.2 hN) (add_pos (div_pos (by norm_num) hlogγ) two_pos),
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_, ?_⟩
  · 
    intro hε1
    have hlb : ε' / 10 ≤ Real.log (gammaEps ε') := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < gammaEps ε')
      have : ε' / 10 ≤ 1 - (gammaEps ε')⁻¹ := by
        unfold gammaEps
        rw [show (1 : ℝ) - (1 + ε' / 9)⁻¹ = ε' / (9 + ε') by field_simp; ring]
        exact div_le_div_of_nonneg_left hε'0.le (by linarith) (by linarith)
      linarith
    have hε8 : ε ≤ 8 * R * ε' := by
      rcases min_choice (ε / R) (1 / 8) with h | h
      · rw [← hε'_def] at h; rw [h]; field_simp; nlinarith
      · rw [← hε'_def] at h; rw [h]; nlinarith
    have h4 : 4 / Real.log (gammaEps ε') ≤ 320 * R / ε := by
      calc 4 / Real.log (gammaEps ε') ≤ 4 / (ε' / 10) := by gcongr
        _ = 40 / ε' := by field_simp; norm_num
        _ ≤ 320 * R / ε := by
          rw [div_le_div_iff₀ hε'0 hε]; nlinarith
    rw [le_div_iff₀ hε]
    have hNr : (0 : ℝ) ≤ N := by positivity
    have h5 : 4 / Real.log (gammaEps ε') * ε ≤ 320 * R := by
      rwa [le_div_iff₀ hε] at h4
    nlinarith
  intro τ z₁
  have hPeq : Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁ =
      Γ'.playMeasure 0 (Γ'.encUpdate ε' M lamLog κ enc xhat)
        (StochasticGame.encAct ε' M lamLog κ x) τ z₁ := by
    rw [hΓ', playMeasure_normGame]; rfl
  set P := Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁ with hP
  haveI : IsProbabilityMeasure P := by
    rw [hPeq]; unfold StochasticGame.playMeasure; infer_instance
  have hdrift : ∀ z m a b z', xhat z m a b -
      Γ'.discValue (lamLog (sOf ε' M (κ m))) z' + ε' / 2 ≤ 2 := by
    intro z m a b z'
    have hs := lamLog_mem (sOf ε' M (κ m)) (hM4.trans (sOf_ge ε' M hε'0 (by linarith) _))
    have := (hv01' _ hs.1 hs.2 z').1
    linarith [(hx01 z m a b).2]
  have hGM := (general_memory_bound Γ' ε' M hε'0 (by linarith) lamLog κ enc xhat hκenc hdrift 0 hκ0
    (StochasticGame.encAct ε' M lamLog κ x) τ z₁ P hPeq).2
  have hb := mem_tail_b P (gammaEps ε') M hγ' (by linarith) N hN κ hmem hGM
  refine ⟨?_, hb, mem_as_c P _ hb, ?_⟩
  · intro n hn
    have hn1' : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn1'
    obtain ⟨h23, h24, h22⟩ := hGA M hMM₀ (hM₁ M hMM₁).1 V hV0 (hM₁ M hMM₁).2 x
      (fun lam h0 h1 => hx lam h0 h1) κ enc xhat 0 hκenc hκ0 hx01 hxenc hxm1 τ z₁ P hPeq n hn1
    have hnbig : 72 / (ε' ^ 2 * lamLog M) ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have h9 : 9 / (n * ε' * lamLog M) ≤ ε' / 8 := by
      have hn0 : (0:ℝ) < n := by linarith
      rw [div_le_iff₀ (mul_pos (mul_pos hn0 hε'0) hlamM.1)]
      rw [div_le_iff₀ (mul_pos (pow_pos hε'0 2) hlamM.1)] at hnbig
      nlinarith
    have hg := gammaN_norm Γ rmin R hR P 1 (fun z a b => by
      rw [abs_le]; exact ⟨by linarith [(hr' z a b).1], (hr' z a b).2⟩) n hn1
    have hg' : V z₁ - ε' ≤ gammaN Γ' P n := by linarith
    rw [hg]
    have : Γ.limValue z₁ = R * V z₁ + rmin := by simp only [hV]; field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hg' hR.le
    nlinarith
  · exact mem_unif_d P (gammaEps ε') M hγ' (by linarith) N hN κ hmem hGM ε hε nε
      ((le_max_right _ _).trans (le_max_left _ _))
end T1
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : StationaryMemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤
              gammaN Γ (Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁) n) ∧
          (∀ n : ℕ, 1 ≤ n →
            Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
                {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
              ENNReal.ofReal (1 / (n : ℝ) ^ 2)) ∧
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁),
            limsup (fun n : ℕ => (((maxMem ω n : ℝ) / Real.log n : ℝ) : EReal)) atTop ≤
              (K : EReal)) ∧
          Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
              {ω | ∃ n : ℕ, 1 ≤ n ∧ nε + K * Real.log n < ((memAt ω n : ℕ) : ℝ)} <
            ENNReal.ofReal ε :=
  StochGameMemory.T1.main Γ
