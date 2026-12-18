-- Prove2me | solution 1 for RandQLDPCGV.corollary_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:51:04.727137+00:00
-- url     : https://prove2.me/submissions/6252b655-30bc-4305-afc1-3cd216520799

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Definitions.hex_23.hex_8e.Def_RandQLDPCGV_Channels

open RandQLDPCGV
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
namespace C39

open Real

variable {p : ℕ} [Fact p.Prime]

/-- `e^x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`. -/
lemma exp_le_quad (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp [Finset.sum_range_succ] at this
  nlinarith [sq_nonneg x]

lemma errProb_nonneg {ι : Type*} [Fintype ι] (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν)
    (e : QV p ι) : 0 ≤ errProb ν e :=
  Finset.prod_nonneg fun i _ => hν.1 _

lemma sum_errProb {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν) :
    ∑ e : QV p ι, errProb ν e = 1 := by
  unfold errProb
  rw [← Fintype.prod_sum (fun _ (a : ZMod p × ZMod p) => ν a)]
  simp [hν.2]

/-- The Rényi-type tail bound `Pr[P(e) < t] ≤ t^s ∑_e P(e)^{1−s}`. -/
lemma tail_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν)
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht : 0 < t) :
    ∑ e : QV p ι, (if errProb ν e < t then errProb ν e else 0) ≤
      t ^ s * (∑ a : ZMod p × ZMod p, ν a ^ (1 - s)) ^ Fintype.card ι := by
  have hprod : ∀ e : QV p ι, errProb ν e ^ (1 - s) = ∏ i, ν (e i) ^ (1 - s) := by
    intro e
    unfold errProb
    rw [Real.finset_prod_rpow _ _ (fun i _ => hν.1 _)]
  have hsum : ∑ e : QV p ι, errProb ν e ^ (1 - s) =
      (∑ a : ZMod p × ZMod p, ν a ^ (1 - s)) ^ Fintype.card ι := by
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun _ (a : ZMod p × ZMod p) => ν a ^ (1 - s))]
    simp
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hP := errProb_nonneg ν hν e
  split_ifs with hlt
  · -- `P = P^{1−s} P^s ≤ P^{1−s} t^s`
    have h1 : errProb ν e = errProb ν e ^ (1 - s) * errProb ν e ^ s := by
      rcases eq_or_lt_of_le hP with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hpos]
        simp
    calc errProb ν e = errProb ν e ^ (1 - s) * errProb ν e ^ s := h1
      _ ≤ errProb ν e ^ (1 - s) * t ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP hlt.le hs0.le) (Real.rpow_nonneg hP _)
      _ = t ^ s * errProb ν e ^ (1 - s) := mul_comm _ _
  · exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hP _)

/-- `∑_a ν(a)^{1−s} ≤ 1 + s H + s² K` for small `s`. -/
lemma renyi_le (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν) (M : ℝ)
    (hM : ∀ a, 0 < ν a → -Real.log (ν a) ≤ M) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hsM : s * M ≤ 1) :
    ∑ a : ZMod p × ZMod p, ν a ^ (1 - s) ≤
      1 + s * (∑ a, Real.negMulLog (ν a)) + s ^ 2 * (∑ a, ν a * Real.log (ν a) ^ 2) := by
  have key : ∀ a, ν a ^ (1 - s) ≤ ν a + s * Real.negMulLog (ν a) + s ^ 2 * (ν a * Real.log (ν a) ^ 2) := by
    intro a
    rcases eq_or_lt_of_le (hν.1 a) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]
      simp
    · have hl : 0 ≤ -Real.log (ν a) := by
        have : ν a ≤ 1 := by
          have := Finset.single_le_sum (fun b _ => hν.1 b) (Finset.mem_univ a)
          rw [hν.2] at this
          exact this
        have := Real.log_nonpos (hν.1 a) this
        linarith
      have hx0 : 0 ≤ s * -Real.log (ν a) := mul_nonneg hs0.le hl
      have hx1 : s * -Real.log (ν a) ≤ 1 := by
        calc s * -Real.log (ν a) ≤ s * M := mul_le_mul_of_nonneg_left (hM a hpos) hs0.le
          _ ≤ 1 := hsM
      have he := exp_le_quad (s * -Real.log (ν a)) hx0 hx1
      have hrw : ν a ^ (1 - s) = ν a * Real.exp (s * -Real.log (ν a)) := by
        rw [Real.rpow_def_of_pos hpos, show Real.log (ν a) * (1 - s) = Real.log (ν a) + s * -Real.log (ν a) by ring,
          Real.exp_add, Real.exp_log hpos]
      rw [hrw, Real.negMulLog]
      have := mul_le_mul_of_nonneg_left he (hν.1 a)
      nlinarith [this]
  calc ∑ a : ZMod p × ZMod p, ν a ^ (1 - s)
      ≤ ∑ a : ZMod p × ZMod p, (ν a + s * Real.negMulLog (ν a) + s ^ 2 * (ν a * Real.log (ν a) ^ 2)) :=
        Finset.sum_le_sum fun a _ => key a
    _ = 1 + s * (∑ a, Real.negMulLog (ν a)) + s ^ 2 * (∑ a, ν a * Real.log (ν a) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hν.2, ← Finset.mul_sum, ← Finset.mul_sum]

end C39

namespace C39

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- A syndrome decoder returning an element of `T` in the syndrome class when there is one. -/
lemma decoder_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Submodule (ZMod p) (QV p ι))
    (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν) (T : Finset (QV p ι)) :
    pauliFailProb L ν ≤ ∑ e, (if e ∈ T then 0 else errProb ν e) +
      ∑ e ∈ T, errProb ν e * ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L).card : ℝ) := by
  have hDex : ∃ D : QV p ι → QV p ι, IsSyndromeDecoder L D ∧
      ∀ e ∈ T, D e ∈ T ∧ e - D e ∈ sympPerp L := by
    let f : QV p ι ⧸ sympPerp L → QV p ι := fun c =>
      if h : ∃ e' ∈ T, Submodule.Quotient.mk e' = c then Classical.choose h else 0
    refine ⟨fun e => f (Submodule.Quotient.mk e), ?_, ?_⟩
    · intro e e' he
      have : (Submodule.Quotient.mk e : QV p ι ⧸ sympPerp L) = Submodule.Quotient.mk e' :=
        (Submodule.Quotient.eq _).mpr he
      simp only [this]
    · intro e heT
      have hex : ∃ e' ∈ T, (Submodule.Quotient.mk e' : QV p ι ⧸ sympPerp L) = Submodule.Quotient.mk e :=
        ⟨e, heT, rfl⟩
      have hDe : f (Submodule.Quotient.mk e) = Classical.choose hex := by
        simp only [f, dif_pos hex]
      obtain ⟨hT', hcls⟩ := Classical.choose_spec hex
      show f (Submodule.Quotient.mk e) ∈ T ∧ e - f (Submodule.Quotient.mk e) ∈ sympPerp L
      rw [hDe]
      refine ⟨hT', ?_⟩
      have := (Submodule.Quotient.eq _).mp hcls
      have h2 := (sympPerp L).neg_mem this
      simpa using h2
  obtain ⟨D, hD, hDT⟩ := hDex
  have hnn : ∀ e : QV p ι, 0 ≤ errProb ν e := errProb_nonneg ν hν
  have hfail0 : ∀ D' : {D : QV p ι → QV p ι // IsSyndromeDecoder L D},
      0 ≤ decoderFailProb L ν D'.1 := by
    intro D'
    unfold decoderFailProb
    apply Finset.sum_nonneg
    intro e _
    split_ifs
    · exact le_rfl
    · exact hnn e
  have h1 : pauliFailProb L ν ≤ decoderFailProb L ν D := by
    unfold pauliFailProb
    have hbdd : BddBelow (Set.range fun D' : {D : QV p ι → QV p ι // IsSyndromeDecoder L D} =>
        decoderFailProb L ν D'.1) := ⟨0, by rintro _ ⟨D', rfl⟩; exact hfail0 D'⟩
    exact ciInf_le hbdd ⟨D, hD⟩
  refine h1.trans ?_
  unfold decoderFailProb
  have hpt : ∀ e : QV p ι, (if e - D e ∈ L then (0 : ℝ) else errProb ν e) ≤
      (if e ∈ T then 0 else errProb ν e) +
        (if e ∈ T then errProb ν e * ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L).card : ℝ)
          else 0) := by
    intro e
    by_cases heT : e ∈ T
    · rw [if_pos heT, if_pos heT, zero_add]
      obtain ⟨hT', hperp⟩ := hDT e heT
      split_ifs with hL
      · exact mul_nonneg (hnn e) (Nat.cast_nonneg _)
      · have hmem : D e ∈ T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L := by
          rw [Finset.mem_filter]
          refine ⟨hT', ?_, hperp, hL⟩
          intro heq
          apply hL
          rw [heq, sub_self]
          exact L.zero_mem
        have hc : (1 : ℝ) ≤ ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
        nlinarith [hnn e]
    · rw [if_neg heT, if_neg heT, add_zero]
      split_ifs
      · exact hnn e
      · exact le_rfl
  calc ∑ e, (if e - D e ∈ L then (0 : ℝ) else errProb ν e)
      ≤ ∑ e, ((if e ∈ T then 0 else errProb ν e) +
        (if e ∈ T then errProb ν e * ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L).card : ℝ)
          else 0)) :=
        Finset.sum_le_sum fun e _ => hpt e
    _ = ∑ e, (if e ∈ T then 0 else errProb ν e) +
        ∑ e ∈ T, errProb ν e * ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals L).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        congr 2
        ext e
        simp

end C39

set_option maxHeartbeats 2000000 in
/-- Corollary 3.9 (arXiv:2610.02648v1, p. 13), for every Random-Model-1 ensemble satisfying the
pointwise bound Eq. (1): for a single-qudit Pauli error distribution `ν` and `ε > 0` there is a
`γ > 0` (the parameter of the rate-one ensemble) and `c > 0` such that for every rate
`R ≤ 1 − H_2(ν)/log_2 p − ε` and every large `N = mn`, if the ensemble `{Φ(L_out)}_Φ` of rate `R`
satisfies Eq. (1) with this `γ`, then with probability at least `1 − exp(−cN)` a random code has
decoding error at most `exp(−cN)` on the memoryless Pauli channel `ν`. -/
theorem solution {p : ℕ} [Fact p.Prime] (ν : ZMod p × ZMod p → ℝ) (hν : IsDist ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ γ > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ m * n →
      ∀ R : ℝ, 0 < R → R ≤ 1 - H2 ν / Real.logb 2 p - ε →
      ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      (∀ z : QV p (Fin n × Fin m),
        unifProb (model1Space p (Fin n) (Fin m)) (fun Φ => z ∈ logicals (model1Code Lout Φ)) ≤
          (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - γ))) →
      1 - Real.exp (-c * (m * n)) ≤ unifProb (model1Space p (Fin n) (Fin m))
        (fun Φ => pauliFailProb (model1Code Lout Φ) ν ≤ Real.exp (-c * (m * n))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hP1
  set Hn := ∑ a, Real.negMulLog (ν a) with hHn
  set M := ∑ a, |Real.log (ν a)| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hMb : ∀ a, 0 < ν a → -Real.log (ν a) ≤ M := fun a _ =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun b => |Real.log (ν b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ a))
  set K := ∑ a, ν a * Real.log (ν a) ^ 2 with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => mul_nonneg (hν.1 a) (sq_nonneg _)
  set δ := ε * Real.log p / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set s := min (1 / 2) (min (1 / (M + 1)) (δ / (2 * K + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsM : s * M ≤ 1 := by
    have h1 : s ≤ 1 / (M + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : s * (M + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h1
      exact h1
    nlinarith
  have hsK : s * K ≤ δ / 2 := by
    have h1 : s ≤ δ / (2 * K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : s * (2 * K + 1) ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at h1
      exact h1
    nlinarith
  set θ := min (s * δ / 2) (ε * Real.log p / 4) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  set c := θ / 3 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨ε / 2, by positivity, c, hc0, ⌈Real.log 2 / c⌉₊ + 1, ?_⟩
  intro n m hN R hR0 hR k hk Lout hL hpt
  set N : ℝ := (m : ℝ) * n with hNdef
  have hNcast : ((m * n : ℕ) : ℝ) = N := by rw [hNdef]; push_cast; ring
  have hNge : Real.log 2 / c < N := by
    have h1 := Nat.le_ceil (Real.log 2 / c)
    have h2 : ((⌈Real.log 2 / c⌉₊ + 1 : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hN
    rw [hNcast] at h2
    push_cast at h2
    linarith
  have hN0 : 0 < N := lt_of_le_of_lt (by positivity) hNge
  -- the rate condition in nats
  have hrate : Hn + ε * Real.log p ≤ (1 - R) * Real.log p := by
    have e1 : H2 ν / Real.logb 2 p = Hn / Real.log p := by
      unfold H2 Real.logb
      rw [← hHn]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp
    rw [e1] at hR
    have h1 := mul_le_mul_of_nonneg_right hR hlp.le
    have e2 : (1 - Hn / Real.log p - ε) * Real.log p = Real.log p - Hn - ε * Real.log p := by
      field_simp
    rw [e2] at h1
    nlinarith
  -- the typical set
  set τ := Real.exp (-(N * (Hn + δ))) with hτ
  set T : Finset (QV p (Fin n × Fin m)) := Finset.univ.filter fun e => τ ≤ errProb ν e with hT
  have hPsum : ∑ e ∈ T, errProb ν e ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => C39.errProb_nonneg ν hν e)).trans (C39.sum_errProb ν hν).le
  have hTcard : (T.card : ℝ) ≤ Real.exp (N * (Hn + δ)) := by
    have h1 : (T.card : ℝ) * τ ≤ 1 := by
      calc (T.card : ℝ) * τ = ∑ _e ∈ T, τ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ T, errProb ν e := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
        _ ≤ 1 := hPsum
    have h2 : τ * Real.exp (N * (Hn + δ)) = 1 := by
      rw [hτ, ← Real.exp_add]
      simp
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (N * (Hn + δ))).le
    rw [mul_assoc, h2] at h3
    linarith
  -- the atypical mass
  have htail : ∑ e : QV p (Fin n × Fin m), (if e ∈ T then 0 else errProb ν e) ≤
      Real.exp (-(N * (s * δ / 2))) := by
    have h1 := C39.tail_bound (ι := Fin n × Fin m) ν hν s τ hs0 hs1 (Real.exp_pos _)
    have h2 : ∑ e : QV p (Fin n × Fin m), (if e ∈ T then 0 else errProb ν e) =
        ∑ e : QV p (Fin n × Fin m), (if errProb ν e < τ then errProb ν e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : τ ≤ errProb ν e
      · rw [if_pos (show e ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
          if_neg (not_lt.mpr h)]
      · rw [if_neg (show e ∉ T from fun hm => h (Finset.mem_filter.mp hm).2),
          if_pos (lt_of_not_ge h)]
    rw [h2]
    refine h1.trans ?_
    have h3 := C39.renyi_le ν hν M hMb s hs0 hs1 hsM
    have h4 : ∑ a : ZMod p × ZMod p, ν a ^ (1 - s) ≤ Real.exp (s * (Hn + δ / 2)) := by
      refine h3.trans ?_
      have h5 : 1 + s * Hn + s ^ 2 * K ≤ Real.exp (s * Hn + s ^ 2 * K) := by
        have := Real.add_one_le_exp (s * Hn + s ^ 2 * K)
        linarith
      refine h5.trans (Real.exp_le_exp.mpr ?_)
      have : s ^ 2 * K ≤ s * (δ / 2) := by
        have := mul_le_mul_of_nonneg_left hsK hs0.le
        nlinarith
      nlinarith
    have hcard : Fintype.card (Fin n × Fin m) = m * n := by
      simp [Fintype.card_prod, mul_comm]
    have h0 : 0 ≤ ∑ a : ZMod p × ZMod p, ν a ^ (1 - s) :=
      Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hν.1 a) _
    calc τ ^ s * (∑ a : ZMod p × ZMod p, ν a ^ (1 - s)) ^ Fintype.card (Fin n × Fin m)
        ≤ τ ^ s * (Real.exp (s * (Hn + δ / 2))) ^ (m * n) := by
          rw [hcard]
          gcongr
      _ = Real.exp (-(N * (s * δ / 2))) := by
          rw [hτ, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          rw [hNdef]
          push_cast
          ring
  -- the model-1 sample space
  haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) := Fintype.ofFinite _
  set SPF : Finset (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) :=
    Finset.univ.filter fun Φ => Φ ∈ model1Space p (Fin n) (Fin m) with hSPF
  have hspace : model1Space p (Fin n) (Fin m) = ↑SPF := by
    ext Φ
    simp [hSPF]
  have hunif : ∀ (E : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → Prop) [DecidablePred E],
      unifProb (model1Space p (Fin n) (Fin m)) E = ((SPF.filter E).card : ℝ) / SPF.card := by
    intro E _
    unfold unifProb
    rw [hspace, Set.ncard_coe_finset]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Ψ
    simp
  have hid : (fun _ => LinearMap.id) ∈ SPF := by
    simp only [hSPF, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i u v
    rfl
  have hSPpos : (0 : ℝ) < SPF.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hid⟩
  set W : ℝ := (p : ℝ) ^ (-((m * n : ℕ) : ℝ) * (1 - R - ε / 2)) with hW
  have hW0 : 0 ≤ W := by positivity
  -- counts of `Φ` with a fixed logical
  have hcountΦ : ∀ z : QV p (Fin n × Fin m),
      ((SPF.filter fun Φ => z ∈ logicals (model1Code Lout Φ)).card : ℝ) ≤ W * SPF.card := by
    intro z
    have := hpt z
    rw [hunif, div_le_iff₀ hSPpos] at this
    exact this
  -- the decoder bound for each `Φ`
  set tail := ∑ e : QV p (Fin n × Fin m), (if e ∈ T then 0 else errProb ν e) with htaildef
  have htail0 : 0 ≤ tail := Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact le_rfl
    · exact C39.errProb_nonneg ν hν e
  set Y : (Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin m))) → ℝ := fun Φ =>
    ∑ e ∈ T, errProb ν e *
      ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ) with hY
  have hY0 : ∀ Φ, 0 ≤ Y Φ := fun Φ =>
    Finset.sum_nonneg fun e _ => mul_nonneg (C39.errProb_nonneg ν hν e) (Nat.cast_nonneg _)
  have hfail : ∀ Φ, pauliFailProb (model1Code Lout Φ) ν ≤ tail + Y Φ := fun Φ =>
    C39.decoder_bound (model1Code Lout Φ) ν hν T
  -- the expected value of `Y`
  have hEY : ∑ Φ ∈ SPF, Y Φ ≤ (T.card : ℝ) * W * SPF.card := by
    have h1 : ∀ e ∈ T, ∑ Φ ∈ SPF,
        ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ) ≤
        (T.card : ℝ) * (W * SPF.card) := by
      intro e _
      have hswap : ∑ Φ ∈ SPF,
          ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ) =
          ∑ e' ∈ T, ((SPF.filter fun Φ => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ) := by
        simp only [Finset.card_filter]
        push_cast
        rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ e' ∈ T, ((SPF.filter fun Φ => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ)
          ≤ ∑ _e' ∈ T, W * SPF.card := by
            apply Finset.sum_le_sum
            intro e' _
            refine le_trans ?_ (hcountΦ (e - e'))
            exact_mod_cast Finset.card_le_card (fun Φ hΦ => by
              rw [Finset.mem_filter] at hΦ ⊢
              exact ⟨hΦ.1, hΦ.2.2⟩)
        _ = (T.card : ℝ) * (W * SPF.card) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ Φ ∈ SPF, Y Φ
        = ∑ e ∈ T, errProb ν e * ∑ Φ ∈ SPF,
            ((T.filter fun e' => e' ≠ e ∧ e - e' ∈ logicals (model1Code Lout Φ)).card : ℝ) := by
          simp only [hY]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ T, errProb ν e * ((T.card : ℝ) * (W * SPF.card)) := by
          apply Finset.sum_le_sum
          intro e he
          exact mul_le_mul_of_nonneg_left (h1 e he) (C39.errProb_nonneg ν hν e)
      _ = (∑ e ∈ T, errProb ν e) * ((T.card : ℝ) * (W * SPF.card)) := by rw [Finset.sum_mul]
      _ ≤ 1 * ((T.card : ℝ) * (W * SPF.card)) := by
          apply mul_le_mul_of_nonneg_right hPsum
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hW0 (Nat.cast_nonneg _))
      _ = (T.card : ℝ) * W * SPF.card := by ring
  -- the two exponentially small terms
  have hTW : (T.card : ℝ) * W ≤ Real.exp (-(θ * N)) := by
    have h1 : W = Real.exp (Real.log p * (-N * (1 - R - ε / 2))) := by
      rw [hW, Real.rpow_def_of_pos hP0, hNcast]
    calc (T.card : ℝ) * W ≤ Real.exp (N * (Hn + δ)) * W := mul_le_mul_of_nonneg_right hTcard hW0
      _ = Real.exp (N * (Hn + δ) + Real.log p * (-N * (1 - R - ε / 2))) := by
          rw [h1, ← Real.exp_add]
      _ ≤ Real.exp (-(θ * N)) := by
          apply Real.exp_le_exp.mpr
          have hθ2 : θ ≤ ε * Real.log p / 4 := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_left hrate hN0.le
          have h3 := mul_le_mul_of_nonneg_right hθ2 hN0.le
          rw [hδ]
          nlinarith
  have htail' : tail ≤ Real.exp (-(θ * N)) := by
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have hθ1 : θ ≤ s * δ / 2 := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hθ1 hN0.le
    linarith
  -- Markov's inequality
  set a := Real.exp (-c * (m * n)) with ha
  have ha_eq : a = Real.exp (-(c * N)) := by rw [ha, hNdef]; ring_nf
  have hapos : 0 < a := Real.exp_pos _
  set Bad := SPF.filter fun Φ => ¬ (pauliFailProb (model1Code Lout Φ) ν ≤ a) with hBad
  have hBadcard : (Bad.card : ℝ) * a ≤ SPF.card * (2 * Real.exp (-(θ * N))) := by
    calc (Bad.card : ℝ) * a = ∑ _Φ ∈ Bad, a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Φ ∈ Bad, (tail + Y Φ) := by
          apply Finset.sum_le_sum
          intro Φ hΦ
          have h1 := (Finset.mem_filter.mp hΦ).2
          push_neg at h1
          exact h1.le.trans (hfail Φ)
      _ ≤ ∑ Φ ∈ SPF, (tail + Y Φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun Φ _ _ => add_nonneg htail0 (hY0 Φ))
      _ = SPF.card * tail + ∑ Φ ∈ SPF, Y Φ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ SPF.card * Real.exp (-(θ * N)) + (T.card : ℝ) * W * SPF.card :=
          add_le_add (mul_le_mul_of_nonneg_left htail' (Nat.cast_nonneg _)) hEY
      _ ≤ SPF.card * Real.exp (-(θ * N)) + Real.exp (-(θ * N)) * SPF.card :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hTW (Nat.cast_nonneg _))
      _ = SPF.card * (2 * Real.exp (-(θ * N))) := by ring
  -- conclusion
  rw [hunif]
  have hsplit := Finset.card_filter_add_card_filter_not (s := SPF)
    (p := fun Φ => pauliFailProb (model1Code Lout Φ) ν ≤ a)
  have hsplitR : ((SPF.filter fun Φ => pauliFailProb (model1Code Lout Φ) ν ≤ a).card : ℝ) +
      (Bad.card : ℝ) = SPF.card := by exact_mod_cast hsplit
  have hexp : 2 * Real.exp (-(θ * N)) ≤ a * a := by
    rw [ha_eq, ← Real.exp_add]
    have h1 : Real.log 2 ≤ c * N := by
      rw [div_lt_iff₀ hc0] at hNge
      linarith
    have h2' : (2 : ℝ) ≤ Real.exp (c * N) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (c * N) := Real.exp_le_exp.mpr h1
    have h2 : 2 * Real.exp (-(c * N)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h2'
    have h3 : Real.exp (-(θ * N)) = Real.exp (-(c * N)) * Real.exp (-(c * N) + -(c * N)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hc]
      ring
    rw [h3]
    have h4 : 0 < Real.exp (-(c * N) + -(c * N)) := Real.exp_pos _
    have h5 := mul_le_mul_of_nonneg_right h2 h4.le
    linarith
  rw [le_div_iff₀ hSPpos]
  have h1 : (Bad.card : ℝ) * a ≤ SPF.card * (a * a) :=
    hBadcard.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have h2 : (Bad.card : ℝ) ≤ SPF.card * a := by
    have := h1
    rw [show (SPF.card : ℝ) * (a * a) = (SPF.card * a) * a by ring] at this
    exact le_of_mul_le_mul_right this hapos
  linarith
