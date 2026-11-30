-- Prove2me | solution 1 for OnlineRealSampling.Exact.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:36:27.250134+00:00
-- url     : https://prove2.me/submissions/1584ef84-c1ec-485e-b195-1eb13fca4dcc

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_d4.hex_f5.Thm_OnlineRealSampling_Exact_proposition_5_2
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3
import Theorems.hex_e7.hex_b2.Thm_OnlineRealSampling_Exact_proposition_5_5
import Theorems.hex_99.hex_3a.Thm_OnlineRealSampling_Exact_Aux_recycle_fibre
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

namespace F13

/-! ### Scalar inequalities -/

lemma scalar_main (θ : ℝ) (hθ : 250 ≤ θ) :
    lg θ + 24 / θ - (1 - 4 / θ) * lg (θ - 4) ≤ 12 * lg θ / θ := by
  have hθ0 : 0 < θ := by linarith
  have h4 : 0 < θ - 4 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hln3 : 3 ≤ Real.log θ := by
    rw [Real.le_log_iff_exp_le hθ0]
    have h3 : Real.exp 3 < 250 := by
      have h := Real.exp_one_lt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h0 := Real.exp_pos 1
      have h3 : Real.exp 1 < 3 := by linarith
      calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h3 h0.le (by norm_num)
        _ < 250 := by norm_num
    linarith
  have hdiff : Real.log θ - Real.log (θ - 4) ≤ 4 / (θ - 4) := by
    rw [← Real.log_div hθ0.ne' h4.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hθ0 h4)
    have e : θ / (θ - 4) - 1 = 4 / (θ - 4) := by field_simp; ring
    linarith
  have hle : Real.log (θ - 4) ≤ Real.log θ := Real.log_le_log h4 (by linarith)
  have h1 : θ * (4 / (θ - 4)) ≤ 5 := by
    rw [mul_div_assoc', div_le_iff₀ h4]; linarith
  have h2 : θ * (Real.log θ - Real.log (θ - 4)) ≤ θ * (4 / (θ - 4)) :=
    mul_le_mul_of_nonneg_left hdiff hθ0.le
  have K : θ * Real.log θ + 24 * Real.log 2 - (θ - 4) * Real.log (θ - 4) ≤ 12 * Real.log θ := by
    nlinarith
  have e : lg θ + 24 / θ - (1 - 4 / θ) * lg (θ - 4) - 12 * lg θ / θ =
      (θ * Real.log θ + 24 * Real.log 2 - (θ - 4) * Real.log (θ - 4) - 12 * Real.log θ) /
        (θ * Real.log 2) := by
    unfold lg; simp only [Real.logb]; field_simp
  have : (θ * Real.log θ + 24 * Real.log 2 - (θ - 4) * Real.log (θ - 4) - 12 * Real.log θ) /
        (θ * Real.log 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

lemma scalar2 (θ Δ : ℝ) (h250 : 250 ≤ θ) (h1 : Δ / 4 ≤ θ) (h2 : θ ≤ Δ) :
    12 * lg θ / θ ≤ 48 * lg Δ / Δ := by
  have hθ0 : 0 < θ := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hlg : lg θ ≤ lg Δ := Real.logb_le_logb_of_le one_lt_two hθ0 h2
  have hlg0 : 0 ≤ lg θ := Real.logb_nonneg one_lt_two (by linarith)
  rw [div_le_div_iff₀ hθ0 hΔ0]
  nlinarith [mul_le_mul_of_nonneg_left hlg hΔ0.le]

lemma ylgy_mono (y z : ℝ) (hy : 1 ≤ y) (hyz : y ≤ z) : y * lg y ≤ z * lg z := by
  have h0 : 0 ≤ lg y := Real.logb_nonneg one_lt_two hy
  have hl : lg y ≤ lg z := Real.logb_le_logb_of_le one_lt_two (by linarith) hyz
  nlinarith

lemma final_real (f a θ D IA S Δ : ℝ) (M : ℝ) (hM : 0 < M) (hf : 0 < f) (ha : 0 < a)
    (hθ : θ = a * f) (hS : lg θ = S + lg M + lg f) (hIA : IA ≤ 24 / a)
    (hD1 : θ - 4 ≤ D) (h250 : 250 ≤ θ) (hθΔ1 : Δ / 4 ≤ θ) (hθΔ2 : θ ≤ Δ) :
    f * S + IA - D / a * lg D ≤ (lg (1 / f) - lg M + 48 * lg Δ / Δ) * f := by
  have hθ0 : 0 < θ := by linarith
  have Kc : lg θ + 24 / θ - (1 - 4 / θ) * lg (θ - 4) ≤ 48 * lg Δ / Δ :=
    (scalar_main θ h250).trans (scalar2 θ Δ h250 hθΔ1 hθΔ2)
  have hDlg : (θ - 4) * lg (θ - 4) ≤ D * lg D := ylgy_mono _ _ (by linarith) hD1
  have e1 : 24 / a = f * (24 / θ) := by rw [hθ]; field_simp
  have e2 : f * ((1 - 4 / θ) * lg (θ - 4)) ≤ D / a * lg D := by
    have : D / a * lg D = f * (D * lg D / θ) := by rw [hθ]; field_simp
    rw [this]; apply mul_le_mul_of_nonneg_left _ hf.le
    rw [show (1 - 4 / θ) * lg (θ - 4) = (θ - 4) * lg (θ - 4) / θ by field_simp]
    exact div_le_div_of_nonneg_right hDlg hθ0.le
  have e3 := mul_le_mul_of_nonneg_left Kc hf.le
  have hinv : lg (1 / f) = - lg f := by rw [one_div]; exact Real.logb_inv 2 f
  rw [hinv]
  have hS' : S = lg θ - lg M - lg f := by linarith
  subst hS'
  nlinarith

/-! ### Measurability of `sampleOn` -/

lemma cyl_meas (n : ℕ) (u : Fin n → Bool) :
    MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
  have : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} =
      ⋂ j : Fin n, (fun ω : ℕ → Bool => ω j) ⁻¹' {u j} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply (j : ℕ)) (measurableSet_singleton _)

lemma slice_some (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (S : Set (Option SampleOut)) :
    MeasurableSet {ω : ℕ → Bool | ∃ out, sampleRun w O z M Δ ω = some out ∧ some out ∈ S} := by
  set U := {ω : ℕ → Bool | ∃ out, sampleRun w O z M Δ ω = some out ∧ some out ∈ S} with hU
  have : U = ⋃ (n : ℕ) (u : Fin n → Bool) (_ : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} ⊆ U),
      {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
    ext ω; constructor
    · rintro ⟨out, hout, hS⟩
      simp only [Set.mem_iUnion]
      refine ⟨out.T, fun j => ω j, ?_, fun j => rfl⟩
      intro ω' hω'
      exact ⟨out, Aux.sample_local w O z M Δ ω ω' out hout (fun j hj => hω' ⟨j, hj⟩), hS⟩
    · intro h
      simp only [Set.mem_iUnion] at h
      obtain ⟨n, u, hsub, hmem⟩ := h
      exact hsub hmem
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
    MeasurableSet.iUnion fun _ => cyl_meas n u

lemma meas_pre (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (S : Set (Option SampleOut)) :
    MeasurableSet {p : ℕ × (ℕ → Bool) | sampleOn w O M Δ p ∈ S} := by
  have hslice : ∀ z, MeasurableSet {ω : ℕ → Bool | sampleRun w O z M Δ ω ∈ S} := by
    intro z
    have h1 := slice_some w O z M Δ S
    have h2 := slice_some w O z M Δ Set.univ
    have : {ω : ℕ → Bool | sampleRun w O z M Δ ω ∈ S} =
        {ω | ∃ out, sampleRun w O z M Δ ω = some out ∧ some out ∈ S} ∪
        ({_ω | none ∈ S} ∩
          {ω | ∃ out, sampleRun w O z M Δ ω = some out ∧ some out ∈ Set.univ}ᶜ) := by
      ext ω
      rcases h : sampleRun w O z M Δ ω with _ | out <;> simp [h]
    rw [this]
    exact h1.union ((MeasurableSet.const _).inter h2.compl)
  have : {p : ℕ × (ℕ → Bool) | sampleOn w O M Δ p ∈ S} =
      ⋃ z : ℕ, Prod.fst ⁻¹' {z} ∩ Prod.snd ⁻¹' {ω | sampleRun w O z M Δ ω ∈ S} := by
    ext ⟨z, ω⟩; simp [sampleOn]
  rw [this]
  exact MeasurableSet.iUnion fun z =>
    (measurable_fst (measurableSet_singleton z)).inter (measurable_snd (hslice z))

lemma meas_fun (w : ℕ) (O : OracleAccess) (M Δ : ℕ) {β : Type} [MeasurableSpace β]
    (φ : Option SampleOut → β) : Measurable (fun p => φ (sampleOn w O M Δ p)) :=
  fun t _ => meas_pre w O M Δ (φ ⁻¹' t)

lemma sampleOn_is (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (p : ℕ × (ℕ → Bool)) (out : SampleOut)
    (h : sampleOn w O M Δ p = some out) :
    ∃ c, intervalSampleOn w O M p = some c ∧ c.st.lo = out.X ∧ c.st.t = out.tFinal := by
  unfold sampleOn sampleRun at h
  unfold intervalSampleOn
  split at h
  · simp at h
  · rename_i c1 hc1
    split at h
    · simp at h
    · cases h
      exact ⟨c1, hc1, rfl, rfl⟩

lemma tsum_ite_lt (n m : ℕ) :
    ∑' k : ℕ, (if m + k < n then (1 : ℝ≥0∞) else 0) = ((n - m : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.range (n - m))]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
    · simp
    · intro k hk; simp at hk; simp [show m + k < n by omega]
  · intro k hk; simp at hk; simp [show ¬ m + k < n by omega]

end F13

namespace F13

theorem main (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ)
    (hΔ : 1000 ≤ Δ) (x : ℕ) (hx : 0 < pmf O.F x) :
    IntegrableOn (fun p => match sampleOn w O.toOracleAccess M Δ p with
        | some out => (out.T : ℝ) - lg out.M'
        | none => 0) (sampleEvent w O.toOracleAccess M Δ x) (stepMeasure M) ∧
      ∫ p in sampleEvent w O.toOracleAccess M Δ x,
          (match sampleOn w O.toOracleAccess M Δ p with
            | some out => (out.T : ℝ) - lg out.M'
            | none => 0) ∂(stepMeasure M) ≤
        (lg (1 / pmf O.F x) - lg M + 48 * lg Δ / Δ) *
          (stepMeasure M).real (sampleEvent w O.toOracleAccess M Δ x) := by
  classical
  obtain ⟨_hnone, hlaw⟩ := Aux.sample_law w O hO M Δ hM
  obtain ⟨s, Um, Up, hfib, hV⟩ := Aux.recycle_fibre w O hO M Δ hM hMΔ x hx
  have hISlaw := (proposition_5_3 w O hO M hM).2.1
  set μ := stepMeasure M with hμ
  set OA := O.toOracleAccess with hOA
  set Ev := sampleEvent w OA M Δ x with hEv
  set f := pmf O.F x with hfdef
  have hEvm : MeasurableSet Ev :=
    meas_pre w OA M Δ {o | ∃ out, o = some out ∧ out.X = x}
  have hμEv : μ Ev = ENNReal.ofReal f := hlaw x
  -- a good point with `z < M`
  have hbad : μ {p : ℕ × (ℕ → Bool) | M ≤ p.1} = 0 := by
    have e : {p : ℕ × (ℕ → Bool) | M ≤ p.1} = {z : ℕ | M ≤ z} ×ˢ Set.univ := by
      ext p; simp
    have hu : uniformNat M {z : ℕ | M ≤ z} = 0 := by
      simp only [uniformNat, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.dirac_apply]
      rw [Finset.sum_eq_zero]
      · simp
      · intro z hz
        simp only [Finset.mem_range] at hz
        simp [Set.indicator, show ¬ M ≤ z by omega]
    haveI : IsProbabilityMeasure fairBit := ⟨by simp [fairBit]; exact ENNReal.inv_two_add_inv_two⟩
    haveI : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
    rw [e, hμ, stepMeasure, Measure.prod_prod, hu, zero_mul]
  obtain ⟨p0, hp0Ev, hp0M⟩ : ∃ p ∈ Ev, p.1 < M := by
    by_contra hcon
    push Not at hcon
    have : μ Ev = 0 := measure_mono_null (fun p hp => hcon p hp) hbad
    rw [hμEv] at this
    exact (ENNReal.ofReal_pos.2 hx).ne' this
  obtain ⟨out0, hout0, hX0⟩ := hp0Ev
  obtain ⟨hs0, hUm0, hUp0, -, -, -⟩ := hfib p0 out0 hout0 hX0
  have h52 := proposition_5_2 w O hO M Δ p0.1 hM hMΔ hp0M p0.2 out0 hout0
  rw [hs0, hUm0, hUp0, hX0] at h52
  obtain ⟨hθ1, hθ2, hUp1, hUp2, hUm1, hUm2, -, -⟩ := h52
  -- real quantities
  set a : ℝ := (2 : ℝ) ^ s * M with ha_def
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have ha : 0 < a := by positivity
  set θ : ℝ := a * f with hθdef
  set D : ℝ := ((Up - Um : ℤ) : ℝ) with hDdef
  have hθF : θ = a * O.F x - a * cdfPrev O.F x := by
    rw [hθdef, hfdef]; unfold pmf; ring
  have hD1 : θ - 4 ≤ D := by rw [hDdef]; push_cast; linarith
  have hΔr : (1000 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h250 : 250 ≤ θ := by linarith
  have hDpos : (1 : ℝ) ≤ D := by linarith
  have hUmUp : Um ≤ Up := by
    have : (0 : ℝ) ≤ D := by linarith
    rw [hDdef] at this; exact_mod_cast (sub_nonneg.1 (by exact_mod_cast this))
  -- part A
  set L := Nat.log 2 M with hL
  let A : ℕ × (ℕ → Bool) → ℝ := fun p => match sampleOn w OA M Δ p with
    | some out => ((out.r - s : ℕ) : ℝ)
    | none => 0
  have hAmeas : Measurable A := meas_fun w OA M Δ (fun o => match o with
    | some out => ((out.r - s : ℕ) : ℝ)
    | none => 0)
  have hA0 : ∀ p, 0 ≤ A p := by
    intro p; simp only [A]; split <;> positivity
  let Ek : ℕ → Set (ℕ × (ℕ → Bool)) := fun k =>
    {p | ∃ out, sampleOn w OA M Δ p = some out ∧ out.X = x ∧ s + k < out.r}
  have hEkm : ∀ k, MeasurableSet (Ek k) := fun k =>
    meas_pre w OA M Δ {o | ∃ out, o = some out ∧ out.X = x ∧ s + k < out.r}
  have hEk_le : ∀ k, μ (Ek k) ≤ ENNReal.ofReal (6 / 2 ^ (s + k + L)) := by
    intro k
    have hsub : Ek k ⊆ {p | ∃ c : Config ISState, intervalSampleOn w OA M p = some c ∧
        c.st.lo = x ∧ s + k + L < c.st.t} := by
      rintro p ⟨out, hout, hX, hk⟩
      obtain ⟨c, hc, hlo, ht⟩ := sampleOn_is w OA M Δ p out hout
      obtain ⟨-, -, -, -, hr, -⟩ := hfib p out hout hX
      refine ⟨c, hc, hlo.trans hX, ?_⟩
      rw [ht]
      rcases max_cases (0 : ℤ) ((out.tFinal : ℤ) - (L : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · rw [h1] at hr; omega
    refine (measure_mono hsub).trans ?_
    refine (proposition_5_5 w O hO M hM x hx (s + k + L)).trans ?_
    rw [hISlaw x, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← hfdef]; field_simp; rfl
  have hsum : ∑' k : ℕ, ENNReal.ofReal (6 / 2 ^ (s + k + L)) = ENNReal.ofReal (12 / 2 ^ (s + L)) := by
    have e : ∀ k : ℕ, (6 : ℝ) / 2 ^ (s + k + L) = 6 / 2 ^ (s + L) * (1 / 2) ^ k := by
      intro k; rw [show s + k + L = (s + L) + k by ring, pow_add, one_div_pow, div_mul_div_comm, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
    · congr 1
      simp_rw [e]
      rw [tsum_mul_left, tsum_geometric_two]; ring
    · simp_rw [e]; exact summable_geometric_two.mul_left _
  have h12 : (12 : ℝ) / 2 ^ (s + L) ≤ 24 / a := by
    have hML : (M : ℝ) < 2 * 2 ^ L := by
      have := Nat.lt_pow_succ_log_self (b := 2) one_lt_two M
      rw [pow_succ] at this; exact_mod_cast (by linarith [this] : M < 2 ^ L * 2) |>.trans_le (by ring_nf; rfl)
    rw [div_le_div_iff₀ (by positivity) ha, ha_def, pow_add]
    have : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  have hAlint : ∫⁻ p in Ev, ENNReal.ofReal (A p) ∂μ ≤ ENNReal.ofReal (24 / a) := by
    have hcongr : ∀ p ∈ Ev, ENNReal.ofReal (A p) = ∑' k, (Ek k).indicator 1 p := by
      rintro p ⟨out, hout, hX⟩
      have : ∀ k, (Ek k).indicator (1 : ℕ × (ℕ → Bool) → ℝ≥0∞) p =
          if s + k < out.r then 1 else 0 := by
        intro k
        by_cases hk : s + k < out.r
        · rw [if_pos hk, Set.indicator_of_mem]; · rfl
          exact ⟨out, hout, hX, hk⟩
        · rw [if_neg hk, Set.indicator_of_notMem]
          rintro ⟨out', hout', -, hk'⟩
          rw [hout] at hout'; cases hout'; exact hk hk'
      simp only [this, tsum_ite_lt, A, hout]
      rw [ENNReal.ofReal_natCast]
    rw [setLIntegral_congr_fun hEvm hcongr, lintegral_tsum
      (fun k => (measurable_one.indicator (hEkm k)).aemeasurable)]
    simp_rw [lintegral_indicator_one (hEkm _)]
    calc ∑' k, (μ.restrict Ev) (Ek k) ≤ ∑' k, μ (Ek k) :=
          ENNReal.tsum_le_tsum fun k => Measure.restrict_apply_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (6 / 2 ^ (s + k + L)) := ENNReal.tsum_le_tsum hEk_le
      _ = ENNReal.ofReal (12 / 2 ^ (s + L)) := hsum
      _ ≤ ENNReal.ofReal (24 / a) := ENNReal.ofReal_le_ofReal h12
  -- part B: the in-range event
  let Evv : ℤ → Set (ℕ × (ℕ → Bool)) := fun v =>
    {p | ∃ out, sampleOn w OA M Δ p = some out ∧ out.X = x ∧ out.V = v}
  let InR : Set (ℕ × (ℕ → Bool)) :=
    {p | ∃ out, sampleOn w OA M Δ p = some out ∧ out.X = x ∧ Um ≤ out.V ∧ out.V < Up}
  have hInRm : MeasurableSet InR :=
    meas_pre w OA M Δ {o | ∃ out, o = some out ∧ out.X = x ∧ Um ≤ out.V ∧ out.V < Up}
  have hInR_eq : InR = ⋃ v ∈ Finset.Ico Um Up, Evv v := by
    ext p
    simp only [InR, Evv, Set.mem_iUnion, Finset.mem_Ico, exists_prop, Set.mem_setOf_eq]
    constructor
    · rintro ⟨out, ho, hX, h1, h2⟩; exact ⟨out.V, ⟨h1, h2⟩, out, ho, hX, rfl⟩
    · rintro ⟨v, ⟨h1, h2⟩, out, ho, hX, rfl⟩; exact ⟨out, ho, hX, h1, h2⟩
  have hμInR : μ InR = ((Finset.Ico Um Up).card : ℝ≥0∞) * ENNReal.ofReal (1 / a) := by
    rw [hInR_eq, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun v hv => hV v (Finset.mem_Ico.1 hv).1 (Finset.mem_Ico.1 hv).2)]
      simp [Finset.sum_const, nsmul_eq_mul, ha_def]
    · intro v _ v' _ hne
      show Disjoint (Evv v) (Evv v')
      refine Set.disjoint_left.2 ?_
      rintro p ⟨o1, h1, -, hv1⟩ ⟨o2, h2, -, hv2⟩
      rw [h1] at h2; cases h2; exact hne (hv1.symm.trans hv2)
    · intro v _
      exact meas_pre w OA M Δ {o | ∃ out, o = some out ∧ out.X = x ∧ out.V = v}
  have hcard : ((Finset.Ico Um Up).card : ℝ) = D := by
    rw [Int.card_Ico, hDdef]
    have : (0 : ℤ) ≤ Up - Um := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  have hμInR_real : μ.real InR = D / a := by
    rw [measureReal_def, hμInR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast, hcard]; ring
  have hInR_sub : InR ⊆ Ev := by rintro p ⟨out, ho, hX, -⟩; exact ⟨out, ho, hX⟩
  -- pointwise identity on the fibre
  let B : ℕ × (ℕ → Bool) → ℝ := InR.indicator (fun _ => lg D)
  have hpt : ∀ p ∈ Ev, (match sampleOn w OA M Δ p with
        | some out => (out.T : ℝ) - lg out.M'
        | none => 0) = (s : ℝ) + A p - B p := by
    rintro p ⟨out, hout, hX⟩
    obtain ⟨-, -, -, hT, -, hcase⟩ := hfib p out hout hX
    simp only [A, B, hout]
    have hTr : (out.T : ℝ) = s + ((out.r - s : ℕ) : ℝ) := by
      rw [hT]; norm_cast; omega
    rw [hTr]
    rcases hcase with ⟨h1, h2, hM', -⟩ | ⟨hn, hM1, -⟩
    · rw [Set.indicator_of_mem (show p ∈ InR from ⟨out, hout, hX, h1, h2⟩)]
      have : (out.M' : ℝ) = D := by
        rw [hDdef, ← hM']; norm_cast
      rw [this]
    · rw [Set.indicator_of_notMem, hM1]
      · simp [lg]
      · rintro ⟨out', hout', -, h1, h2⟩
        rw [hout] at hout'; cases hout'; exact hn ⟨h1, h2⟩
  have : IsFiniteMeasure (μ.restrict Ev) :=
    isFiniteMeasure_restrict.2 (by rw [hμEv]; exact ENNReal.ofReal_ne_top)
  have hAint : Integrable A (μ.restrict Ev) := by
    refine ⟨hAmeas.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hA0)).2
      (lt_of_le_of_lt hAlint ENNReal.ofReal_lt_top)
  have hBint : Integrable B (μ.restrict Ev) := (integrable_const _).indicator hInRm
  have hsum_int : Integrable (fun p => (s : ℝ) + A p - B p) (μ.restrict Ev) :=
    ((integrable_const (s : ℝ)).add hAint).sub hBint
  refine ⟨hsum_int.congr ((ae_restrict_iff' hEvm).2 (ae_of_all _ fun p hp => (hpt p hp).symm)), ?_⟩
  rw [setIntegral_congr_fun hEvm hpt, integral_sub (f := fun p => (s : ℝ) + A p) (g := B) ((integrable_const _).add hAint) hBint,
    integral_add (f := fun _ => (s : ℝ)) (g := A) (integrable_const _) hAint, integral_const, integral_indicator_const _ hInRm,
    measureReal_restrict_apply hInRm, Set.inter_eq_left.2 hInR_sub, hμInR_real]
  have hIA : ∫ p in Ev, A p ∂μ ≤ 24 / a := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hA0) hAmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hAlint
  have hfreal : μ.real Ev = f := by
    rw [measureReal_def, hμEv, ENNReal.toReal_ofReal hx.le]
  simp only [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, hfreal, smul_eq_mul]
  have hS : lg θ = (s : ℝ) + lg M + lg f := by
    rw [hθdef, ha_def]; unfold lg
    rw [Real.logb_mul (by positivity) hx.ne', Real.logb_mul (by positivity) hMpos.ne',
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have := final_real f a θ D (∫ p in Ev, A p ∂μ) s Δ M hMpos hx ha hθdef hS hIA hD1 h250 hθ1 hθ2
  linarith

end F13

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ)
    (hΔ : 1000 ≤ Δ) (x : ℕ) (hx : 0 < pmf O.F x) :
    IntegrableOn (fun p => match sampleOn w O.toOracleAccess M Δ p with
        | some out => (out.T : ℝ) - lg out.M'
        | none => 0) (sampleEvent w O.toOracleAccess M Δ x) (stepMeasure M) ∧
      ∫ p in sampleEvent w O.toOracleAccess M Δ x,
          (match sampleOn w O.toOracleAccess M Δ p with
            | some out => (out.T : ℝ) - lg out.M'
            | none => 0) ∂(stepMeasure M) ≤
        (lg (1 / pmf O.F x) - lg M + 48 * lg Δ / Δ) *
          (stepMeasure M).real (sampleEvent w O.toOracleAccess M Δ x) :=
  F13.main w O hO M Δ hM hMΔ hΔ x hx
