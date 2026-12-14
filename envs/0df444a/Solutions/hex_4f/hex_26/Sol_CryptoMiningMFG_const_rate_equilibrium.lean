-- Prove2me | solution 1 for CryptoMiningMFG.const_rate_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:54:47.513588+00:00
-- url     : https://prove2.me/submissions/b1085755-5a3a-4568-bbaa-6f79504bdf04

import Mathlib
import Definitions.hex_16.hex_a1.Def_CryptoMiningMFG_IsEquilibrium
import Theorems.hex_5e.hex_4c.Thm_CryptoMiningMFG_value_product_form


open MeasureTheory CryptoMiningMFG ProbabilityTheory Set Filter
open scoped ENNReal

private noncomputable def response (P : Model) (b : ℝ) : ℝ :=
  if b < P.K * P.w / (P.M * P.c) then
    -P.M * b + Real.sqrt (P.K * P.M * b * P.w / P.c)
  else 0

private lemma feedback_eq (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t : ℝ) (ht : t ∈ Set.Icc P.t0 P.T) (x : ℝ) :
    optRate P abar t x = response P (abar t) := by
  obtain ⟨_, hp, _, hratio⟩ := (value_product_form P abar ha t ht).2 x
  have hdelta := (div_eq_iff hp.ne').mp hratio
  unfold optRate response
  rw [hdelta]
  have hc := P.c_pos.ne'
  have hM := P.M_pos.ne'
  congr 1 <;> congr 1 <;> field_simp [hc, hM, hp.ne']

private lemma cum_bound (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t s : ℝ) (u : Control) (j : ℕ) (τ : Fin j → ℝ) :
    u.cumIntensity P abar t j τ s ≤ ENNReal.ofReal (P.K * (P.T - P.t0)) := by
  classical
  let S := Icc P.t0 P.T
  have hdom (v : ℝ) : ENNReal.ofReal (u.intensity P abar j τ v) ≤
      S.indicator (fun _ => ENNReal.ofReal P.K) v := by
    unfold Control.intensity
    split_ifs with h
    · rw [indicator_of_mem (s := S) h.1]
      apply ENNReal.ofReal_le_ofReal
      have hp := mul_pos P.M_pos (ha.2 v h.1)
      apply (div_le_iff₀ (add_pos h.2 hp)).mpr
      nlinarith [mul_pos P.K_pos hp]
    · simp
  unfold Control.cumIntensity
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (u.intensity P abar j τ v) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ v, S.indicator (fun _ => ENNReal.ofReal P.K) v := lintegral_mono hdom
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet S from measurableSet_Icc), setLIntegral_const,
        show volume S = ENNReal.ofReal (P.T - P.t0) from Real.volume_Icc,
        ENNReal.ofReal_mul P.K_pos.le]

private lemma eventually_stops (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (u : Control) (t : ℝ) : ∀ᵐ E ∂clockLaw, ∃ j, u.history P abar t E j = none := by
  classical
  let B := P.K * (P.T - P.t0)
  have hB : 0 < B := mul_pos P.K_pos (sub_pos.mpr P.t0_lt_T)
  have hmass : expMeasure 1 (Iic B) < 1 := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp
    change (expMeasure 1).real (Iic B) < (1 : ℝ≥0∞).toReal
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos hB.le, ENNReal.toReal_one]
    linarith [Real.exp_pos (-(1*B))]
  have hex : ∀ᵐ E ∂clockLaw, ∃ j, B < E j := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hmass)
    apply Eventually.of_forall
    intro n
    calc
      _ ≤ clockLaw (Set.pi (↑(Finset.range n)) (fun _ => Iic B)) := by
        apply measure_mono
        intro E h j _
        exact le_of_not_gt fun hj => h ⟨j, hj⟩
      _ = _ := by
        unfold clockLaw
        rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
        simp
  filter_upwards [hex] with E he
  obtain ⟨j,hj⟩ := he
  refine ⟨j+1, ?_⟩
  rw [Control.history]
  cases H : u.history P abar t E j with
  | none => rfl
  | some τ =>
    have hn : u.nextReward P abar t j τ (E j) = none := by
      unfold Control.nextReward
      rw [if_neg]
      rintro ⟨s, _, hs⟩
      exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (hB.trans hj)).mpr hj))
        (hs.trans (cum_bound P abar ha t s u j τ))
    simp [hn]

private lemma rewardTime_mono (P : Model) (abar : ℝ → ℝ) (u : Control) (t : ℝ) (E : ℕ → ℝ) :
    Monotone (u.rewardTime P abar t E) := by
  classical
  apply monotone_nat_of_le_succ
  intro j
  unfold Control.rewardTime
  rw [Control.history]
  cases H : u.history P abar t E j with
  | none => simp
  | some τ =>
    simp only [Option.elim_some, Option.bind_some]
    unfold Control.nextReward
    split_ifs with h
    · simp only [Option.map_some, Option.elim_some, lastTime, Fin.snoc_last, WithTop.coe_le_coe]
      exact le_csInf h fun s hs => hs.1
    · simp

private lemma constant_rate_after_start (P : Model) (abar : ℝ → ℝ)
    (a t s : ℝ) (ha : 0 ≤ a) (hs : t < s) (E : ℕ → ℝ)
    (hend : ∃ j, (constControl a).history P abar t E j = none) :
    (constControl a).rateAt P abar t E s = a := by
  classical
  let u := constControl a
  let τ := u.rewardTime P abar t E
  have mono : Monotone τ := rewardTime_mono P abar u t E
  have ex : ∃ j, (s : WithTop ℝ) ≤ τ j := by
    obtain ⟨j,hj⟩ := hend
    exact ⟨j, by simp [τ, Control.rewardTime, u, hj]⟩
  let n := Nat.find ex
  have hcross : (s : WithTop ℝ) ≤ τ n := Nat.find_spec ex
  have hzero : τ 0 = (t : WithTop ℝ) := rfl
  have hn : 0 < n := by
    by_contra! H
    rw [show n = 0 by omega, hzero] at hcross
    exact hs.not_ge (WithTop.coe_le_coe.mp hcross)
  let k := n-1
  have hsucc : k+1 = n := by dsimp [k]; omega
  have hk : τ k < (s : WithTop ℝ) := lt_of_not_ge (Nat.find_min ex (show k < n by omega))
  have unique (j : ℕ) (hj : τ j < (s : WithTop ℝ) ∧ (s : WithTop ℝ) ≤ τ (j+1)) : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact False.elim ((hj.2.trans (mono (by omega : j+1 ≤ k))).not_gt hk)
    · exact h
    · exact False.elim ((hcross.trans (mono (by omega : n ≤ j))).not_gt hj.1)
  have term (j : ℕ) :
      ((u.history P abar t E j).elim 0 fun hist =>
        if lastTime t j hist < s ∧ (s : WithTop ℝ) ≤ τ (j+1) then u.φ j s hist else 0) =
      (if τ j < (s : WithTop ℝ) ∧ (s : WithTop ℝ) ≤ τ (j+1) then a else 0) := by
    have htj : τ j = (u.history P abar t E j).elim ⊤ (fun hist => (lastTime t j hist : WithTop ℝ)) := rfl
    rw [htj]
    cases u.history P abar t E j <;> simp [u, constControl, max_eq_left ha]
  unfold Control.rateAt
  change (∑' j, (u.history P abar t E j).elim 0 fun hist =>
    if lastTime t j hist < s ∧ (s : WithTop ℝ) ≤ τ (j+1) then u.φ j s hist else 0) = a
  simp_rw [term]
  rw [tsum_eq_single k]
  · simp [hk, hsucc, hcross]
  · intro j hj
    exact if_neg fun h => hj (unique j h)

private lemma star_response (P : Model) : 0 < P.aStar ∧ response P P.aStar = P.aStar := by
  have hw : 0 < P.w := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.γ_pos) P.r_pos))) P.γ_pos
  have hM : 0 < 1 + P.M := by linarith [P.M_pos]
  have hp : 0 < P.aStar := div_pos (mul_pos (mul_pos P.K_pos P.M_pos) hw)
    (mul_pos P.c_pos (sq_pos_of_pos hM))
  have H : P.aStar * (P.c * (1+P.M)^2) = P.K * P.M * P.w :=
    (div_mul_cancel₀ _ (mul_ne_zero P.c_pos.ne' (pow_ne_zero _ hM.ne')))
  refine ⟨hp, ?_⟩
  have hbound : P.aStar < P.K * P.w / (P.M * P.c) := by
    apply (lt_div_iff₀ (mul_pos P.M_pos P.c_pos)).mpr
    apply (mul_lt_mul_iff_left₀ P.M_pos).mp
    nlinarith only [H, mul_pos (mul_pos hp P.c_pos) (by linarith [P.M_pos] : 0 < 1 + 2*P.M)]
  rw [response, if_pos hbound]
  have he : P.K * P.M * P.aStar * P.w / P.c = ((1+P.M)*P.aStar)^2 := by
    apply (div_eq_iff P.c_pos.ne').mpr
    linarith only [congrArg (fun z : ℝ => z * P.aStar) H]
  rw [he, Real.sqrt_sq (mul_pos hM hp).le]
  ring

theorem solution (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0] :
    IsEquilibrium P m0 (fun _ => P.aStar) := by
  obtain ⟨hp,hr⟩ := star_response P
  let abar : ℝ → ℝ := fun _ => P.aStar
  have ha : Admissible P abar := ⟨measurable_const, fun _ _ => hp⟩
  have hf (s : ℝ) (hs : s ∈ Icc P.t0 P.T) (x : ℝ) :
      optRate P abar s x = P.aStar := (feedback_eq P abar ha s hs x).trans hr
  refine ⟨ha, fun s hs x => ((value_product_form P abar ha s hs).2 x).1,
    fun _ => constControl P.aStar, ?_, ?_⟩
  · intro x
    filter_upwards [eventually_stops P abar ha (constControl P.aStar) P.t0] with E he
    have hne : ∀ᵐ s : ℝ ∂volume.restrict (Icc P.t0 P.T), s ≠ P.t0 := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := P.t0) (b := P.T)), hne] with s hs hn
    exact (constant_rate_after_start P abar P.aStar P.t0 s hp.le (lt_of_le_of_ne hs.1 hn.symm) E he).trans
      (hf s hs _).symm
  · intro t ht
    change ENNReal.ofReal P.aStar = ∫⁻ x, ∫⁻ E, ENNReal.ofReal (optRate P abar t
      ((constControl P.aStar).wealth P abar P.t0 x E t)) ∂clockLaw ∂m0
    simp_rw [hf t ht]
    let _ : IsProbabilityMeasure clockLaw := inferInstanceAs
      (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => expMeasure 1)))
    simp
