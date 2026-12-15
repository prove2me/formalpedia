-- Prove2me | solution 2 for CryptoMiningMFG.proposition_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:38:54.932604+00:00
-- url     : https://prove2.me/submissions/f0109a73-617d-48c0-a341-6baea25f53ad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5e.hex_4c.Thm_CryptoMiningMFG_value_product_form
import Theorems.hex_ca.hex_66.Thm_CryptoMiningMFG_eq_2_10_all_active
import Theorems.hex_4f.hex_26.Thm_CryptoMiningMFG_const_rate_equilibrium
import Theorems.hex_17.hex_85.Thm_CryptoMiningMFG_clock_count_exponential_identity
import Definitions.hex_16.hex_a1.Def_CryptoMiningMFG_IsEquilibrium
open MeasureTheory CryptoMiningMFG ProbabilityTheory Set Filter
open scoped ENNReal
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


private noncomputable def intensityAt (P : Model) (v : ℝ) := P.K * v / (v + P.M * P.aStar)
private noncomputable def gain (P : Model) := P.w * P.K / (1 + P.M)^2

private theorem params (P : Model) : 0 < P.w ∧ 0 < P.aStar ∧ 0 < gain P := by
  have hw : 0 < P.w := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.γ_pos) P.r_pos))) P.γ_pos
  have hs : 0 < 1 + P.M := by linarith [P.M_pos]
  exact ⟨hw, div_pos (mul_pos (mul_pos P.K_pos P.M_pos) hw) (mul_pos P.c_pos (sq_pos_of_pos hs)),
    div_pos (mul_pos hw P.K_pos) (sq_pos_of_pos hs)⟩

private theorem drift (P : Model) (v : ℝ) (hv : 0 ≤ v) :
    P.c * v + gain P - P.w * intensityAt P v = P.c * (v-P.aStar)^2 / (v+P.M*P.aStar) := by
  have den := add_pos_of_nonneg_of_pos hv (mul_pos P.M_pos (params P).2.1)
  unfold intensityAt
  field_simp [den.ne']
  unfold gain Model.aStar
  field_simp [P.c_pos.ne',show 1+P.M ≠ 0 by linarith [P.M_pos]]
  ring

private theorem realized_finite (P : Model) (abar : ℝ → ℝ) (t : ℝ) (u : Control) (E : ℕ → ℝ)
    (endHist : ∃ j, u.history P abar t E j = none) :
    u.rewardCount P abar t E P.T ≠ ⊤ ∧
      (∫⁻ v in Ioc t P.T, ENNReal.ofReal (u.rateAt P abar t E v)) ≠ ⊤ := by
  classical
  obtain ⟨J,hJ⟩ := endHist
  have vanish (j : ℕ) (hj : J ≤ j) : u.history P abar t E j = none := by
    induction j, hj using Nat.le_induction with
    | base => exact hJ
    | succ j _ ih => simp [Control.history,ih]
  constructor
  · apply Set.encard_ne_top_iff.mpr
    apply (Set.finite_lt_nat J).subset
    intro j hj
    change j < J
    by_contra! h
    have q := hj.2
    simp [Control.rewardTime,vanish j h] at q
  · let bound (j : ℕ) (s : ℝ) := (u.history P abar t E j).elim 0 (fun τ => u.φ j s τ)
    have hm (j : ℕ) : Measurable (fun s => ENNReal.ofReal (bound j s)) := by
      dsimp only [bound]
      cases u.history P abar t E j with
      | none => simpa only [Option.elim_none] using (measurable_const (a := ENNReal.ofReal (0 : ℝ)) : Measurable (fun _ : ℝ => ENNReal.ofReal (0 : ℝ)))
      | some τ => exact ENNReal.measurable_ofReal.comp ((u.measurable j).comp (measurable_id.prodMk measurable_const))
    have hf (j : ℕ) : (∫⁻ s in Ioc t P.T, ENNReal.ofReal (bound j s)) ≠ ⊤ := by
      dsimp only [bound]
      cases u.history P abar t E j with
      | none => simp
      | some τ => exact u.locallyIntegrable j τ t P.T
    have dom (s : ℝ) : ENNReal.ofReal (u.rateAt P abar t E s) ≤
        ∑ j ∈ Finset.range J, ENNReal.ofReal (bound j s) := by
      unfold Control.rateAt
      rw [tsum_eq_sum (s := Finset.range J) (fun j hj => by simp [vanish j (by simpa using hj)])]
      apply le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (g := fun j => bound j s) ?_))
      · rw [ENNReal.ofReal_sum_of_nonneg]
        intro j _
        dsimp [bound]
        cases u.history P abar t E j with
        | none => rfl
        | some τ => exact u.nonneg j s τ
      · intro j _
        dsimp [bound]
        cases u.history P abar t E j with
        | none => exact le_rfl
        | some τ => simp only [Option.elim_some]; split_ifs <;> first | exact le_rfl | exact u.nonneg _ _ _
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono dom)
    rw [lintegral_finsetSum _ (fun j _ => hm j)]
    exact ENNReal.sum_lt_top.mpr (fun j _ => lt_top_iff_ne_top.mpr (hf j))

private theorem rate_nonneg (P : Model) (b t : ℝ) (u : Control) (E : ℕ → ℝ) (v : ℝ) :
    0 ≤ u.rateAt P (fun _ => b) t E v := by
  unfold Control.rateAt
  apply tsum_nonneg
  intro j
  cases u.history P (fun _ => b) t E j with
  | none => exact le_rfl
  | some τ => simp only [Option.elim_some]; split_ifs <;> first | exact le_rfl | exact u.nonneg _ _ _

private theorem integrated_drift (P : Model) (t : ℝ) (ht : t ≤ P.T) (v : ℝ → ℝ)
    (hv : ∀ s, 0 ≤ v s) (hf : (∫⁻ s in Ioc t P.T, ENNReal.ofReal (v s)) ≠ ⊤) :
    P.w * (∫⁻ s in Ioc t P.T, ENNReal.ofReal (intensityAt P (v s))).toReal ≤
    P.c * (∫⁻ s in Ioc t P.T, ENNReal.ofReal (v s)).toReal + gain P * (P.T-t) := by
  have hw := (params P).1.le
  have hg := (params P).2.2.le
  have dom (s : ℝ) : ENNReal.ofReal P.w * ENNReal.ofReal (intensityAt P (v s)) ≤
      ENNReal.ofReal P.c * ENNReal.ofReal (v s) + ENNReal.ofReal (gain P) := by
    rw [← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul P.c_pos.le,← ENNReal.ofReal_add (mul_nonneg P.c_pos.le (hv s)) hg]
    apply ENNReal.ofReal_le_ofReal
    have eq := drift P (v s) (hv s)
    have h := div_nonneg (mul_nonneg P.c_pos.le (sq_nonneg (v s-P.aStar)))
      (add_nonneg (hv s) (mul_nonneg P.M_pos.le (params P).2.1.le))
    linarith
  have h := lintegral_mono (μ := volume.restrict (Ioc t P.T)) dom
  rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,setLIntegral_const,Real.volume_Ioc] at h
  have f₁ := ENNReal.mul_ne_top (a := ENNReal.ofReal P.c) ENNReal.ofReal_ne_top hf
  have f₂ : ENNReal.ofReal (gain P) * ENNReal.ofReal (P.T-t) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f₁,f₂⟩) h
  simpa only [ENNReal.toReal_add f₁ f₂,ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,
    ENNReal.toReal_ofReal hg,ENNReal.toReal_ofReal P.c_pos.le,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)] using h'

private theorem constant_drift (P : Model) (t : ℝ) (ht : t ≤ P.T) (v : ℝ → ℝ)
    (hv : ∀ s ∈ Ioc t P.T, v s = P.aStar) :
    P.w * (∫⁻ s in Ioc t P.T, ENNReal.ofReal (intensityAt P (v s))).toReal =
    P.c * (∫⁻ s in Ioc t P.T, ENNReal.ofReal (v s)).toReal + gain P * (P.T-t) := by
  have integral (f : ℝ → ℝ) (hn : 0 ≤ f P.aStar) :
      (∫⁻ s in Ioc t P.T, ENNReal.ofReal (f (v s))).toReal = f P.aStar * (P.T-t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => ENNReal.ofReal (f P.aStar))
      (fun s hs => by rw [hv s hs]),setLIntegral_const,Real.volume_Ioc,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  have h := drift P P.aStar (params P).2.1.le
  rw [sub_self,sq,zero_mul,mul_zero,zero_div] at h
  rw [integral (intensityAt P) (div_nonneg (mul_nonneg P.K_pos.le (params P).2.1.le)
    (add_nonneg (params P).2.1.le (mul_nonneg P.M_pos.le (params P).2.1.le))),
    integral (fun y => y) (params P).2.1.le]
  change _ = P.c * (P.aStar * _) + _
  linear_combination -(P.T-t)*h

private theorem verified_value (P : Model) :
    ∀ t ∈ Set.Icc P.t0 P.T, ∀ x : ℝ,
      value P t x (fun _ => P.aStar)
          = P.U x * Real.exp (-P.γ * P.w * P.K * (P.T - t) / (1 + P.M) ^ 2) ∧
      costExp P (fun _ => P.aStar) t x (constControl P.aStar) ≠ ⊤ ∧
      -(1 / P.γ) * (costExp P (fun _ => P.aStar) t x (constControl P.aStar)).toReal
          = value P t x (fun _ => P.aStar) := by
  classical
  intro t ht x
  let b := fun _ : ℝ => P.aStar
  let g := gain P * (P.T-t)
  let price := ENNReal.ofReal (Real.exp (-P.γ * (x+g)))
  have admitMean : Admissible P b := ⟨measurable_const, fun _ _ => (params P).2.1⟩
  have bounds (u : Control) : price ≤ costExp P b t x u ∧
      (u = constControl P.aStar → costExp P b t x u ≤ price) := by
    let v (E : ℕ → ℝ) := u.rateAt P b t E
    let rate (E : ℕ → ℝ) := (∫⁻ s in Ioc t P.T, ENNReal.ofReal (v E s)).toReal
    let comp (E : ℕ → ℝ) := (∫⁻ s in Ioc t P.T, ENNReal.ofReal (intensityAt P (v E s))).toReal
    let N (E : ℕ → ℝ) := ((u.rewardCount P b t E P.T).toNat : ℝ)
    let Z (E : ℕ → ℝ) := ENNReal.ofReal (Real.exp (-(P.γ * P.r)*N E +
      (1 - Real.exp (-(P.γ * P.r))) * comp E))
    have norm : ∫⁻ E, Z E ∂clockLaw = 1 := CryptoMiningMFG.clock_count_exponential_identity P P.aStar (params P).2.1 t ht u (P.γ*P.r) (mul_pos P.γ_pos P.r_pos)
    have norm' : (∫⁻ E, price * Z E ∂clockLaw) = price := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,norm,mul_one]
    let cost (E : ℕ → ℝ) := if u.rewardCount P b t E P.T = ⊤ then 0 else
      ENNReal.ofReal (Real.exp (-P.γ * u.wealth P b t x E P.T))
    have outcomes : ∀ᵐ E ∂clockLaw, price * Z E ≤ cost E ∧
        (u = constControl P.aStar → cost E ≤ price * Z E) := by
      filter_upwards [eventually_stops P b admitMean u t] with E hEnd
      obtain ⟨hn,hf⟩ := realized_finite P b t u E hEnd
      have val : u.wealth P b t x E P.T = x - P.c * rate E + P.r * N E := rfl
      have hw : 1 - Real.exp (-(P.γ * P.r)) = P.γ * P.w := by
        unfold Model.w; rw [neg_mul]; field_simp [P.γ_pos.ne']
      dsimp only [price,Z,cost]
      rw [if_neg hn,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,hw,val]
      constructor
      · apply ENNReal.ofReal_le_ofReal ∘ Real.exp_le_exp.mpr
        have dd : P.w * comp E ≤ P.c * rate E + g :=
          integrated_drift P t ht.2 (v E) (rate_nonneg P P.aStar t u E) hf
        linarith only [mul_le_mul_of_nonneg_left dd P.γ_pos.le]
      · intro hu
        apply ENNReal.ofReal_le_ofReal ∘ Real.exp_le_exp.mpr
        have same (s : ℝ) (hs : s ∈ Ioc t P.T) : v E s = P.aStar := by
          change u.rateAt P b t E s = _
          rw [hu] at hEnd ⊢
          exact constant_rate_after_start P b P.aStar t s (params P).2.1.le hs.1 E hEnd
        have dd : P.w * comp E = P.c * rate E + g := constant_drift P t ht.2 _ same
        linarith only [congrArg (fun y : ℝ => P.γ * y) dd]
    change price ≤ (∫⁻ E, cost E ∂clockLaw) ∧ _
    constructor
    · exact norm' ▸ lintegral_mono_ae (outcomes.mono fun _ h => h.1)
    · intro hu
      exact norm' ▸ lintegral_mono_ae (outcomes.mono fun _ h => h.2 hu)
  have attained := le_antisymm ((bounds _).2 rfl) (bounds _).1
  have infimum : (⨅ u : Control, costExp P b t x u) = price :=
    le_antisymm ((iInf_le _ (constControl P.aStar)).trans attained.le) (le_iInf fun u => (bounds u).1)
  change _ ∧ costExp P b t x (constControl P.aStar) ≠ ⊤ ∧ _
  have extract : value P t x b = -(1/P.γ) * price.toReal := by unfold value; rw [infimum]
  refine ⟨?_,attained.trans_ne ENNReal.ofReal_ne_top,?_⟩
  · rw [extract,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    unfold Model.U
    rw [mul_assoc,← Real.exp_add]
    congr 2
    dsimp [g,gain]
    ring
  · change -(1/P.γ) * (costExp P b t x (constControl P.aStar)).toReal = value P t x b
    rw [extract,attained]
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

private lemma unique_feedback (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0]
    (abar : ℝ → ℝ) (heq : IsEquilibrium P m0 abar) (t : ℝ) (ht : t ∈ Icc P.t0 P.T) :
    abar t = P.aStar ∧ ∀ x : ℝ, optRate P abar t x = P.aStar ∧ 0 < optRate P abar t x ∧
      P.K * optRate P abar t x / (optRate P abar t x + P.M * abar t) = P.K / (1+P.M) := by
  obtain ⟨hpos, hb⟩ := eq_2_10_all_active P m0 abar heq t ht
  refine ⟨hb, fun x => ?_⟩
  have hx : optRate P abar t x = P.aStar := by
    rw [feedback_eq P abar heq.1 t ht x, hb, (star_response P).2]
  refine ⟨hx, hpos x, ?_⟩
  rw [hx, hb, show P.aStar + P.M * P.aStar = (1+P.M)*P.aStar by ring]
  field_simp [(star_response P).1.ne', show 1+P.M ≠ 0 by linarith [P.M_pos]]

theorem solution (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0] :
    IsEquilibrium P m0 (fun _ => P.aStar) ∧
    (∀ abar : ℝ → ℝ, IsEquilibrium P m0 abar → ∀ t ∈ Set.Icc P.t0 P.T,
      abar t = P.aStar ∧
      ∀ x : ℝ, optRate P abar t x = P.aStar ∧ 0 < optRate P abar t x ∧
        P.K * optRate P abar t x / (optRate P abar t x + P.M * abar t) = P.K / (1 + P.M)) ∧
    (∀ t ∈ Set.Icc P.t0 P.T, ∀ x : ℝ,
      value P t x (fun _ => P.aStar)
          = P.U x * Real.exp (-P.γ * P.w * P.K * (P.T - t) / (1 + P.M) ^ 2) ∧
      costExp P (fun _ => P.aStar) t x (constControl P.aStar) ≠ ⊤ ∧
      -(1 / P.γ) * (costExp P (fun _ => P.aStar) t x (constControl P.aStar)).toReal
          = value P t x (fun _ => P.aStar)) := by
  exact ⟨const_rate_equilibrium P m0, unique_feedback P m0, verified_value P⟩
