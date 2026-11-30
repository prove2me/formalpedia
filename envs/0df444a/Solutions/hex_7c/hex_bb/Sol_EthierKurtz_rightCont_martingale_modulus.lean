-- Prove2me | solution 1 for EthierKurtz.rightCont_martingale_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:46.671556+00:00
-- url     : https://prove2.me/submissions/b6b249bb-39bd-4657-9124-bc5a3d482e69

import Theorems.hex_1d.hex_4a.Thm_EthierKurtz_discrete_martingale_modulus

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.CMM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable def dy (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌈(u : ℝ) * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k

lemma le_dy (k : ℕ) (x : ℝ≥0) : x ≤ dy k x := by
  rw [dy, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dy_tendsto (u : ℝ≥0) :
    Tendsto (fun m : ℕ => dy m u) atTop (𝓝[Set.Ici u] u) := by
  have hle : ∀ m, (dy m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [dy]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (le_dy · u)⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => NNReal.coe_le_coe.2 (le_dy m u)) hle
  have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using this

/-- the filtration sampled on the dyadic grid of mesh `2^{-m}` -/
noncomputable def gridFil (ℱ : Filtration ℝ≥0 mΩ) (m : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ ((k : ℝ≥0) / 2 ^ m)
  mono' i j hij := ℱ.mono (by gcongr)
  le' k := ℱ.le _

lemma martingale_grid {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) (m : ℕ) :
    Martingale (fun k : ℕ => N ((k : ℝ≥0) / 2 ^ m)) (gridFil ℱ m) P :=
  ⟨fun k => hN.1 _, fun i j hij => hN.2 _ _ (by gcongr)⟩


theorem cmm (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (N Q : ℝ≥0 → Ω → ℝ) (hN : Martingale N ℱ P) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hg : Martingale (fun t ω => N t ω ^ 2 - Q t ω) ℱ P)
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (s t : ℝ≥0), s ≤ t →
      ENNReal.ofReal (Q t ω - Q s ω) ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + κ ω)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) ≤ s + δ ∧ 5 * ε ≤ |N t ω - N s ω|} ≤
      P.real {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|} +
      (c * (T + 2) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (2 * c * δ + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by
  classical
  set κ0 := (∫⁻ ω, κ ω ∂P).toReal with hκ0
  have hκ0n : 0 ≤ κ0 := ENNReal.toReal_nonneg
  set C := (c * (T + 2) + κ0) / (K * ε ^ 2) + K * (2 * c * δ + κ0) / ε ^ 2 with hC
  set Mm : ℕ → ℕ := fun m => ⌊((T : ℝ) + 1) * 2 ^ m⌋₊
  set Lm : ℕ → ℕ := fun m => ⌊2 * δ * 2 ^ m⌋₊
  set bad : ℕ → Set Ω := fun m => {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ Mm m ∧ j ≤ i + Lm m ∧
    4 * ε ≤ |N ((j : ℝ≥0) / 2 ^ m) ω - N ((i : ℝ≥0) / 2 ^ m) ω|}
  set J : ℕ → Set Ω := fun m => {ω | ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
    ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|}
  have hKε : 0 < (K : ℝ) * ε ^ 2 := by positivity
  have hε2 : 0 < ε ^ 2 := by positivity
  -- Step 1: the discrete estimate on each grid
  have step1 : ∀ m, P.real (bad m) ≤ P.real (J m) + C := by
    intro m
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hd := EthierKurtz.discrete_martingale_modulus P (gridFil ℱ m)
      (fun k => N ((k : ℝ≥0) / 2 ^ m)) (fun k => Q ((k : ℝ≥0) / 2 ^ m))
      (martingale_grid hN m) (fun k => hN2 _) (martingale_grid hg m) (c / 2 ^ m)
      (div_nonneg hc h2m.le) κ hκ (fun ω i j hij => by
        have := hbound ω ((i : ℝ≥0) / 2 ^ m) ((j : ℝ≥0) / 2 ^ m) (by gcongr)
        convert this using 3
        push_cast; ring) (Mm m) (Lm m) K hK ε hε
    have hJ : {ω | ∃ k < Mm m, ε ≤ |N (((k + 1 : ℕ) : ℝ≥0) / 2 ^ m) ω -
        N ((k : ℝ≥0) / 2 ^ m) ω|} ⊆ J m := by
      rintro ω ⟨k, hk, hkε⟩
      refine ⟨k, ?_, by simpa using hkε⟩
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [div_le_iff₀ h2m]
      have h1 : ((k : ℝ) + 1) ≤ Mm m := by exact_mod_cast hk
      have h2 : (Mm m : ℝ) ≤ ((T : ℝ) + 1) * 2 ^ m := Nat.floor_le (by positivity)
      linarith
    have hM : c / 2 ^ m * ((Mm m : ℝ) + 1) ≤ c * (T + 2) := by
      have h2 : (Mm m : ℝ) ≤ ((T : ℝ) + 1) * 2 ^ m := Nat.floor_le (by positivity)
      have h3 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [div_mul_eq_mul_div, div_le_iff₀ h2m]
      have : (Mm m : ℝ) + 1 ≤ ((T : ℝ) + 2) * 2 ^ m := by nlinarith
      nlinarith
    have hL : c / 2 ^ m * (Lm m : ℝ) ≤ 2 * c * δ := by
      have h2 : (Lm m : ℝ) ≤ 2 * δ * 2 ^ m := Nat.floor_le (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ h2m]
      nlinarith
    calc P.real (bad m) ≤ _ := hd
      _ ≤ P.real (J m) + C := by
        rw [hC]
        have := measureReal_mono (μ := P) hJ
        have e1 : (c / 2 ^ m * ((Mm m : ℝ) + 1) + κ0) / (K * ε ^ 2) ≤
            (c * (T + 2) + κ0) / (K * ε ^ 2) := by gcongr
        have e2 : K * (c / 2 ^ m * (Lm m : ℝ) + κ0) / ε ^ 2 ≤ K * (2 * c * δ + κ0) / ε ^ 2 := by
          gcongr
        linarith
  -- Step 2: the continuum event is eventually contained in the grid events
  set B : ℕ → Set Ω := fun n => ⋂ m, ⋂ (_ : n ≤ m), bad m
  have hBmono : Monotone B := by
    intro n n' hnn' ω hω
    simp only [B, Set.mem_iInter] at hω ⊢
    exact fun m hm => hω m (hnn'.trans hm)
  have step2 : {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) ≤ s + δ ∧
      5 * ε ≤ |N t ω - N s ω|} ⊆ ⋃ n, B n := by
    rintro ω ⟨s, t, hst, htT, htδ, h5⟩
    have hs := (hrc ω s).tendsto.comp (dy_tendsto s)
    have ht := (hrc ω t).tendsto.comp (dy_tendsto t)
    have hd : Tendsto (fun m => |N (dy m t) ω - N (dy m s) ω|) atTop
        (𝓝 |N t ω - N s ω|) := (ht.sub hs).abs
    have ev1 : ∀ᶠ m in atTop, 4 * ε ≤ |N (dy m t) ω - N (dy m s) ω| :=
      (hd.eventually (lt_mem_nhds (by linarith : 4 * ε < |N t ω - N s ω|))).mono
        fun m hm => hm.le
    have ev2 : ∀ᶠ m in atTop, (1 : ℝ) ≤ δ * 2 ^ m := by
      have : Tendsto (fun m : ℕ => δ * (2 : ℝ) ^ m) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hδ
      exact this.eventually_ge_atTop 1
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ev1.and ev2)
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    simp only [B, Set.mem_iInter]
    intro m hm
    obtain ⟨h4, hδm⟩ := hn m hm
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    refine ⟨⌈(s : ℝ) * 2 ^ m⌉₊, ⌈(t : ℝ) * 2 ^ m⌉₊, ?_, ?_, ?_, h4⟩
    · exact Nat.ceil_mono (by gcongr)
    · refine Nat.le_floor ?_
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t * 2 ^ m by positivity)
      have htT' : (t : ℝ) ≤ T := htT
      nlinarith
    · have hij : ⌈(s : ℝ) * 2 ^ m⌉₊ ≤ ⌈(t : ℝ) * 2 ^ m⌉₊ := Nat.ceil_mono (by gcongr)
      have hfl : ⌈(t : ℝ) * 2 ^ m⌉₊ - ⌈(s : ℝ) * 2 ^ m⌉₊ ≤ Lm m := by
        refine Nat.le_floor ?_
        rw [Nat.cast_sub hij]
        have a1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t * 2 ^ m by positivity)
        have a2 := Nat.le_ceil ((s : ℝ) * 2 ^ m)
        nlinarith
      omega
  -- Step 3: limits
  set U : ℕ → Set Ω := fun n => ⋃ m, ⋃ (_ : n ≤ m), J m
  have hUanti : Antitone U := by
    intro n n' hnn' ω hω
    simp only [U, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, hnn'.trans hm, h⟩
  have hJmeas : ∀ m, MeasurableSet (J m) := by
    intro m
    have : J m = ⋃ k : ℕ, {ω | ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|} := by
      ext ω; simp [J]
    rw [this]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1
    · simp only [hk, true_and]
      exact measurableSet_le measurable_const
        (continuous_abs.measurable.comp (((hN.1 _).measurable.mono (ℱ.le _) le_rfl).sub
          ((hN.1 _).measurable.mono (ℱ.le _) le_rfl)))
    · simp [hk]
  have hUmeas : ∀ n, MeasurableSet (U n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hJmeas m
  have hlim : {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|} = ⋂ n, U n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, U, Set.mem_iUnion, frequently_atTop, J]
    constructor
    · intro h n; obtain ⟨m, hm, hk⟩ := h n; exact ⟨m, hm, hk⟩
    · intro h n; obtain ⟨m, hm, hk⟩ := h n; exact ⟨m, hm, hk⟩
  rw [hlim]
  have tB := tendsto_measure_iUnion_atTop (μ := P) hBmono
  have tU := tendsto_measure_iInter_atTop (μ := P) (fun n => (hUmeas n).nullMeasurableSet)
    hUanti ⟨0, measure_ne_top _ _⟩
  have tB' : Tendsto (fun n => P.real (B n)) atTop (𝓝 (P.real (⋃ n, B n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tB
  have tU' : Tendsto (fun n => P.real (U n)) atTop (𝓝 (P.real (⋂ n, U n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tU
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨n1, hn1⟩ := eventually_atTop.1
    (tB'.eventually (lt_mem_nhds (by linarith : P.real (⋃ n, B n) - η / 2 <
      P.real (⋃ n, B n))))
  obtain ⟨n2, hn2⟩ := eventually_atTop.1
    (tU'.eventually (gt_mem_nhds (by linarith : P.real (⋂ n, U n) <
      P.real (⋂ n, U n) + η / 2)))
  set m := max n1 n2
  have a1 : P.real (B n1) ≤ P.real (bad m) := measureReal_mono (μ := P) (fun ω hω => by
    simp only [B, Set.mem_iInter] at hω; exact hω m (le_max_left _ _)) (measure_ne_top _ _)
  have a2 : P.real (J m) ≤ P.real (U n2) := measureReal_mono (μ := P) (fun ω hω => by
    simp only [U, Set.mem_iUnion]; exact ⟨m, le_max_right _ _, hω⟩) (measure_ne_top _ _)
  have a3 := measureReal_mono (μ := P) step2 (measure_ne_top _ _)
  have a4 := hn1 n1 le_rfl
  have a5 := hn2 n2 le_rfl
  have a6 := step1 m
  rw [hC] at a6
  linarith

end EthierKurtz.CMM

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (N Q : ℝ≥0 → Ω → ℝ) (hN : Martingale N ℱ P) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hg : Martingale (fun t ω => N t ω ^ 2 - Q t ω) ℱ P)
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (s t : ℝ≥0), s ≤ t →
      ENNReal.ofReal (Q t ω - Q s ω) ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + κ ω)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) ≤ s + δ ∧ 5 * ε ≤ |N t ω - N s ω|} ≤
      P.real {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|} +
      (c * (T + 2) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (2 * c * δ + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by
  exact EthierKurtz.CMM.cmm P ℱ N Q hN hN2 hg hrc c hc κ hκ hbound T δ hδ K hK ε hε
