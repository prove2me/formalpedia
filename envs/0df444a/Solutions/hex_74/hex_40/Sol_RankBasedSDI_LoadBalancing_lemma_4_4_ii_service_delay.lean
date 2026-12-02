-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_ii_service_delay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:52:43.633807+00:00
-- url     : https://prove2.me/submissions/38f28bc6-59e1-40ee-9f12-a505fdb08750

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_97.hex_14.Thm_ManyServerQED_Scheduling_poisson_rows_centered_finite_observation_limit
import Theorems.hex_ae.hex_ad.Thm_ManyServerQED_Scheduling_poisson_rows_centered_interval_modulus_bound
import Theorems.hex_ff.hex_01.Thm_BellWilliams2001_ThresholdPolicy_joint_centered_renewal_limits
import Theorems.hex_95.hex_79.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_service_renewal_fclt
import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_qlr
open RankBasedSDI.LoadBalancing

variable {N : ℕ}

/-! ### Potential service as a natural number -/

/-- The potential service count `S(t)` as a natural number (`⊤ ↦ 0`, never used). -/
noncomputable def Shat (z : ℕ → ℝ) (t : ℝ) : ℕ := (potentialService z t).toNat

theorem ps_mono (z : ℕ → ℝ) {t t' : ℝ} (h : t ≤ t') :
    potentialService z t ≤ potentialService z t' :=
  iSup₂_le fun k hk => le_iSup₂_of_le
    (f := fun (k : ℕ) (_ : ∑ j ∈ Finset.range k, z j ≤ t') => (k : ℕ∞)) k (hk.trans h) le_rfl

theorem ps_ge (z : ℕ → ℝ) {t : ℝ} {k : ℕ} (h : ∑ j ∈ Finset.range k, z j ≤ t) :
    (k : ℕ∞) ≤ potentialService z t :=
  le_iSup₂_of_le (f := fun (k : ℕ) (_ : ∑ j ∈ Finset.range k, z j ≤ t) => (k : ℕ∞)) k h le_rfl

theorem ps_eq (z : ℕ → ℝ) {t : ℝ} (h : potentialService z t ≠ ⊤) :
    potentialService z t = (Shat z t : ℕ∞) :=
  (ENat.coe_toNat h).symm

theorem psum_mono {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) {k l : ℕ} (h : k ≤ l) :
    ∑ j ∈ Finset.range k, z j ≤ ∑ j ∈ Finset.range l, z j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun j _ _ => hz j

theorem gap_pos {z : ℕ → ℝ} {t : ℝ} (h : potentialService z t ≠ ⊤) :
    t < ∑ j ∈ Finset.range (Shat z t + 1), z j := by
  by_contra hc
  push_neg at hc
  have := ps_ge z hc
  rw [ps_eq z h] at this
  norm_cast at this
  omega

theorem Shat_const {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) {t t' : ℝ} (h : potentialService z t ≠ ⊤)
    (htt : t ≤ t') (ht' : t' < ∑ j ∈ Finset.range (Shat z t + 1), z j) :
    Shat z t' = Shat z t := by
  have hle : potentialService z t' ≤ (Shat z t : ℕ∞) := by
    refine iSup₂_le fun k hk => ?_
    by_contra hc
    push_neg at hc
    have hc' : Shat z t < k := by exact_mod_cast hc
    have := psum_mono hz (show Shat z t + 1 ≤ k by omega)
    linarith
  have hge : (Shat z t : ℕ∞) ≤ potentialService z t' := (ps_eq z h) ▸ ps_mono z htt
  have heq : potentialService z t' = Shat z t := le_antisymm hle hge
  show (potentialService z t').toNat = Shat z t
  rw [heq, ENat.toNat_coe]

theorem Shat_mono {z : ℕ → ℝ} {t t' : ℝ} (h : t ≤ t') (hfin : potentialService z t' ≠ ⊤) :
    Shat z t ≤ Shat z t' :=
  ENat.toNat_le_toNat (ps_mono z h) hfin

/-! ### Measurability of the potential service count -/

theorem ps_le_meas (n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × ℝ | potentialService p.1 p.2 ≤ n} := by
  have : {p : (ℕ → ℝ) × ℝ | potentialService p.1 p.2 ≤ n} =
      ⋂ k : ℕ, {p | ∑ j ∈ Finset.range k, p.1 j ≤ p.2 → k ≤ n} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, potentialService, iSup₂_le_iff, Nat.cast_le]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k ≤ n
  · simp [hk]
  · simp only [hk, imp_false]
    exact (measurableSet_le (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp
      measurable_fst) measurable_snd).compl

theorem Shat_meas_nat : Measurable (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) := by
  refine measurable_to_countable' fun n => ?_
  rcases n with _ | m
  · have : (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) ⁻¹' {0} =
        {p | potentialService p.1 p.2 ≤ (0 : ℕ)} ∪
          ⋂ m : ℕ, {p | potentialService p.1 p.2 ≤ m}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Shat, ENat.toNat_eq_zero, Set.mem_union,
        Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      generalize potentialService p.1 p.2 = e
      induction e using ENat.recTopCoe with
      | top => simp
      | coe k =>
        constructor
        · rintro (h | h)
          · left; rw [h]; simp
          · exact absurd h (ENat.coe_ne_top k)
        · rintro (h | h)
          · left; exact_mod_cast Nat.le_zero.1 (by exact_mod_cast h)
          · exact absurd le_rfl (h k)
    rw [this]
    exact (ps_le_meas 0).union (MeasurableSet.iInter fun m => (ps_le_meas m).compl)
  · have : (fun p : (ℕ → ℝ) × ℝ => Shat p.1 p.2) ⁻¹' {m + 1} =
        {p | potentialService p.1 p.2 ≤ (m + 1 : ℕ)} \ {p | potentialService p.1 p.2 ≤ m} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Shat, Set.mem_diff, Set.mem_setOf_eq]
      rw [ENat.toNat_eq_iff (Nat.succ_ne_zero m)]
      generalize potentialService p.1 p.2 = e
      induction e using ENat.recTopCoe with
      | top =>
        constructor
        · intro h; exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top (m + 1))
        · intro h; exact absurd (top_le_iff.1 h.1) (by exact_mod_cast ENat.natCast_ne_top (m + 1))
      | coe k =>
        simp only [Nat.cast_inj, Nat.cast_le]
        omega
    rw [this]
    exact (ps_le_meas (m + 1)).diff (ps_le_meas m)

theorem Shat_meas : Measurable (fun p : (ℕ → ℝ) × ℝ => (Shat p.1 p.2 : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp Shat_meas_nat

end Aux_RankBasedSDI_qlr

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_l44
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

variable {N : ℕ}

theorem mono_leftlim' {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  have hg : Monotone (fun u => f (max u 0)) := fun u v huv =>
    hf (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max huv le_rfl)
  refine ⟨_, (hg.tendsto_nhdsLT t).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  simp only [max_eq_left hu.1.le]

/-- Our Poisson processes, time-changed by `s ↦ c s`, are Poisson processes in the sense of
`ManyServerQED.Scheduling`. -/
theorem poisson_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0}
    {Np : Ω → ℝ → ℝ} (h : RankBasedSDI.LoadBalancing.IsPoissonProcess P rate Np)
    (hmeas : ∀ t, Measurable fun ω => Np ω t) {c : ℝ} (hc : 0 ≤ c) :
    ManyServerQED.Scheduling.IsPoissonProcess P (fun ω s => Np ω (c * s)) (rate * c) where
  rate_nonneg := mul_nonneg rate.2 hc
  zero ω := by simp [h.1 ω]
  nat_valued ω t ht := h.2.1 ω (c * t) (mul_nonneg hc ht)
  mono ω := fun s hs t ht hst => h.2.2.1 ω (Set.mem_Ici.2 (mul_nonneg hc hs))
    (Set.mem_Ici.2 (mul_nonneg hc ht)) (mul_le_mul_of_nonneg_left hst hc)
  cadlag ω := by
    refine ⟨fun t ht => ?_, fun t ht => mono_leftlim' (fun s hs t' ht' hst =>
      h.2.2.1 ω (Set.mem_Ici.2 (mul_nonneg hc hs)) (Set.mem_Ici.2 (mul_nonneg hc ht'))
        (mul_le_mul_of_nonneg_left hst hc)) ht⟩
    have h1 := h.2.2.2.1 ω (c * t) (mul_nonneg hc ht)
    exact h1.comp (continuous_const.mul continuous_id).continuousWithinAt
      fun s hs => mul_le_mul_of_nonneg_left hs hc
  meas t := hmeas (c * t)
  indep_incr m s hs0 hs := by
    have hnn : ∀ j, 0 ≤ c * s j := fun j => mul_nonneg hc (hs0.trans (hs (Fin.zero_le j)))
    have hmono : Monotone (fun j => (⟨c * s j, hnn j⟩ : ℝ≥0)) := fun a b hab => by
      show c * s a ≤ c * s b
      exact mul_le_mul_of_nonneg_left (hs hab) hc
    exact h.2.2.2.2.1 m _ hmono
  law s t hs hst j := by
    have hl := (h.2.2.2.2.2 (c * s) (c * t) (mul_nonneg hc hs)
      (mul_le_mul_of_nonneg_left hst hc)).map_eq
    have hmX : Measurable fun ω => Np ω (c * t) - Np ω (c * s) := (hmeas _).sub (hmeas _)
    have : P {ω | Np ω (c * t) - Np ω (c * s) = j} =
        (P.map fun ω => Np ω (c * t) - Np ω (c * s)) {(j : ℝ)} := by
      rw [Measure.map_apply hmX (measurableSet_singleton _)]; rfl
    rw [this, hl, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun k : ℕ => (k : ℝ)) ⁻¹' {(j : ℝ)} = {j} := by
      ext k; simp
    rw [hpre]
    congr 2
    rw [← mul_sub, show (rate : ℝ) * c * (t - s) = rate * (c * (t - s)) by ring,
      Real.toNNReal_mul (NNReal.coe_nonneg rate), Real.toNNReal_coe]

/-- `λⁿ / n → λ` from (2.9). -/
theorem rate_ratio {a : ℕ → ℝ} {l lhat : ℝ}
    (h : Tendsto (fun n : ℕ => (a n - n * l) / Real.sqrt n) atTop (𝓝 lhat)) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 l) := by
  have hs : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hp := (h.mul hs).add_const l
  rw [mul_zero, zero_add] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hsq0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  rw [Real.sq_sqrt hn'.le]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Some system has a positive arrival rate at server `i`. -/
theorem exists_pos_rate (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) :
    ∃ n0, 0 < (S.lam n0 i : ℝ) := by
  have h := rate_ratio (H.tendsto_lamHat i)
  obtain ⟨n0, hn0⟩ := (h.eventually (lt_mem_nhds (H.lam_pos i))).exists_forall_of_atTop
  refine ⟨max n0 1, ?_⟩
  have := hn0 (max n0 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < (max n0 1 : ℕ) := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right n0 1))
  by_contra hc
  push Not at hc
  have : (S.lam (max n0 1) i : ℝ) / (max n0 1 : ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hpos.le
  linarith

/-- Finite-dimensional convergence of a centered arrival stream `Êⁿᵢ`. -/
theorem poisson_stream_fdd (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω)
    {q : ℕ} (τ : Fin q → ℝ) (hτ : ∀ j, 0 ≤ τ j) :
    haveI := S.isProbability
    TendstoInDistribution (fun (n : ℕ) ω j => Ehat S n ω (τ j) i) atTop
      (fun ω j => Real.sqrt (H.lam i) * B (τ j).toNNReal ω) (fun _ => S.P) P' := by
  haveI := S.isProbability
  obtain ⟨n0, hn0⟩ := exists_pos_rate S H i
  have hconv := rate_ratio (H.tendsto_lamHat i)
  have h0 := poisson_conv (S.E_poisson n0 i) (S.E_measurable n0 i)
    (show (0 : ℝ) ≤ 1 / (S.lam n0 i : ℝ) by positivity)
  rw [mul_one_div_cancel hn0.ne'] at h0
  have hconv' : Tendsto (fun n : ℕ => (S.lam n i : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (H.lam i)) :=
    hconv.congr fun n => div_eq_mul_one_div _ _
  have h := ManyServerQED.Scheduling.poisson_rows_centered_finite_observation_limit
    (P := S.P) (P₀ := S.P) (P' := P')
    (fun (n : ℕ) ω s => S.E n i ω ((1 / (n : ℝ)) * s)) (fun n => (S.lam n i : ℝ) * (1 / n))
    (fun n => poisson_conv (S.E_poisson n i) (S.E_measurable n i) (by positivity))
    (H.lam i) (H.lam_pos i).le hconv'
    (fun ω s => S.E n0 i ω ((1 / (S.lam n0 i : ℝ)) * s)) h0
    hB hBc τ hτ
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  funext j
  unfold Ehat
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    congr 1
    rw [show 1 / (n : ℝ) * (n * τ j) = τ j by field_simp]
    field_simp

/-- Asymptotic modulus bound for a centered arrival stream `Êⁿᵢ`. -/
theorem poisson_stream_mod (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω)
    (T : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Ehat S n ω s i - Ehat S n ω t i|} ≤ ENNReal.ofReal η := by
  haveI := S.isProbability
  obtain ⟨n0, hn0⟩ := exists_pos_rate S H i
  have hconv := rate_ratio (H.tendsto_lamHat i)
  have h0 := poisson_conv (S.E_poisson n0 i) (S.E_measurable n0 i)
    (show (0 : ℝ) ≤ 1 / (S.lam n0 i : ℝ) by positivity)
  rw [mul_one_div_cancel hn0.ne'] at h0
  have hconv' : Tendsto (fun n : ℕ => (S.lam n i : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (H.lam i)) :=
    hconv.congr fun n => div_eq_mul_one_div _ _
  obtain ⟨δ, hδ, hev⟩ := ManyServerQED.Scheduling.poisson_rows_centered_interval_modulus_bound
    (P := S.P) (P₀ := S.P) (P' := P')
    (fun (n : ℕ) ω s => S.E n i ω ((1 / (n : ℝ)) * s)) (fun n => (S.lam n i : ℝ) * (1 / n))
    (fun n => poisson_conv (S.E_poisson n i) (S.E_measurable n i) (by positivity))
    (H.lam i) (H.lam_pos i).le hconv'
    (fun ω s => S.E n0 i ω ((1 / (S.lam n0 i : ℝ)) * s)) h0
    hB hBc T ε η hε hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  convert hn using 3
  ext ω
  have hE : ∀ s, Ehat S n ω s i = (S.E n i ω (1 / (n : ℝ) * ((n : ℝ) * s)) -
      (n : ℝ) * ((S.lam n i : ℝ) * (1 / (n : ℝ))) * s) / Real.sqrt n := by
    intro s
    unfold Ehat
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      congr 1
      rw [show 1 / (n : ℝ) * (n * s) = s by field_simp]
      field_simp
  simp only [Set.mem_setOf_eq, hE]

end Aux_RankBasedSDI_l44
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_l44
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

/-! ### Deterministic facts about the counting function -/

noncomputable def posf (x : ℝ) : ℝ := if 0 < x then x else 1

theorem posf_meas : Measurable posf :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem posf_pos (x : ℝ) : 0 < posf x := by
  unfold posf; split_ifs with h
  · exact h
  · exact one_pos

theorem ps_scale (z : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    potentialService (fun l => c * z l) (c * t) = potentialService z t := by
  unfold potentialService
  simp_rw [← Finset.mul_sum, mul_le_mul_iff_right₀ hc]

theorem Shat_rc {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) (u : ℝ) :
    ContinuousWithinAt (fun w => (Aux_RankBasedSDI_qlr.Shat z w : ℝ)) (Ici u) u := by
  by_cases h : potentialService z u = ⊤
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : potentialService z w = ⊤ :=
      top_le_iff.1 (h ▸ Aux_RankBasedSDI_qlr.ps_mono z (Set.mem_Ici.1 hw))
    simp [Aux_RankBasedSDI_qlr.Shat, hw', h]
  · have hg := Aux_RankBasedSDI_qlr.gap_pos h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsGE hg] with w hw
    rw [Aux_RankBasedSDI_qlr.Shat_const hz h hw.1 hw.2]

/-- A right-continuous function at a point of `[0, T]` is approximated there by its values at
rational points of `[0, T]`. -/
theorem rat_near {f : ℝ → ℝ} {T : ℕ} {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ))
    (hf : ContinuousWithinAt f (Ici s) s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℚ, (a : ℝ) ∈ Icc 0 (T : ℝ) ∧ |(a : ℝ) - s| ≤ ρ ∧ |f a - f s| ≤ ρ := by
  rcases eq_or_lt_of_le hs.2 with h | h
  · refine ⟨(T : ℚ), ?_, ?_, ?_⟩
    · rw [Rat.cast_natCast]; exact ⟨Nat.cast_nonneg T, le_rfl⟩
    · rw [Rat.cast_natCast, h, sub_self, abs_zero]; exact hρ.le
    · rw [Rat.cast_natCast, h, sub_self, abs_zero]; exact hρ.le
  · obtain ⟨ρ1, hρ1, hc⟩ := Metric.continuousWithinAt_iff.1 hf ρ hρ
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s < min (s + min ρ ρ1) T from
      lt_min (by linarith [lt_min hρ hρ1]) h)
    have hb1 : (a : ℝ) < s + min ρ ρ1 := lt_of_lt_of_le ha2 (min_le_left _ _)
    have hb2 : (a : ℝ) < T := lt_of_lt_of_le ha2 (min_le_right _ _)
    have hd : |(a : ℝ) - s| < min ρ ρ1 := by
      rw [abs_of_pos (by linarith)]; linarith
    refine ⟨a, ⟨by linarith [hs.1], hb2.le⟩, hd.le.trans (min_le_left _ _), ?_⟩
    have := hc (x := (a : ℝ)) (Set.mem_Ici.2 ha1.le)
      (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at this
    exact this.le

/-- Transfer of a modulus bound through equality of laws of the driving sequences. -/
theorem mod_transfer {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : Measure Ω1} {P2 : Measure Ω2} {Y1 : Ω1 → ℕ → ℝ} {Y2 : Ω2 → ℕ → ℝ}
    (hY1 : Measurable Y1) (hY2 : Measurable Y2) (hlaw : P1.map Y1 = P2.map Y2)
    {g : (ℕ → ℝ) → ℝ → ℝ} (hg : ∀ t, Measurable fun v => g v t) {D : Set (ℕ → ℝ)}
    (hD : ∀ᵐ ω ∂P1, Y1 ω ∈ D) {T : ℕ}
    (hrc : ∀ v ∈ D, ∀ s ∈ Icc 0 (T : ℝ), ContinuousWithinAt (g v) (Ici s) s)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    P1 {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |g (Y1 ω) s - g (Y1 ω) t|} ≤
      P2 {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ 2 * δ ∧
        ε / 2 ≤ |g (Y2 ω) s - g (Y2 ω) t|} := by
  set M : Set (ℕ → ℝ) := ⋃ a : ℚ, ⋃ b : ℚ, {v | ((a : ℝ) ∈ Icc 0 (T : ℝ) ∧
    (b : ℝ) ∈ Icc 0 (T : ℝ) ∧ |(a : ℝ) - b| ≤ 2 * δ) ∧ ε / 2 ≤ |g v a - g v b|} with hM
  have hMm : MeasurableSet M := by
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    by_cases hp : (a : ℝ) ∈ Icc 0 (T : ℝ) ∧ (b : ℝ) ∈ Icc 0 (T : ℝ) ∧ |(a : ℝ) - b| ≤ 2 * δ
    · simp only [hp, true_and]
      exact measurableSet_le measurable_const (((hg _).sub (hg _)).abs)
    · simp only [hp, false_and, Set.setOf_false, MeasurableSet.empty]
  have h1 : {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
      ε ≤ |g (Y1 ω) s - g (Y1 ω) t|} ⊆ {ω | Y1 ω ∉ D} ∪ Y1 ⁻¹' M := by
    rintro ω ⟨s, hs, t, ht, hst, hgst⟩
    by_cases hω : Y1 ω ∈ D
    · right
      have hρ : 0 < min (δ / 2) (ε / 4) := lt_min (by linarith) (by linarith)
      obtain ⟨a, ha, has, hga⟩ := rat_near hs (hrc _ hω s hs) hρ
      obtain ⟨b, hb, hbt, hgb⟩ := rat_near ht (hrc _ hω t ht) hρ
      have hm1 := min_le_left (δ / 2) (ε / 4)
      have hm2 := min_le_right (δ / 2) (ε / 4)
      simp only [hM, Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨a, b, ⟨ha, hb, ?_⟩, ?_⟩
      · have : |(a : ℝ) - b| ≤ |(a : ℝ) - s| + |s - t| + |t - b| := by
          calc |(a : ℝ) - b| = |((a : ℝ) - s) + (s - t) + (t - b)| := by ring_nf
            _ ≤ |(a : ℝ) - s| + |s - t| + |t - b| := abs_add_three _ _ _
        rw [abs_sub_comm t] at this
        linarith
      · have : |g (Y1 ω) s - g (Y1 ω) t| ≤ |g (Y1 ω) a - g (Y1 ω) s| +
            |g (Y1 ω) a - g (Y1 ω) b| + |g (Y1 ω) b - g (Y1 ω) t| := by
          calc |g (Y1 ω) s - g (Y1 ω) t| = |-(g (Y1 ω) a - g (Y1 ω) s) +
                (g (Y1 ω) a - g (Y1 ω) b) + (g (Y1 ω) b - g (Y1 ω) t)| := by ring_nf
            _ ≤ |-(g (Y1 ω) a - g (Y1 ω) s)| + |g (Y1 ω) a - g (Y1 ω) b| +
                |g (Y1 ω) b - g (Y1 ω) t| := abs_add_three _ _ _
            _ = _ := by rw [abs_neg]
        linarith
    · left; exact hω
  have h2 : Y2 ⁻¹' M ⊆ {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ),
      |s - t| ≤ 2 * δ ∧ ε / 2 ≤ |g (Y2 ω) s - g (Y2 ω) t|} := by
    intro ω hω
    simp only [hM, Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq] at hω
    obtain ⟨a, b, ⟨ha, hb, hab⟩, hg'⟩ := hω
    exact ⟨a, ha, b, hb, hab, hg'⟩
  have hnull : P1 {ω | Y1 ω ∉ D} = 0 := by
    rw [ae_iff] at hD; exact hD
  calc _ ≤ P1 ({ω | Y1 ω ∉ D} ∪ Y1 ⁻¹' M) := measure_mono h1
    _ ≤ P1 {ω | Y1 ω ∉ D} + P1 (Y1 ⁻¹' M) := measure_union_le _ _
    _ = (P1.map Y1) M := by rw [hnull, zero_add, Measure.map_apply hY1 hMm]
    _ = P2 (Y2 ⁻¹' M) := by rw [hlaw, Measure.map_apply hY2 hMm]
    _ ≤ _ := measure_mono h2

/-- Transfer of convergence in distribution through eventual equality of laws. -/
theorem tid_of_map_eq {Ω1 Ω2 Ω' E : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P1 : Measure Ω1} {P2 : Measure Ω2} {P' : Measure Ω'} [IsProbabilityMeasure P1]
    [IsProbabilityMeasure P2] [IsProbabilityMeasure P'] {X1 : ℕ → Ω1 → E} {X2 : ℕ → Ω2 → E}
    {Z : Ω' → E} (h : TendstoInDistribution X1 atTop Z (fun _ => P1) P')
    (hX2 : ∀ n, AEMeasurable (X2 n) P2) (hmap : ∀ᶠ n in atTop, P1.map (X1 n) = P2.map (X2 n)) :
    TendstoInDistribution X2 atTop Z (fun _ => P2) P' where
  forall_aemeasurable := hX2
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr' (by
    filter_upwards [hmap] with n hn
    exact Subtype.ext hn)

/-! ### Laws of the normalized service times -/

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem phi_nonpos (S : LoadBalancingSequence Ω N) (i : Fin N) : S.Φser i (Iic 0) = 0 := by
  rw [← Iio_union_right]
  exact measure_union_null (S.Φser_nonneg i) (S.Φser_no_atom i)

theorem posf_ae (S : LoadBalancingSequence Ω N) (i : Fin N) : posf =ᵐ[S.Φser i] id := by
  have : ∀ᵐ x ∂(S.Φser i), 0 < x := by
    rw [ae_iff]
    convert phi_nonpos S i using 2
    ext x; simp
  filter_upwards [this] with x hx
  simp [posf, hx]

theorem norm_law (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (k : ℕ) :
    S.P.map (fun ω => S.mu n i * S.Z n i (k + 1) ω) = S.Φser i := by
  have hl := (S.Z_law n i k).map_eq
  have hm : Measurable (fun x : ℝ => S.mu n i * x) := by fun_prop
  have hd : Measurable (fun x : ℝ => x / S.mu n i) := by fun_prop
  rw [show (fun ω => S.mu n i * S.Z n i (k + 1) ω) = (fun x => S.mu n i * x) ∘ S.Z n i (k + 1)
    from rfl, ← Measure.map_map hm (S.Z_measurable n i (k + 1)), hl, Measure.map_map hm hd]
  have : (fun x => S.mu n i * x) ∘ (fun x => x / S.mu n i) = id := by
    funext x
    simp only [Function.comp, id]
    field_simp [(S.mu_pos n i).ne']
  rw [this, Measure.map_id]

theorem V_law (S : LoadBalancingSequence Ω N) (i : Fin N) (k : ℕ) :
    S.P.map (fun ω => posf (S.mu 0 i * S.Z 0 i (k + 1) ω)) = S.Φser i := by
  have hf : Measurable (fun ω => S.mu 0 i * S.Z 0 i (k + 1) ω) :=
    measurable_const.mul (S.Z_measurable 0 i (k + 1))
  refine (Measure.map_map posf_meas hf).symm.trans ?_
  rw [norm_law, Measure.map_congr (posf_ae S i), Measure.map_id]

theorem seq_law (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) :
    S.P.map (fun ω (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω) =
      Measure.infinitePi (fun _ : ℕ => S.Φser i) := by
  haveI := S.isProbability
  have hind : iIndepFun (fun (l : ℕ) ω => S.mu n i * S.Z n i (l + 1) ω) S.P :=
    (S.Z_iid n i).comp (fun _ x => S.mu n i * x) (fun _ => by fun_prop)
  refine (hind.map_fun_eq_infinitePi_map
    (fun l => measurable_const.mul (S.Z_measurable n i (l + 1)))).trans ?_
  congr 1; funext l; exact norm_law S n i l

theorem Vseq_law (S : LoadBalancingSequence Ω N) (i : Fin N) :
    S.P.map (fun ω (l : ℕ) => posf (S.mu 0 i * S.Z 0 i (l + 1) ω)) =
      Measure.infinitePi (fun _ : ℕ => S.Φser i) := by
  haveI := S.isProbability
  have hind : iIndepFun (fun (l : ℕ) ω => posf (S.mu 0 i * S.Z 0 i (l + 1) ω)) S.P :=
    (S.Z_iid 0 i).comp (fun _ x => posf (S.mu 0 i * x))
      (fun _ => posf_meas.comp (measurable_const.mul measurable_id))
  refine (hind.map_fun_eq_infinitePi_map
    (fun l => posf_meas.comp (measurable_const.mul (S.Z_measurable 0 i (l + 1))))).trans ?_
  congr 1; funext l; exact V_law S i l

end Aux_RankBasedSDI_l44
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_l44
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

theorem fin1_norm (f : Fin 1 → ℝ) : ‖f‖ = |f 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
      rw [Subsingleton.elim j 0, Real.norm_eq_abs])
    (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f 0)

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The centered, scaled counting function of a sequence of normalized service times. -/
noncomputable def gfun (S : LoadBalancingSequence Ω N) (i : Fin N) (n : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    ℝ :=
  ((Aux_RankBasedSDI_qlr.Shat v (S.mu n i * t) : ℝ) - S.mu n i * t) / Real.sqrt n

theorem gfun_meas (S : LoadBalancingSequence Ω N) (i : Fin N) (n : ℕ) (t : ℝ) :
    Measurable fun v => gfun S i n v t :=
  ((Aux_RankBasedSDI_qlr.Shat_meas.comp (measurable_id.prodMk measurable_const)).sub_const _).div_const _

theorem service_renewal (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω) :
    haveI := S.isProbability
    let R (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
      (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
        S.mu n i * t) / Real.sqrt n
    (∀ (q : ℕ) (τ : Fin q → ℝ), (∀ j, 0 ≤ τ j) →
      TendstoInDistribution (fun (n : ℕ) ω j => R n ω (τ j)) atTop
        (fun ω j => Real.sqrt (H.mu i) * serviceSD S i * B (τ j).toNNReal ω) (fun _ => S.P) P') ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |R n ω s - R n ω t|} ≤ ENNReal.ofReal η) := by
  haveI := S.isProbability
  intro R
  set V : Fin 1 → ℕ → Ω → ℝ := fun _ l ω => posf (S.mu 0 i * S.Z 0 i (l + 1) ω) with hV
  set r : ℕ → ℝ := fun n => Real.sqrt (max (n : ℝ) 1) with hr
  set aN : ℕ → Fin 1 → ℝ := fun n _ => S.mu n i / max (n : ℝ) 1 with haN
  have hVm : ∀ c l, Measurable (V c l) := fun _ l =>
    posf_meas.comp (measurable_const.mul (S.Z_measurable 0 i (l + 1)))
  have hVind : ∀ c, iIndepFun (V c) S.P := fun _ =>
    (S.Z_iid 0 i).comp (fun _ x => posf (S.mu 0 i * x))
      (fun _ => posf_meas.comp (measurable_const.mul measurable_id))
  have hVlaw : ∀ c l, S.P.map (V c l) = S.Φser i := fun _ l => V_law S i l
  have hident : ∀ c l, IdentDistrib (V c l) (V c 0) S.P S.P := fun c l =>
    ⟨(hVm c l).aemeasurable, (hVm c 0).aemeasurable, by rw [hVlaw c l, hVlaw c 0]⟩
  have hLp : ∀ c, MemLp (V c 0) 2 S.P := by
    intro c
    have h1 : MemLp (fun x : ℝ => x) 2 (S.Φser i) :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (S.Φser_sq_integrable i)
    rw [← hVlaw c 0] at h1
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hVm c 0).aemeasurable).1 h1
  have hmean : ∀ c, ∫ ω, V c 0 ω ∂S.P = 1 := by
    intro c
    have h1 := integral_map (μ := S.P) (hVm c 0).aemeasurable (f := fun y : ℝ => y)
      measurable_id.aestronglyMeasurable
    rw [hVlaw c 0] at h1
    have h2 := S.Φser_mean i
    linarith
  have hr1 : ∀ n, 1 ≤ r n := fun n => by
    have := Real.sqrt_le_sqrt (le_max_right (n : ℝ) 1)
    rwa [Real.sqrt_one] at this
  have hrlim : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_natCast_atTop_atTop)
  have haN0 : ∀ n c, 0 ≤ aN n c := fun n _ =>
    div_nonneg (S.mu_pos n i).le (zero_le_one.trans (le_max_right _ _))
  have halim : ∀ c, Tendsto (fun n => aN n c) atTop (𝓝 (H.mu i)) := fun _ => by
    refine (rate_ratio (H.tendsto_muHat i)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmx : max (n : ℝ) 1 = n := max_eq_left (by exact_mod_cast hn)
    simp only [haN, hmx]
  have h := joint_centered_renewal_limits V hVm hVind hident hLp hmean
    (fun _ l ω => posf_pos _) iIndepFun.of_subsingleton r hr1 hrlim aN haN0
    (fun _ => H.mu i) (fun _ => H.mu_pos i) halim (fun _ => B) (fun _ => hB) (fun _ => hBc)
    iIndepFun.of_subsingleton
  dsimp only at h
  obtain ⟨hfdd, hmod⟩ := h
  have hvar : variance (V 0 0) S.P = ∫ x, (x - 1) ^ 2 ∂(S.Φser i) := by
    rw [variance_eq_integral (hVm 0 0).aemeasurable, hmean 0]
    have h1 := integral_map (μ := S.P) (hVm 0 0).aemeasurable (f := fun y : ℝ => (y - 1) ^ 2)
      (by fun_prop : Measurable fun y : ℝ => (y - 1) ^ 2).aestronglyMeasurable
    rw [hVlaw 0 0] at h1
    exact h1.symm
  have hcoef : Real.sqrt (H.mu i * variance (V 0 0) S.P) =
      Real.sqrt (H.mu i) * serviceSD S i := by
    rw [hvar, Real.sqrt_mul (H.mu_pos i).le]; rfl
  -- pointwise identities
  have hX : ∀ n : ℕ, 1 ≤ n → ∀ ω t,
      (((renewalCount (fun j => ∑ l ∈ Finset.range j, V 0 l ω) (aN n 0 * (r n ^ 2 * t))).toNat
        : ℝ) - aN n 0 * (r n ^ 2 * t)) / r n = gfun S i n (fun l => V 0 l ω) t := by
    intro n hn ω t
    have hmx : max (n : ℝ) 1 = n := max_eq_left (by exact_mod_cast hn)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hl : aN n 0 * (r n ^ 2 * t) = S.mu n i * t := by
      simp only [haN, hr, hmx, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    rw [hl]
    simp only [gfun, hr, hmx]
    rfl
  have hR : ∀ n ω t, R n ω t = gfun S i n (fun l => S.mu n i * S.Z n i (l + 1) ω) t := by
    intro n ω t
    simp only [R, gfun]
    rw [show renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t =
      potentialService (fun l => S.Z n i (l + 1) ω) t from rfl,
      ← ps_scale (fun l => S.Z n i (l + 1) ω) (S.mu_pos n i) t]
    rfl
  have hY1 : ∀ n, Measurable fun ω (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω := fun n =>
    measurable_pi_lambda _ fun l => measurable_const.mul (S.Z_measurable n i (l + 1))
  have hYV : Measurable fun ω (l : ℕ) => V 0 l ω := measurable_pi_lambda _ fun l => hVm 0 l
  have hlaw : ∀ n, S.P.map (fun ω (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω) =
      S.P.map (fun ω (l : ℕ) => V 0 l ω) := fun n => by
    rw [seq_law]; exact (Vseq_law S i).symm
  refine ⟨fun q τ hτ => ?_, fun T ε η hε hη => ?_⟩
  · have hG : ∀ n, Measurable fun (v : ℕ → ℝ) (j : Fin q) => gfun S i n v (τ j) := fun n =>
      measurable_pi_lambda _ fun j => gfun_meas S i n (τ j)
    have h1 := (hfdd q τ hτ).continuous_comp
      (g := fun (f : Fin q → Fin 1 → ℝ) (j : Fin q) => f j 0) (by fun_prop)
    have h2 := h1.congr (fun n => EventuallyEq.rfl)
      (T := fun ω j => Real.sqrt (H.mu i) * serviceSD S i * B (τ j).toNNReal ω)
      (Eventually.of_forall fun ω => by funext j; simp only [Function.comp, hcoef])
    refine tid_of_map_eq h2 (fun n => ?_) ?_
    · have : (fun ω j => R n ω (τ j)) =
          (fun v j => gfun S i n v (τ j)) ∘ (fun ω (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω) := by
        funext ω j; exact hR n ω (τ j)
      rw [this]; exact ((hG n).comp (hY1 n)).aemeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have e2 : (fun ω j => R n ω (τ j)) =
          (fun v j => gfun S i n v (τ j)) ∘ (fun ω (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω) := by
        funext ω j; exact hR n ω (τ j)
      rw [e2, ← Measure.map_map (hG n) (hY1 n), hlaw n, Measure.map_map (hG n) hYV]
      congr 1
      funext ω j
      exact hX n hn ω (τ j)
  · obtain ⟨δ0, hδ0, hev⟩ := hmod T (ε / 2) η (by linarith) hη
    refine ⟨δ0 / 2, by linarith, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    refine le_trans ?_ hn
    have hD : ∀ᵐ ω ∂S.P, (fun (l : ℕ) => S.mu n i * S.Z n i (l + 1) ω) ∈
        {v : ℕ → ℝ | ∀ l, 0 ≤ v l} := by
      simp only [Set.mem_setOf_eq]
      rw [ae_all_iff]; intro l
      have h0 : ∀ᵐ x ∂(S.Φser i), 0 ≤ x := by
        rw [ae_iff]; convert S.Φser_nonneg i using 2; ext x; simp
      rw [← norm_law S n i l] at h0
      exact ae_of_ae_map (measurable_const.mul (S.Z_measurable n i (l + 1))).aemeasurable h0
    have hrc : ∀ v ∈ {v : ℕ → ℝ | ∀ l, 0 ≤ v l}, ∀ s ∈ Icc 0 (T : ℝ),
        ContinuousWithinAt (gfun S i n v) (Ici s) s := by
      intro v hv s _
      have hc : Continuous fun t : ℝ => S.mu n i * t := continuous_const.mul continuous_id
      have h1 := (Shat_rc hv (S.mu n i * s)).comp hc.continuousWithinAt
        (fun t ht => Set.mem_Ici.2 (mul_le_mul_of_nonneg_left (Set.mem_Ici.1 ht)
          (S.mu_pos n i).le))
      exact (h1.sub hc.continuousWithinAt).div_const _
    have key := mod_transfer (hY1 n) hYV (hlaw n) (gfun_meas S i n) hD hrc
      (δ := δ0 / 2) (by linarith) hε
    calc _ = _ := by
          congr 1; ext ω; simp only [Set.mem_setOf_eq, hR]
      _ ≤ _ := key
      _ = _ := by
          congr 1; ext ω
          simp only [Set.mem_setOf_eq, show 2 * (δ0 / 2) = δ0 by ring]
          refine exists_congr fun s => and_congr_right fun _ => exists_congr fun t =>
            and_congr_right fun _ => and_congr_right fun _ => ?_
          rw [fin1_norm]
          simp only [Pi.sub_apply, hX n hn1]

end Aux_RankBasedSDI_l44

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_l44
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

local notation "QS" => Aux_RankBasedSDI_qlr.Shat

/-! ### Deterministic decomposition of the delayed counting function -/

theorem Shat_char {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {u : ℝ} {m : ℕ}
    (h1 : ∑ j ∈ Finset.range m, w j ≤ u) (h2 : u < ∑ j ∈ Finset.range (m + 1), w j) :
    QS w u = m := by
  have hps : potentialService w u = m := by
    refine le_antisymm (iSup₂_le fun k hk => ?_) (Aux_RankBasedSDI_qlr.ps_ge w h1)
    by_contra hc
    push Not at hc
    have hmk : m < k := by exact_mod_cast hc
    have := Aux_RankBasedSDI_qlr.psum_mono hw (Nat.succ_le_of_lt hmk)
    linarith
  simp [Aux_RankBasedSDI_qlr.Shat, hps]

theorem Shat_attain {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j) {t : ℝ} (ht : 0 ≤ t)
    (hfin : potentialService z t ≠ ⊤) :
    ∑ j ∈ Finset.range (QS z t), z j ≤ t := by
  rcases Nat.eq_zero_or_pos (QS z t) with h0 | hpos
  · rw [h0]; simpa using ht
  · by_contra hc
    push Not at hc
    have hle : potentialService z t ≤ ((QS z t - 1 : ℕ) : ℕ∞) := by
      refine iSup₂_le fun k hk => ?_
      have hk' : k < QS z t := by
        by_contra hk'
        push Not at hk'
        have := Aux_RankBasedSDI_qlr.psum_mono hz hk'
        linarith
      exact_mod_cast Nat.le_sub_one_of_lt hk'
    rw [Aux_RankBasedSDI_qlr.ps_eq z hfin] at hle
    have : QS z t ≤ QS z t - 1 := by exact_mod_cast hle
    omega

theorem Shat_decomp {z : ℕ → ℝ} (hz0 : 0 ≤ z 0) (hzp : ∀ j, 0 < z (j + 1)) {t : ℝ}
    (ht : 0 ≤ t) (hfin : potentialService z t ≠ ⊤) :
    (QS z t : ℝ) = if z 0 ≤ t then (QS (fun l => z (l + 1)) (t - z 0) : ℝ) + 1 else 0 := by
  have hz : ∀ j, 0 ≤ z j := fun j => by
    cases j with
    | zero => exact hz0
    | succ j => exact (hzp j).le
  have hw : ∀ j, 0 ≤ z (j + 1) := fun j => (hzp j).le
  split_ifs with h
  · have ha := Shat_attain hz ht hfin
    have hg := Aux_RankBasedSDI_qlr.gap_pos hfin
    obtain ⟨m, hm⟩ : ∃ m, QS z t = m + 1 := by
      rcases Nat.eq_zero_or_pos (QS z t) with h0 | hp
      · exfalso
        rw [h0] at hg
        simp at hg
        linarith
      · exact ⟨QS z t - 1, by omega⟩
    rw [hm] at ha hg
    rw [Finset.sum_range_succ'] at ha hg
    have := Shat_char hw (u := t - z 0) (m := m) (by linarith) (by linarith)
    rw [this, hm]
    push_cast
    ring
  · have hc := Shat_char hz (u := t) (m := 0) (by simpa using ht)
      (by simp; linarith [not_le.1 h])
    rw [hc]
    simp

theorem decomp_bound {z : ℕ → ℝ} (hz0 : 0 ≤ z 0) (hzp : ∀ j, 0 < z (j + 1)) {t : ℝ}
    (ht : 0 ≤ t) (hfin : potentialService z t ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    |((QS z t : ℝ) - c * t) - ((QS (fun l => z (l + 1)) (max (t - z 0) 0) : ℝ) -
      c * max (t - z 0) 0)| ≤ 1 + c * z 0 := by
  have hcz := mul_nonneg hc.le hz0
  rw [Shat_decomp hz0 hzp ht hfin]
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    have : (QS (fun l => z (l + 1)) (t - z 0) : ℝ) + 1 - c * t -
        ((QS (fun l => z (l + 1)) (t - z 0) : ℝ) - c * (t - z 0)) = 1 - c * z 0 := by ring
    rw [this, abs_le]
    constructor <;> linarith
  · have hlt : t < z 0 := not_le.1 h
    rw [max_eq_right (by linarith)]
    have h0 : QS (fun l => z (l + 1)) 0 = 0 :=
      Shat_char (fun j => (hzp j).le) (m := 0) (by simp) (by simpa using hzp 0)
    rw [h0, abs_le]
    have := mul_le_mul_of_nonneg_left hlt.le hc.le
    have := mul_nonneg hc.le ht
    constructor <;> push_cast <;> linarith

/-! ### The delayed service process -/

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The good event: positive service times and the model's service count equal to the
potential service count at all times. -/
def good (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (ω : Ω) : Prop :=
  (∀ j, 0 < S.Z n i (j + 1) ω) ∧ ∀ t : ℝ, 0 ≤ t →
    S.S n i ω t = (QS (fun j => S.Z n i j ω) t : ℝ) ∧
      potentialService (fun j => S.Z n i j ω) t ≠ ⊤

/-- The undelayed centered renewal process. -/
noncomputable def Rf (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
    S.mu n i * t) / Real.sqrt n

theorem z0_nonneg (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (ω : Ω) :
    0 ≤ S.Z n i 0 ω := by
  rcases S.initial n i ω with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
  · exact h.le

theorem good_ae (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) :
    ∀ᵐ ω ∂S.P, good S n i ω := by
  have hpos : ∀ᵐ ω ∂S.P, ∀ j, 0 < S.Z n i (j + 1) ω := by
    rw [ae_all_iff]
    intro j
    have h0 : ∀ᵐ x ∂(S.Φser i), 0 < x := by
      rw [ae_iff]
      convert phi_nonpos S i using 2
      ext x; simp
    rw [← norm_law S n i j] at h0
    filter_upwards [ae_of_ae_map
      (measurable_const.mul (S.Z_measurable n i (j + 1))).aemeasurable h0] with ω hω
    exact pos_of_mul_pos_right hω (S.mu_pos n i).le
  filter_upwards [hpos, S.service n i] with ω h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := h2 t ht
  refine ⟨?_, by rw [hk2]; exact ENat.coe_ne_top k⟩
  rw [hk1]
  simp [Aux_RankBasedSDI_qlr.Shat, hk2]

theorem err_bound (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (ω : Ω)
    (hg : good S n i ω) (t : ℝ) (ht : 0 ≤ t) :
    |Shat S n ω t i - Rf S n i ω (max (t - S.Z n i 0 ω) 0)| ≤
      (1 + S.mu n i * S.Z n i 0 ω) / Real.sqrt n := by
  have hb := decomp_bound (z := fun j => S.Z n i j ω) (z0_nonneg S n i ω) hg.1 ht
    (hg.2 t ht).2 (S.mu_pos n i)
  unfold Shat Rf
  rw [(hg.2 t ht).1, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)

/-- On the good event with a small scaled residual time, the delay error is small. -/
theorem small_err {S : LoadBalancingSequence Ω N} {n : ℕ} {i : Fin N} {ω : Ω} (hn : 1 ≤ n)
    {κ M : ℝ} (hM : S.mu n i / n ≤ M) (hκ : |Real.sqrt n * S.Z n i 0 ω| < κ) :
    S.Z n i 0 ω < κ ∧ (1 + S.mu n i * S.Z n i 0 ω) / Real.sqrt n ≤ 1 / Real.sqrt n + M * κ := by
  have hz := z0_nonneg S n i ω
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt hn'; rwa [Real.sqrt_one] at this
  have hsp : 0 < Real.sqrt n := by linarith
  rw [abs_of_nonneg (mul_nonneg hsp.le hz)] at hκ
  have hzk : S.Z n i 0 ω ≤ Real.sqrt n * S.Z n i 0 ω := le_mul_of_one_le_left hz hs1
  refine ⟨lt_of_le_of_lt hzk hκ, ?_⟩
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have heq : S.mu n i * S.Z n i 0 ω / Real.sqrt n =
      (S.mu n i / n) * (Real.sqrt n * S.Z n i 0 ω) := by
    rw [div_eq_iff hsp.ne', show S.mu n i / n * (Real.sqrt n * S.Z n i 0 ω) * Real.sqrt n =
      S.mu n i / n * S.Z n i 0 ω * (Real.sqrt n * Real.sqrt n) by ring, hsq]
    field_simp
  have hr0 : 0 ≤ S.mu n i / n := div_nonneg (S.mu_pos n i).le (by linarith)
  have hM0 : 0 ≤ M := hr0.trans hM
  rw [add_div, heq]
  have := mul_le_mul hM hκ.le (mul_nonneg hsp.le hz) hM0
  linarith

theorem ev_small (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, S.P {ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} ≤ ENNReal.ofReal η := by
  have h := tendstoInMeasure_iff_dist.1 (H.residual i) κ hκ
  have h2 := (ENNReal.tendsto_nhds_zero.1 h) (ENNReal.ofReal η) (by simpa using hη)
  filter_upwards [h2] with n hn
  simpa [Real.dist_eq] using hn

theorem service_delay (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) :
    let R (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
      (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
        S.mu n i * t) / Real.sqrt n
    (∀ t : ℝ, 0 ≤ t → TendstoInMeasure S.P (fun (n : ℕ) ω => Shat S n ω t i - R n ω t) atTop
      (fun _ => 0)) ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Shat S n ω s i - Shat S n ω t i|} ≤ ENNReal.ofReal η) := by
  haveI := S.isProbability
  intro R
  have hRdef : ∀ n ω u, R n ω u = Rf S n i ω u := fun _ _ _ => rfl
  obtain ⟨Ω0, _, P0, hP0, Wk, hW⟩ := EthierKurtz.exists_isStandardBrownian 1
  haveI := hP0
  have hBc : ∀ ω, Continuous fun t => Wk t ω 0 := fun ω =>
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (hW.2.1 ω)
  have hC := lemma_4_4_ii_service_renewal_fclt S H i (hW.2.2.1 0) hBc
  dsimp only at hC
  obtain ⟨-, hmodR⟩ := hC
  -- eventual bounds on the rates
  have hrate : ∀ᶠ n : ℕ in atTop, S.mu n i / n ≤ H.mu i + 1 :=
    (rate_ratio (H.tendsto_muHat i)).eventually (eventually_le_nhds (lt_add_one _))
  have hsq : ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt n ≤ κ := by
    intro κ hκ
    have hs : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), one_div]
    exact hs.eventually (eventually_le_nhds hκ)
  have hM1 : 0 < H.mu i + 1 := by linarith [H.mu_pos i]
  have hnull : ∀ n, S.P {ω | ¬ good S n i ω} = 0 := fun n => by
    have := good_ae S n i; rw [ae_iff] at this; exact this
  refine ⟨fun t ht => ?_, fun T ε η hε hη => ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact Eventually.of_forall fun _ => le_top
    have hη : 0 < e.toReal := ENNReal.toReal_pos he.ne' hne
    set η := e.toReal
    obtain ⟨δ, hδ, hev⟩ := hmodR ⌈t⌉₊ (ε / 2) (η / 2) (by linarith) (by linarith)
    set κ := min δ (ε / (4 * (H.mu i + 1))) with hκdef
    have hκ : 0 < κ := lt_min hδ (by positivity)
    filter_upwards [hev, hrate, hsq (ε / 4) (by linarith), ev_small S H i hκ (half_pos hη),
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have hsub : {ω | ε ≤ dist (Shat S n ω t i - R n ω t) 0} ⊆ {ω | ¬ good S n i ω} ∪
        ({ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} ∪
          {ω | ∃ s ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), ∃ u ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|}) := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω
      by_cases hg : good S n i ω
      · by_cases hk : κ ≤ |Real.sqrt n * S.Z n i 0 ω|
        · exact Or.inr (Or.inl hk)
        · right; right
          obtain ⟨hzk, herr⟩ := small_err (S := S) (i := i) (ω := ω) h5 h2 (not_le.1 hk)
          have hb := err_bound S n i ω hg t ht
          have hz := z0_nonneg S n i ω
          have hk1 : κ ≤ δ := min_le_left _ _
          have hk2 : κ ≤ ε / (4 * (H.mu i + 1)) := min_le_right _ _
          have hMk : (H.mu i + 1) * κ ≤ ε / 4 := by
            calc (H.mu i + 1) * κ ≤ (H.mu i + 1) * (ε / (4 * (H.mu i + 1))) :=
                  mul_le_mul_of_nonneg_left hk2 hM1.le
              _ = ε / 4 := by field_simp
          set t' := max (t - S.Z n i 0 ω) 0
          have ht'0 : 0 ≤ t' := le_max_right _ _
          have ht't : t' ≤ t := max_le (by linarith) ht
          have hdt : t - t' ≤ S.Z n i 0 ω := by
            have := le_max_left (t - S.Z n i 0 ω) 0; linarith
          have hT : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
          refine ⟨t', ⟨ht'0, ht't.trans hT⟩, t, ⟨ht, hT⟩, ?_, ?_⟩
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [hRdef, hRdef]
            have : |Shat S n ω t i - Rf S n i ω t| ≤
                |Shat S n ω t i - Rf S n i ω t'| + |Rf S n i ω t' - Rf S n i ω t| := by
              calc _ = |(Shat S n ω t i - Rf S n i ω t') + (Rf S n i ω t' - Rf S n i ω t)| := by
                    ring_nf
                _ ≤ _ := abs_add_le _ _
            rw [hRdef] at hω
            linarith
      · exact Or.inl hg
    calc S.P {ω | ε ≤ dist (Shat S n ω t i - R n ω t) 0}
        ≤ S.P ({ω | ¬ good S n i ω} ∪ ({ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} ∪
          {ω | ∃ s ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), ∃ u ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|})) := measure_mono hsub
      _ ≤ S.P {ω | ¬ good S n i ω} + (S.P {ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} +
          S.P {ω | ∃ s ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), ∃ u ∈ Icc (0 : ℝ) (⌈t⌉₊ : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ 0 + (ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2)) := by
          rw [hnull]; exact add_le_add le_rfl (add_le_add h4 h1)
      _ = e := by
          rw [zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves,
            ENNReal.ofReal_toReal hne]
  · obtain ⟨δ, hδ, hev⟩ := hmodR T (ε / 2) (η / 2) (by linarith) (by linarith)
    refine ⟨δ, hδ, ?_⟩
    set κ := min δ (ε / (8 * (H.mu i + 1))) with hκdef
    have hκ : 0 < κ := lt_min hδ (by positivity)
    filter_upwards [hev, hrate, hsq (ε / 8) (by linarith), ev_small S H i hκ (half_pos hη),
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have hsub : {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Shat S n ω s i - Shat S n ω t i|} ⊆ {ω | ¬ good S n i ω} ∪
        ({ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} ∪
          {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ u ∈ Icc (0 : ℝ) (T : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|}) := by
      rintro ω ⟨s, hs, t, ht, hst, hSst⟩
      by_cases hg : good S n i ω
      · by_cases hk : κ ≤ |Real.sqrt n * S.Z n i 0 ω|
        · exact Or.inr (Or.inl hk)
        · right; right
          obtain ⟨-, herr⟩ := small_err (S := S) (i := i) (ω := ω) h5 h2 (not_le.1 hk)
          have hbs := err_bound S n i ω hg s hs.1
          have hbt := err_bound S n i ω hg t ht.1
          have hk2 : κ ≤ ε / (8 * (H.mu i + 1)) := min_le_right _ _
          have hMk : (H.mu i + 1) * κ ≤ ε / 8 := by
            calc (H.mu i + 1) * κ ≤ (H.mu i + 1) * (ε / (8 * (H.mu i + 1))) :=
                  mul_le_mul_of_nonneg_left hk2 hM1.le
              _ = ε / 8 := by field_simp
          have hz := z0_nonneg S n i ω
          set s' := max (s - S.Z n i 0 ω) 0
          set t' := max (t - S.Z n i 0 ω) 0
          have hs'0 : 0 ≤ s' := le_max_right _ _
          have ht'0 : 0 ≤ t' := le_max_right _ _
          have hs's : s' ≤ s := max_le (by linarith) hs.1
          have ht't : t' ≤ t := max_le (by linarith) ht.1
          refine ⟨s', ⟨hs'0, hs's.trans hs.2⟩, t', ⟨ht'0, ht't.trans ht.2⟩, ?_, ?_⟩
          · have := abs_max_sub_max_le_abs (s - S.Z n i 0 ω) (t - S.Z n i 0 ω) 0
            rw [show s - S.Z n i 0 ω - (t - S.Z n i 0 ω) = s - t by ring] at this
            linarith
          · rw [hRdef, hRdef]
            have : |Shat S n ω s i - Shat S n ω t i| ≤
                |Shat S n ω s i - Rf S n i ω s'| + |Rf S n i ω s' - Rf S n i ω t'| +
                  |Rf S n i ω t' - Shat S n ω t i| := by
              calc _ = |(Shat S n ω s i - Rf S n i ω s') + (Rf S n i ω s' - Rf S n i ω t') +
                    (Rf S n i ω t' - Shat S n ω t i)| := by ring_nf
                _ ≤ _ := abs_add_three _ _ _
            rw [abs_sub_comm (Rf S n i ω t')] at this
            linarith
      · exact Or.inl hg
    calc _ ≤ S.P ({ω | ¬ good S n i ω} ∪ ({ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} ∪
          {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ u ∈ Icc (0 : ℝ) (T : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|})) := measure_mono hsub
      _ ≤ S.P {ω | ¬ good S n i ω} + (S.P {ω | κ ≤ |Real.sqrt n * S.Z n i 0 ω|} +
          S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ u ∈ Icc (0 : ℝ) (T : ℝ), |s - u| ≤ δ ∧
            ε / 2 ≤ |R n ω s - R n ω u|}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ 0 + (ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2)) := by
          rw [hnull]; exact add_le_add le_rfl (add_le_add h4 h1)
      _ = ENNReal.ofReal η := by
          rw [zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end Aux_RankBasedSDI_l44

open RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) :
    let R (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
      (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
        S.mu n i * t) / Real.sqrt n
    (∀ t : ℝ, 0 ≤ t → TendstoInMeasure S.P (fun (n : ℕ) ω => Shat S n ω t i - R n ω t) atTop
      (fun _ => 0)) ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Shat S n ω s i - Shat S n ω t i|} ≤ ENNReal.ofReal η) :=
  Aux_RankBasedSDI_l44.service_delay S H i
