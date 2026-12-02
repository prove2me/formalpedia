-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3_poisson_martingale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:17:56.260686+00:00
-- url     : https://prove2.me/submissions/2924e2a0-2012-4e65-a32b-96f5fa5c65b5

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
import Theorems.hex_4c.hex_43.Thm_RankBasedSDI_LoadBalancing_history_recovery
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_pm
open RankBasedSDI.LoadBalancing
variable {N : ℕ}
theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem poisson_mean_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    ∫ ω, X ω ∂P = r := by
  have hs := pois_mean r
  simp only [poissonMeasure_real_singleton] at hs
  have := hX.integral_comp (f := fun x : ℝ => x) (by fun_prop)
  simp only [Function.comp_def] at this
  rw [this, integral_map (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable
    (by fun_prop), integral_poissonMeasure]
  refine Eq.trans (tsum_congr fun n => ?_) hs.tsum_eq
  simp [smul_eq_mul]; ring

/-- If `m₁ ⟂ m₄`, `m₂ ⟂ m₃` and `m₂, m₃ ⊆ m₄`, then `m₁ ∨ m₂ ⟂ m₃`. -/
theorem indep_sup3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m1 m2 m3 m4 : MeasurableSpace Ω} (h1le : m1 ≤ mΩ) (h2le : m2 ≤ mΩ) (h3le : m3 ≤ mΩ)
    (h14 : Indep m1 m4 μ) (h24 : m2 ≤ m4) (h34 : m3 ≤ m4) (h23 : Indep m2 m3 μ) :
    Indep (m1 ⊔ m2) m3 μ := by
  set p1 : Set (Set Ω) := {u | ∃ a b, MeasurableSet[m1] a ∧ MeasurableSet[m2] b ∧ u = a ∩ b}
    with hp1d
  have hp1 : IsPiSystem p1 := by
    rintro u ⟨a, b, ha, hb, rfl⟩ v ⟨a', b', ha', hb', rfl⟩ _
    exact ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', by
      ext x; simp only [Set.mem_inter_iff]; tauto⟩
  have hgen : m1 ⊔ m2 = MeasurableSpace.generateFrom p1 := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro a ha
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · intro b hb
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, b, MeasurableSet.univ, hb, (Set.univ_inter b).symm⟩
    · rintro u ⟨a, b, ha, hb, rfl⟩
      exact ((le_sup_left : m1 ≤ m1 ⊔ m2) a ha).inter ((le_sup_right : m2 ≤ m1 ⊔ m2) b hb)
  refine IndepSets.indep (sup_le h1le h2le) h3le hp1
    (@MeasurableSpace.isPiSystem_measurableSet Ω m3) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω m3).symm ?_
  rw [IndepSets_iff]
  rintro u c ⟨a, b, ha, hb, rfl⟩ hc
  have hI := (Indep_iff _ _ μ).1 h14
  have hJ := (Indep_iff _ _ μ).1 h23
  rw [Set.inter_assoc, hI a (b ∩ c) ha ((h24 _ hb).inter (h34 _ hc)), hJ b c hb hc,
    hI a b ha (h24 _ hb), mul_assoc]

/-- The past of a Poisson process up to `s` is independent of its increment over `[s, t]`. -/
theorem past_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {rate : ℝ≥0} {a : Ω → ℝ → ℝ} (ha : IsPoissonProcess P rate a)
    (hm : ∀ t : ℝ, Measurable fun ω => a ω t) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (⨆ (v : ℝ≥0) (_ : v ≤ s), MeasurableSpace.comap (fun ω => a ω v) inferInstance)
      (MeasurableSpace.comap (fun ω => a ω t - a ω s) inferInstance) P := by
  obtain ⟨h0, -, -, hrc, hinc, -⟩ := ha
  set Mn : ℕ → MeasurableSpace Ω := fun n => ⨆ k : Fin (2 ^ n + 1),
    MeasurableSpace.comap (fun ω => a ω ((s : ℝ) * (k : ℕ) / 2 ^ n)) inferInstance with hMn
  have hMle : ∀ n, Mn n ≤ mΩ := fun n => iSup_le fun k => (hm _).comap_le
  have hΔle : MeasurableSpace.comap (fun ω => a ω t - a ω s) inferInstance ≤ mΩ :=
    ((hm t).sub (hm s)).comap_le
  have hA : ∀ n, Indep (Mn n) (MeasurableSpace.comap (fun ω => a ω t - a ω s) inferInstance) P := by
    intro n
    set τ : ℕ → ℝ≥0 := fun j => if j ≤ 2 ^ n then s * (j : ℝ≥0) / 2 ^ n else t with hτ
    have hτc : ∀ j, j ≤ 2 ^ n → ((τ j : ℝ≥0) : ℝ) = (s : ℝ) * j / 2 ^ n := fun j hj => by
      simp [hτ, hj]
    have hpow : (0 : ℝ≥0) < 2 ^ n := by positivity
    have hτmono : Monotone τ := by
      intro j j' hjj'
      simp only [hτ]
      split_ifs with h1 h2 h2
      · have : (j : ℝ≥0) ≤ j' := by exact_mod_cast hjj'
        gcongr
      · refine le_trans ?_ hst
        rw [div_le_iff₀ hpow]
        have : (j : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast h1
        calc s * (j : ℝ≥0) ≤ s * 2 ^ n := by gcongr
          _ = s * 2 ^ n := rfl
      · omega
      · exact le_rfl
    have hI := hinc.nat hτmono
    set D : ℕ → Ω → ℝ := fun i ω => a ω (τ (i + 1)) - a ω (τ i) with hD
    have hDm : ∀ i, Measurable (D i) := fun i => (hm _).sub (hm _)
    have hF := hI.indepFun_finset (Finset.range (2 ^ n)) {2 ^ n} (by simp) hDm
    rw [IndepFun_iff_Indep] at hF
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hF ?_) ?_
    · refine iSup_le fun k => Measurable.comap_le ?_
      have hk : (k : ℕ) ≤ 2 ^ n := Nat.lt_succ_iff.1 k.2
      have heq : (fun ω => a ω ((s : ℝ) * (k : ℕ) / 2 ^ n)) = fun ω =>
          ∑ i : Finset.range (2 ^ n), if (i : ℕ) < k then D i ω else 0 := by
        funext ω
        rw [Finset.sum_coe_sort (Finset.range (2 ^ n)) (fun i => if i < (k : ℕ) then D i ω else 0),
          ← Finset.sum_filter]
        have hfil : (Finset.range (2 ^ n)).filter (· < (k : ℕ)) = Finset.range k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfil, Finset.sum_range_sub (fun j => a ω (τ j)), hτc k hk, hτc 0 (Nat.zero_le _)]
        simp [h0 ω]
      rw [heq]
      have hG : Measurable (fun f : Finset.range (2 ^ n) → ℝ =>
          ∑ i : Finset.range (2 ^ n), if (i : ℕ) < k then f i else 0) := by
        refine Finset.measurable_sum _ fun i _ => ?_
        split_ifs
        · exact measurable_pi_apply i
        · exact measurable_const
      exact hG.comp (comap_measurable (fun ω (i : Finset.range (2 ^ n)) => D i ω))
    · refine Measurable.comap_le ?_
      have heq : (fun ω => a ω t - a ω s) = fun ω =>
          (fun ω (i : ({2 ^ n} : Finset ℕ)) => D i ω) ω ⟨2 ^ n, Finset.mem_singleton_self _⟩ := by
        funext ω
        simp only [hD]
        have h1 : τ (2 ^ n + 1) = t := by simp [hτ]
        have h2 : ((τ (2 ^ n) : ℝ≥0) : ℝ) = s := by
          rw [hτc _ le_rfl]; push_cast; field_simp
        rw [h1, h2]
      rw [heq]
      exact (measurable_pi_apply (⟨2 ^ n, Finset.mem_singleton_self _⟩ : ({2 ^ n} : Finset ℕ))).comp
        (comap_measurable (fun ω (i : ({2 ^ n} : Finset ℕ)) => D i ω))
  have hmono : Monotone Mn := by
    refine monotone_nat_of_le_succ fun n => iSup_le fun k => ?_
    have hk : (k : ℕ) ≤ 2 ^ n := Nat.lt_succ_iff.1 k.2
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    refine le_iSup_of_le (⟨2 * (k : ℕ), by omega⟩ : Fin (2 ^ (n + 1) + 1)) (le_of_eq ?_)
    congr 1
    funext ω
    congr 1
    push_cast
    field_simp
    ring
  have hC : (⨆ (v : ℝ≥0) (_ : v ≤ s), MeasurableSpace.comap (fun ω => a ω v) inferInstance) ≤
      ⨆ n, Mn n := by
    refine iSup₂_le fun v hv => Measurable.comap_le ?_
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with hs0 | hs0
    · have hv0 : v = 0 := le_antisymm (by rw [← hs0] at hv; exact hv) zero_le
      simp only [hv0, NNReal.coe_zero, h0]
      exact measurable_const
    · have hsR : (0 : ℝ) < s := hs0
      have hvs : (v : ℝ) ≤ s := hv
      set kn : ℕ → ℕ := fun n => ⌈(v : ℝ) * 2 ^ n / s⌉₊ with hkn
      have hk : ∀ n, kn n ≤ 2 ^ n := fun n => by
        refine Nat.ceil_le.2 ?_
        rw [div_le_iff₀ hsR]; push_cast
        have : (0 : ℝ) ≤ 2 ^ n := by positivity
        nlinarith
      set u : ℕ → ℝ := fun n => (s : ℝ) * (kn n : ℕ) / 2 ^ n with hu
      have hmeas : ∀ n, Measurable[⨆ n, Mn n] (fun ω => a ω (u n)) := fun n =>
        (comap_measurable (fun ω => a ω ((s : ℝ) * ((⟨kn n, Nat.lt_succ_iff.2 (hk n)⟩ :
          Fin (2 ^ n + 1)) : ℕ) / 2 ^ n))).mono
          (le_trans (le_iSup_of_le (⟨kn n, Nat.lt_succ_iff.2 (hk n)⟩ : Fin (2 ^ n + 1)) le_rfl)
            (le_iSup Mn n)) le_rfl
      have hub : ∀ n, (v : ℝ) ≤ u n ∧ u n ≤ v + s / 2 ^ n := fun n => by
        have hp : (0 : ℝ) < 2 ^ n := by positivity
        have h1 := Nat.le_ceil ((v : ℝ) * 2 ^ n / s)
        have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (v : ℝ) * 2 ^ n / s by positivity)
        have e1 : (v : ℝ) * 2 ^ n / s * s / 2 ^ n = v := by field_simp
        simp only [hu, hkn]
        constructor
        · rw [le_div_iff₀ hp]
          calc (v : ℝ) * 2 ^ n = (v : ℝ) * 2 ^ n / s * s := by field_simp
            _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hsR.le
        · rw [div_le_iff₀ hp]
          have : (s : ℝ) * ⌈(v : ℝ) * 2 ^ n / s⌉₊ ≤ s * ((v : ℝ) * 2 ^ n / s + 1) :=
            mul_le_mul_of_nonneg_left h2.le hsR.le
          have e2 : (s : ℝ) * ((v : ℝ) * 2 ^ n / s + 1) = v * 2 ^ n + s := by field_simp
          rw [e2] at this
          have e3 : ((v : ℝ) + s / 2 ^ n) * 2 ^ n = v * 2 ^ n + s := by field_simp
          rw [e3]; exact this
      have hdec : Tendsto (fun n : ℕ => (s : ℝ) / 2 ^ n) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (s : ℝ)
        simpa [div_eq_mul_inv] using this
      have hut : Tendsto u atTop (𝓝[≥] (v : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hub n).1⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n => (hub n).1) (fun n => (hub n).2)
        simpa using (tendsto_const_nhds (x := (v : ℝ))).add hdec
      refine @measurable_of_tendsto_metrizable Ω ℝ (⨆ n, Mn n) _ _ _ _ _ _ hmeas (tendsto_pi_nhds.2 fun ω => ?_)
      exact (hrc ω v v.2).tendsto.comp hut
  exact indep_of_indep_of_le_left (indep_iSup_of_monotone hA hMle hΔle hmono) hC

def primO {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    MeasurableSpace.comap (fun ω (k : ℕ) => S.θ n (k + 1) ω) inferInstance

def pastA {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (s : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ (v : ℝ≥0) (_ : v ≤ s), MeasurableSpace.comap (fun ω => S.A0 n ω v) inferInstance

theorem final_step {Ω : Type*} (O Past : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : Ω → ℝ} (hΔm : Measurable Δ)
    (hOle : O ≤ mΩ) (hPle : Past ≤ mΩ)
    (hmain : Indep (O ⊔ Past) (MeasurableSpace.comap Δ inferInstance) P)
    {B B' : Set Ω} (hB' : MeasurableSet[O ⊔ Past] B') (hBB' : B =ᵐ[P] B') {c : ℝ}
    (hmean : ∫ ω, Δ ω ∂P = c) :
    ∫ ω in B, Δ ω ∂P = c * P.real B := by
  have hB'm : MeasurableSet B' := (sup_le hOle hPle) _ hB'
  have hfun : B'.indicator Δ = B'.indicator (1 : Ω → ℝ) * Δ := by
    funext ω; by_cases h : ω ∈ B' <;> simp [h]
  have hIF : (B'.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] Δ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left hmain ?_
    exact (Measurable.indicator (m := O ⊔ Past) (f := (1 : Ω → ℝ)) measurable_const hB').comap_le
  rw [setIntegral_congr_set hBB', measureReal_congr hBB', ← integral_indicator hB'm, hfun,
    hIF.integral_mul_eq_mul_integral (measurable_const.indicator hB'm).aestronglyMeasurable
    hΔm.aestronglyMeasurable, integral_indicator_one hB'm, hmean]
  ring

theorem primO_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : Indep (primO S n) (MeasurableSpace.comap (S.A0 n) inferInstance) S.P := by
  have hEm : ∀ i, Measurable (S.E n i) := fun i =>
    measurable_pi_iff.2 fun v => S.E_measurable n i v
  have hA0m : Measurable (S.A0 n) := measurable_pi_iff.2 fun v => S.A0_measurable n v
  have hinit : Measurable (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) :=
    measurable_pi_lambda _ fun i =>
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (S.X0m_measurable n i)).prodMk
        (S.Z_measurable n i 0)
  have hZm : ∀ i, Measurable (fun ω (k : ℕ) => S.Z n i (k + 1) ω) := fun i =>
    measurable_pi_lambda _ fun k => S.Z_measurable n i (k + 1)
  have hθm : Measurable (fun ω (k : ℕ) => S.θ n (k + 1) ω) :=
    measurable_pi_lambda _ fun k => S.θ_measurable n (k + 1)
  have hind := S.indep n
  have hle : ∀ j : (Fin N ⊕ Fin N) ⊕ (Unit ⊕ Unit ⊕ Unit), (match j with
      | .inl (.inl i) => MeasurableSpace.comap (S.E n i) inferInstance
      | .inl (.inr i) => MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance
      | .inr (.inl _) =>
          MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance
      | .inr (.inr (.inl _)) => MeasurableSpace.comap (S.A0 n) inferInstance
      | .inr (.inr (.inr _)) =>
          MeasurableSpace.comap (fun ω (k : ℕ) => S.θ n (k + 1) ω) inferInstance) ≤ mΩ := by
    rintro ((i | i) | (u | u | u))
    · exact (hEm i).comap_le
    · exact (hZm i).comap_le
    · exact hinit.comap_le
    · exact hA0m.comap_le
    · exact hθm.comap_le
  have hOA0 := indep_iSup_of_disjoint hle hind
    (S := {j | j ≠ .inr (.inr (.inl ()))}) (T := {.inr (.inr (.inl ()))})
    (Set.disjoint_singleton_right.2 (fun h => h rfl))
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hOA0 ?_) ?_
  · unfold primO
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_iSup₂_of_le (.inr (.inl ())) (by simp) le_rfl
    · exact iSup_le fun i => le_iSup₂_of_le (.inl (.inl i)) (by simp) le_rfl
    · exact iSup_le fun i => le_iSup₂_of_le (.inl (.inr i)) (by simp) le_rfl
    · exact le_iSup₂_of_le (.inr (.inr (.inr ()))) (by simp) le_rfl
  · exact le_iSup₂_of_le (.inr (.inr (.inl ()))) rfl le_rfl

theorem primO_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : primO S n ≤ mΩ := by
  unfold primO
  refine sup_le (sup_le (sup_le ?_ (iSup_le fun i => ?_)) (iSup_le fun i => ?_)) ?_
  · exact (measurable_pi_lambda _ fun i =>
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (S.X0m_measurable n i)).prodMk
        (S.Z_measurable n i 0)).comap_le
  · exact (measurable_pi_iff.2 fun v => S.E_measurable n i v).comap_le
  · exact (measurable_pi_lambda _ fun k => S.Z_measurable n i (k + 1)).comap_le
  · exact (measurable_pi_lambda _ fun k => S.θ_measurable n (k + 1)).comap_le

theorem pastA_le_A {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) (s : ℝ≥0) : pastA S n s ≤ MeasurableSpace.comap (S.A0 n) inferInstance :=
  iSup₂_le fun v _ => ((measurable_pi_apply (v : ℝ)).comp (comap_measurable (S.A0 n))).comap_le

theorem delta_le_A {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) (s t : ℝ≥0) : MeasurableSpace.comap (fun ω => S.A0 n ω t - S.A0 n ω s) inferInstance ≤
      MeasurableSpace.comap (S.A0 n) inferInstance :=
  (((measurable_pi_apply (t : ℝ)).comp (comap_measurable (S.A0 n))).sub
      ((measurable_pi_apply (s : ℝ)).comp (comap_measurable (S.A0 n)))).comap_le

end Aux_RankBasedSDI_pm

open Aux_RankBasedSDI_pm RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[historySigma S n s] B) :
    ∫ ω in B, (S.A0 n ω t - S.A0 n ω s) ∂S.P =
      (S.lam0 n : ℝ) * ((t : ℝ) - s) * S.P.real B := by
  have := S.isProbability
  have := S.isProbability
  obtain ⟨B', hB', hBB'⟩ := history_recovery S n s hB
  have hA0m : Measurable (S.A0 n) := measurable_pi_iff.2 fun v => S.A0_measurable n v
  have hΔm : Measurable (fun ω => S.A0 n ω t - S.A0 n ω s) :=
    (S.A0_measurable n t).sub (S.A0_measurable n s)
  have hmain := indep_sup3 (primO_le S n) ((pastA_le_A S n s).trans hA0m.comap_le)
    hΔm.comap_le (primO_indep S n) (pastA_le_A S n s) (delta_le_A S n s t)
    (past_indep (S.A0_poisson n) (S.A0_measurable n) hst)
  refine final_step (primO S n) (pastA S n s) hΔm (primO_le S n)
    ((pastA_le_A S n s).trans hA0m.comap_le) hmain hB' hBB' ?_
  rw [poisson_mean_int ((S.A0_poisson n).2.2.2.2.2 s t s.2 hst),
    NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
