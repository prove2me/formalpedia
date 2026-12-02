-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3_routing_compensator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:49:13.905056+00:00
-- url     : https://prove2.me/submissions/0f92cf38-a2e3-4c75-b7c5-cbeb66a2473c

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
import Theorems.hex_74.hex_a6.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_history_before_kth_arrival
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_rc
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

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)

theorem pois_sq_sum (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) ^ 2 * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2 + r) := by
  convert (pois_fact2 r).add (pois_mean r) using 1
  ext n; ring

theorem poisson_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  have hs := pois_sq_sum r
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable (fun x : ℝ => x ^ 2) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop)
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable, integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast]
    ring
  constructor
  · rw [← hX.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 hint
  · have := hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, integral_map (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable
      (by fun_prop), integral_poissonMeasure]
    rw [← hs.tsum_eq]
    congr 1; ext n; simp [smul_eq_mul]; ring


/-! ### Increments of the routed arrivals and of the compensator -/


theorem A0_int {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω => S.A0 n ω t) S.P := by
  have := S.isProbability
  obtain ⟨hsq, -⟩ := poisson_sq ((S.A0_poisson n).2.2.2.2.2 0 t le_rfl ht)
  have h0 : ∀ ω, S.A0 n ω t - S.A0 n ω 0 = S.A0 n ω t := fun ω => by
    rw [(S.A0_poisson n).1 ω, sub_zero]
  simp only [h0] at hsq
  have haesm : AEStronglyMeasurable (fun ω => S.A0 n ω t) S.P :=
    (S.A0_measurable n t).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq haesm).2 hsq).integrable one_le_two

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

theorem hist_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (t : ℝ≥0) : historySigma S n t ≤ mΩ := by
  unfold historySigma
  refine sup_le ?_ (iSup₂_le fun s _ => ?_)
  · refine Measurable.comap_le ?_
    exact measurable_pi_lambda _ fun i =>
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (S.X0m_measurable n i)).prodMk
        (S.Z_measurable n i 0)
  · refine Measurable.comap_le ?_
    have hg : Measurable (fun p : Ω × ℕ =>
        (if 1 ≤ p.2 then ((S.θ n p.2 p.1 : ℕ) + 1) else 0 : ℕ)) := by
      refine measurable_from_prod_countable_left fun k => ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, if_true]
        exact (measurable_of_countable (fun x : Fin N => (x : ℕ) + 1)).comp
          (S.θ_measurable n k)
      · simp only [hk, if_false]
        exact measurable_const
    have hθ : Measurable (fun ω => (if 1 ≤ ⌊S.A0 n ω s⌋₊ then
        ((S.θ n ⌊S.A0 n ω s⌋₊ ω : ℕ) + 1) else 0 : ℕ)) :=
      hg.comp (measurable_id.prodMk (Nat.measurable_floor.comp (S.A0_measurable n s)))
    refine Measurable.prodMk (measurable_pi_lambda _ fun i => ?_)
      ((S.A0_measurable n s).prodMk hθ)
    exact (S.E_measurable n i s).prodMk ((S.A_measurable n i s).prodMk
      ((S.D_measurable n i s).prodMk ((S.X_measurable n i s).prodMk (S.T_measurable n i s))))

/-! ### σ-algebras around the routing marks -/

def baseQ {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin N) => ((S.X0m n i ω : ℝ), S.Z n i 0 ω)) inferInstance ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (S.E n i) inferInstance) ⊔
    (⨆ i : Fin N, MeasurableSpace.comap (fun ω (k : ℕ) => S.Z n i (k + 1) ω) inferInstance) ⊔
    MeasurableSpace.comap (S.A0 n) inferInstance

def pastθ {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (j : ℕ) (_ : j + 1 < k), MeasurableSpace.comap (S.θ n (j + 1)) inferInstance

def allθ {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (k : ℕ) => S.θ n (k + 1) ω) inferInstance

theorem baseQ_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : baseQ S n ≤ mΩ := by
  unfold baseQ
  refine sup_le (sup_le (sup_le ?_ (iSup_le fun i => ?_)) (iSup_le fun i => ?_)) ?_
  · exact (measurable_pi_lambda _ fun i =>
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (S.X0m_measurable n i)).prodMk
        (S.Z_measurable n i 0)).comap_le
  · exact (measurable_pi_iff.2 fun v => S.E_measurable n i v).comap_le
  · exact (measurable_pi_lambda _ fun k => S.Z_measurable n i (k + 1)).comap_le
  · exact (measurable_pi_iff.2 fun v => S.A0_measurable n v).comap_le

theorem pastθ_le_all {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n k : ℕ) : pastθ S n k ≤ allθ S n :=
  iSup₂_le fun j _ => Measurable.comap_le (f := S.θ n (j + 1))
    ((measurable_pi_apply j).comp (comap_measurable (fun ω (k : ℕ) => S.θ n (k + 1) ω)))

theorem θk_le_all {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : MeasurableSpace.comap (S.θ n k) inferInstance ≤ allθ S n := by
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [← hk']
  exact Measurable.comap_le (f := S.θ n (k - 1 + 1))
    ((measurable_pi_apply (k - 1)).comp (comap_measurable (fun ω (k : ℕ) => S.θ n (k + 1) ω)))

theorem allθ_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : allθ S n ≤ mΩ :=
  (measurable_pi_lambda _ fun k => S.θ_measurable n (k + 1)).comap_le

theorem base_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : Indep (baseQ S n) (allθ S n) S.P := by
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
    (S := {j | j ≠ .inr (.inr (.inr ()))}) (T := {.inr (.inr (.inr ()))})
    (Set.disjoint_singleton_right.2 (fun h => h rfl))
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hOA0 ?_) ?_
  · unfold baseQ
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_iSup₂_of_le (.inr (.inl ())) (by simp) le_rfl
    · exact iSup_le fun i => le_iSup₂_of_le (.inl (.inl i)) (by simp) le_rfl
    · exact iSup_le fun i => le_iSup₂_of_le (.inl (.inr i)) (by simp) le_rfl
    · exact le_iSup₂_of_le (.inr (.inr (.inl ()))) (by simp) le_rfl
  · exact le_iSup₂_of_le (.inr (.inr (.inr ()))) rfl le_rfl

theorem pastθ_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Indep (pastθ S n k) (MeasurableSpace.comap (S.θ n k) inferInstance) S.P := by
  have hI := S.θ_iid n
  have hF := hI.indepFun_finset (Finset.range (k - 1)) {k - 1} (by simp)
    (fun j => S.θ_measurable n (j + 1))
  rw [IndepFun_iff_Indep] at hF
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hF ?_) ?_
  · refine iSup₂_le fun j hj => Measurable.comap_le (f := S.θ n (j + 1)) ?_
    exact (measurable_pi_apply (⟨j, Finset.mem_range.2 (by omega)⟩ : Finset.range (k - 1))).comp
      (comap_measurable (fun ω (i : Finset.range (k - 1)) => S.θ n (i + 1) ω))
  · have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [← hk']
    exact Measurable.comap_le (f := S.θ n (k - 1 + 1))
      ((measurable_pi_apply (⟨k - 1, Finset.mem_singleton_self _⟩ : ({k - 1} : Finset ℕ))).comp
        (comap_measurable (fun ω (i : ({k - 1} : Finset ℕ)) => S.θ n (i + 1) ω)))

theorem thetaQ_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Indep (baseQ S n ⊔ pastθ S n k) (MeasurableSpace.comap (S.θ n k) inferInstance) S.P := by
  have := S.isProbability
  exact indep_sup3 (baseQ_le S n) ((pastθ_le_all S n k).trans (allθ_le S n))
    (S.θ_measurable n k).comap_le (base_indep S n) (pastθ_le_all S n k) (θk_le_all S n hk)
    (pastθ_indep S n hk)

/-! ### Windows of arrival indices -/

theorem window_eq (c : ℕ → ℝ) {a b K : ℕ} (hK : b ≤ K) :
    ∑ k ∈ Finset.range (K + 1), (if a < k ∧ k ≤ b then c k else 0) =
      ∑ k ∈ Finset.Ioc a b, c k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

theorem window_le (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) (a b M : ℕ) :
    |∑ k ∈ Finset.range M, (if a < k ∧ k ≤ b then c k else 0)| ≤ b := by
  rw [← Finset.sum_filter]
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hc0 k)]
  calc ∑ k ∈ (Finset.range M).filter (fun k => a < k ∧ k ≤ b), c k
      ≤ ∑ k ∈ (Finset.range M).filter (fun k => a < k ∧ k ≤ b), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hc1 k
    _ = (((Finset.range M).filter (fun k => a < k ∧ k ≤ b)).card : ℝ) := by simp
    _ ≤ ((Finset.Ioc a b).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          exact Finset.mem_Ioc.2 hk.2)
    _ ≤ b := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le b a

theorem cdiff' {a : ℝ → ℝ} (hmono : MonotoneOn a (Set.Ici 0)) (G : ℕ → ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, G k - ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, G k =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, G k := by
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
    (Nat.floor_le_floor (hmono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst))]
  ring

/-- Rank of server `i` just before the `k`-th load-balancing arrival. -/
noncomputable def Rk {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (k : ℕ) (ω : Ω) : Fin N :=
  rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i

end Aux_RankBasedSDI_rc

open Aux_RankBasedSDI_rc RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[historySigma S n s] B) :
    ∫ ω in B, (S.A n i ω t - S.A n i ω s) ∂S.P =
      ∫ ω in B, ((∑ k ∈ Finset.Icc 1 ⌊S.A0 n ω t⌋₊,
          S.p (rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i)) -
        ∑ k ∈ Finset.Icc 1 ⌊S.A0 n ω s⌋₊,
          S.p (rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i)) ∂S.P := by
  classical
  have := S.isProbability
  have hBm : MeasurableSet B := hist_le S n s _ hB
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hstR : (s : ℝ) ≤ t := hst
  -- the child events
  have hchild : ∀ k r, ∃ H' : Set Ω, MeasurableSet H' ∧
      (1 ≤ k → MeasurableSet[baseQ S n ⊔ pastθ S n k] H') ∧
      {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} =ᵐ[S.P] H' := by
    intro k r
    by_cases hk : 1 ≤ k
    · obtain ⟨B', h1, h2⟩ := lemma_4_3_history_before_kth_arrival S n i hk s t hB r
      exact ⟨B', (sup_le (baseQ_le S n) ((pastθ_le_all S n k).trans (allθ_le S n))) _ h1,
        fun _ => h1, h2⟩
    · refine ⟨∅, MeasurableSet.empty, fun h => absurd h hk, ?_⟩
      have : {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; omega
      rw [this]
      exact Filter.EventuallyEq.rfl
  choose H' hH'm hH'q hH'e using hchild
  have hTm : ∀ k : ℕ, MeasurableSet {ω | k ≤ ⌊S.A0 n ω t⌋₊} := fun k =>
    (Nat.measurable_floor.comp (S.A0_measurable n t)) (MeasurableSet.of_discrete)
  have hTq : ∀ k : ℕ, MeasurableSet[baseQ S n ⊔ pastθ S n k] {ω | k ≤ ⌊S.A0 n ω t⌋₊} := by
    intro k
    have hA : MeasurableSpace.comap (S.A0 n) inferInstance ≤ baseQ S n ⊔ pastθ S n k :=
      le_sup_of_le_left (by unfold baseQ; exact le_sup_right)
    exact (Nat.measurable_floor.comp ((measurable_pi_apply (t : ℝ)).comp
      (comap_measurable (S.A0 n)))).mono hA le_rfl MeasurableSet.of_discrete
  set H'' : ℕ → Fin N → Set Ω := fun k r => H' k r ∩ {ω | k ≤ ⌊S.A0 n ω t⌋₊} with hH''
  have hH''m : ∀ k r, MeasurableSet (H'' k r) := fun k r => (hH'm k r).inter (hTm k)
  have hΘm : ∀ k (r : Fin N), MeasurableSet {ω | S.θ n k ω = r} := fun k r =>
    (S.θ_measurable n k) (measurableSet_singleton r)
  -- per-cell identity
  have hcell : ∀ k r, ∫ ω, (H'' k r ∩ {ω | S.θ n k ω = r}).indicator (fun _ => (1 : ℝ)) ω ∂S.P =
      ∫ ω, (H'' k r).indicator (fun _ => S.p r) ω ∂S.P := by
    intro k r
    rw [integral_indicator_const _ ((hH''m k r).inter (hΘm k r)),
      integral_indicator_const _ (hH''m k r), smul_eq_mul, smul_eq_mul, mul_one]
    by_cases hk : 1 ≤ k
    · have hind := (Indep_iff _ _ S.P).1 (thetaQ_indep S n hk) (H'' k r) {ω | S.θ n k ω = r}
        ((hH'q k r hk).inter (hTq k)) ⟨{r}, MeasurableSet.of_discrete, rfl⟩
      have hlaw : S.P {ω | S.θ n k ω = r} = ENNReal.ofReal (S.p r) := by
        have := S.θ_law n (k - 1) r
        rwa [Nat.sub_add_cancel hk] at this
      rw [measureReal_def, measureReal_def, hind, hlaw, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (S.p_nonneg r)]
    · have hnull : S.P (H' k r) = 0 := by
        rw [← measure_congr (hH'e k r)]
        have : {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; omega
        rw [this, measure_empty]
      have h1 : S.P (H'' k r) = 0 := measure_mono_null Set.inter_subset_left hnull
      have h2 : S.P (H'' k r ∩ {ω | S.θ n k ω = r}) = 0 :=
        measure_mono_null Set.inter_subset_left h1
      rw [measureReal_def, measureReal_def, h1, h2]; simp
  set Fh : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ Finset.range (K + 1), ∑ r : Fin N,
    (H'' k r ∩ {ω | S.θ n k ω = r}).indicator (fun _ => (1 : ℝ)) ω with hFh
  set Gh : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ Finset.range (K + 1), ∑ r : Fin N,
    (H'' k r).indicator (fun _ => S.p r) ω with hGh
  have hFint : ∀ k r, Integrable
      (fun ω => (H'' k r ∩ {ω | S.θ n k ω = r}).indicator (fun _ => (1 : ℝ)) ω) S.P :=
    fun k r => (integrable_const _).indicator ((hH''m k r).inter (hΘm k r))
  have hGint : ∀ k r, Integrable (fun ω => (H'' k r).indicator (fun _ => S.p r) ω) S.P :=
    fun k r => (integrable_const _).indicator (hH''m k r)
  have hFG : ∀ K, ∫ ω, Fh K ω ∂S.P = ∫ ω, Gh K ω ∂S.P := by
    intro K
    simp only [hFh, hGh]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ => hFint k r),
      integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ => hGint k r)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun r _ => hFint k r), integral_finsetSum _ (fun r _ => hGint k r)]
    exact Finset.sum_congr rfl fun r _ => hcell k r
  -- good points
  have hgood : ∀ᵐ ω ∂S.P, ∀ k r, (ω ∈ {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} ↔
      ω ∈ H' k r) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro r
    exact (hH'e k r).mem_iff
  have hmono : ∀ ω, MonotoneOn (S.A0 n ω) (Set.Ici 0) := (S.A0_poisson n).2.2.1
  have hA0nn : ∀ ω, 0 ≤ S.A0 n ω t := fun ω => by
    have := hmono ω (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hs0.trans hstR)) (hs0.trans hstR)
    rwa [(S.A0_poisson n).1 ω] at this
  -- pointwise forms
  have hFform : ∀ ω, (∀ k r, (ω ∈ {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} ↔
      ω ∈ H' k r)) → ∀ K, Fh K ω = ∑ k ∈ Finset.range (K + 1),
        (if ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ then
          (if ω ∈ B then (if Rk S n i k ω = S.θ n k ω then (1 : ℝ) else 0) else 0) else 0) := by
    intro ω hω K
    refine Finset.sum_congr rfl fun k _ => ?_
    have key : ∀ r : Fin N, (H'' k r ∩ {ω | S.θ n k ω = r}).indicator (fun _ => (1 : ℝ)) ω =
        if S.θ n k ω = r then (if ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ then
          (if ω ∈ B then (if Rk S n i k ω = S.θ n k ω then (1 : ℝ) else 0) else 0) else 0)
        else 0 := by
      intro r
      have h := hω k r
      simp only [Set.mem_setOf_eq] at h
      simp only [hH'', Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq, ← h]
      by_cases hθ : S.θ n k ω = r <;> by_cases hR : Rk S n i k ω = r <;>
        by_cases hB : ω ∈ B <;> by_cases ha : ⌊S.A0 n ω s⌋₊ < k <;>
        by_cases hb : k ≤ ⌊S.A0 n ω t⌋₊ <;> simp [hθ, hR, hB, ha, hb]
    simp_rw [key]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hGform : ∀ ω, (∀ k r, (ω ∈ {ω | ω ∈ B ∧ ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ ∧ Rk S n i k ω = r} ↔
      ω ∈ H' k r)) → ∀ K, Gh K ω = ∑ k ∈ Finset.range (K + 1),
        (if ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ then
          (if ω ∈ B then S.p (Rk S n i k ω) else 0) else 0) := by
    intro ω hω K
    refine Finset.sum_congr rfl fun k _ => ?_
    have key : ∀ r : Fin N, (H'' k r).indicator (fun _ => S.p r) ω =
        if Rk S n i k ω = r then (if ⌊S.A0 n ω s⌋₊ < k ∧ k ≤ ⌊S.A0 n ω t⌋₊ then
          (if ω ∈ B then S.p (Rk S n i k ω) else 0) else 0) else 0 := by
      intro r
      have h := hω k r
      simp only [Set.mem_setOf_eq] at h
      simp only [hH'', Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq, ← h]
      by_cases hR : Rk S n i k ω = r <;>
        by_cases hB : ω ∈ B <;> by_cases ha : ⌊S.A0 n ω s⌋₊ < k <;>
        by_cases hb : k ≤ ⌊S.A0 n ω t⌋₊ <;> simp [hR, hB, ha, hb]
    simp_rw [key]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hbound : ∀ ω, (⌊S.A0 n ω t⌋₊ : ℝ) ≤ |S.A0 n ω t| :=
    fun ω => (Nat.floor_le (hA0nn ω)).trans (le_abs_self _)
  have hlimF := tendsto_integral_of_dominated_convergence (μ := S.P) (F := Fh)
    (f := fun ω => B.indicator (fun ω => S.A n i ω t - S.A n i ω s) ω)
    (fun ω => |S.A0 n ω t|)
    (fun K => (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun r _ =>
      measurable_const.indicator ((hH''m k r).inter (hΘm k r))).aestronglyMeasurable)
    (A0_int S n (hs0.trans hstR)).abs
    (fun K => hgood.mono fun ω hω => by
      rw [hFform ω hω K, Real.norm_eq_abs]
      refine (window_le _ (fun k => ?_) (fun k => ?_) _ _ _).trans (hbound ω)
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num)
    ((hgood.and (S.routing n i)).mono fun ω ⟨hω, hr⟩ => by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊S.A0 n ω t⌋₊) fun K hK => ?_
      rw [hFform ω hω K, window_eq _ hK, Set.indicator_apply]
      split_ifs with hωB
      · rw [hr t (hs0.trans hstR), hr s hs0]
        unfold routedCount
        rw [cdiff' (hmono ω) _ hs0 hstR]
        simp only [Rk, hωB, if_true]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i =
            S.θ n k ω
        · simp [h]
        · simp [h]
      · simp)
  have hlimG := tendsto_integral_of_dominated_convergence (μ := S.P) (F := Gh)
    (f := fun ω => B.indicator (fun ω => (∑ k ∈ Finset.Icc 1 ⌊S.A0 n ω t⌋₊,
          S.p (rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i)) -
        ∑ k ∈ Finset.Icc 1 ⌊S.A0 n ω s⌋₊,
          S.p (rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i)) ω)
    (fun ω => |S.A0 n ω t|)
    (fun K => (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun r _ =>
      measurable_const.indicator (hH''m k r)).aestronglyMeasurable)
    (A0_int S n (hs0.trans hstR)).abs
    (fun K => hgood.mono fun ω hω => by
      rw [hGform ω hω K, Real.norm_eq_abs]
      refine (window_le _ (fun k => ?_) (fun k => ?_) _ _ _).trans (hbound ω)
      · split_ifs
        · exact S.p_nonneg _
        · exact le_rfl
      · split_ifs
        · rw [← S.p_sum]
          exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ _)
        · norm_num)
    (hgood.mono fun ω hω => by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊S.A0 n ω t⌋₊) fun K hK => ?_
      rw [hGform ω hω K, window_eq _ hK, Set.indicator_apply]
      split_ifs with hωB
      · rw [cdiff' (hmono ω) _ hs0 hstR]
        simp only [Rk, hωB, if_true]
      · simp)
  rw [← integral_indicator hBm, ← integral_indicator hBm]
  exact tendsto_nhds_unique hlimF (hlimG.congr fun K => (hFG K).symm)
