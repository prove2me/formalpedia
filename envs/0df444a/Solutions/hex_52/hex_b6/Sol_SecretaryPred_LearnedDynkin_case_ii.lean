-- Prove2me | solution 1 for SecretaryPred.LearnedDynkin.case_ii
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-10-26T07:06:49.802331+00:00
-- url     : https://prove2.me/submissions/de6d1683-89ad-4218-ba54-0d389f7b7912

import Definitions.hex_77.hex_f8.Def_SecretaryPred_LearnedDynkin_Setting
import Init
import Mathlib


section
set_option autoImplicit false
namespace Queelius.SecretaryPred.Numerics
open MeasureTheory
open scoped BigOperators

noncomputable def altSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (m.choose k:ℝ)*(-1:ℝ)^(k-1)*(1-t^k)/(k:ℝ)

noncomputable def positiveSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (1-t)^(j+1)/(j+1:ℕ)

theorem sum_Icc_shift (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem binomial_integrand (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ∑ j ∈ Finset.range m, (m.choose (j+1):ℝ)*(-x)^j =
      ∑ j ∈ Finset.range m, (1-x)^j := by
  have hb := add_pow (-x) (1:ℝ) m
  rw [Finset.sum_range_succ'] at hb
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hb
  have hs : (∑ j ∈ Finset.range m, (m.choose (j+1):ℝ)*(-x)^j)*(-x) =
      ∑ j ∈ Finset.range m, (-x)^(j+1)*(m.choose (j+1):ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  have hg := geom_sum_mul_neg (1-x) m
  have hm : (∑ j ∈ Finset.range m, (m.choose (j+1):ℝ)*(-x)^j)*x =
      (∑ j ∈ Finset.range m, (1-x)^j)*x := by
    have hp : (-x+1)^m=(1-x)^m := by congr 1; ring
    rw [hp] at hb
    nlinarith
  exact mul_right_cancel₀ hx hm

theorem altSum_eq_positiveSum (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    altSum m t = positiveSum m t := by
  have hleft : (∫ x in t..1, ∑ j ∈ Finset.range m, (m.choose (j+1):ℝ)*(-x)^j) = altSum m t := by
    rw [intervalIntegral.integral_finsetSum (f := fun j (x : ℝ) => (m.choose (j+1):ℝ)*(-x)^j) (fun j _ =>
      (by fun_prop : Continuous (fun x : ℝ => (m.choose (j+1):ℝ)*(-x)^j)).intervalIntegrable _ _)]
    rw [altSum, sum_Icc_shift]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (fun x : ℝ => (m.choose (j+1):ℝ)*(-x)^j) =
        (fun x => ((m.choose (j+1):ℝ)*(-1:ℝ)^j)*x^j) by funext x; rw [neg_pow]; ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp only [one_pow,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have hright : (∫ x in t..1, ∑ j ∈ Finset.range m, (1-x)^j) = positiveSum m t := by
    rw [intervalIntegral.integral_finsetSum (f := fun j (x : ℝ) => (1-x)^j) (fun j _ =>
      (by fun_prop : Continuous (fun x : ℝ => (1-x)^j)).intervalIntegrable _ _)]
    unfold positiveSum
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^j) 1,integral_pow]
    simp
  rw [← hleft,← hright]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le ht1] at hx
  exact binomial_integrand m x (ne_of_gt (ht0.trans_le hx.1))

theorem positiveSum_nonneg (m : ℕ) (t : ℝ) (ht : t ≤ 1) : 0 ≤ positiveSum m t := by
  apply Finset.sum_nonneg
  intro j hj
  positivity

theorem positiveSum_mono (t : ℝ) (ht : t ≤ 1) : Monotone (fun m => positiveSum m t) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun j _ _ => by positivity)

theorem altSum_nonneg (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ altSum m t := by rw [altSum_eq_positiveSum m t ht0 ht1]; exact positiveSum_nonneg m t ht1

theorem altSum_mono (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : Monotone (fun m => altSum m t) := by
  simpa only [altSum_eq_positiveSum _ t ht0 ht1] using positiveSum_mono t ht1

end Queelius.SecretaryPred.Numerics

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory

 theorem no_deviates {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (i : Fin n) : ¬ Deviates theta v vhat i := by
  have hn : i ∉ Mset theta v vhat := by rw [hM]; simp
  simpa [Mset] using hn

 theorem no_secretary {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (t : Fin n → ℝ) (i : Fin n) :
    ¬ SecretaryAt theta v vhat t i := by
  rintro ⟨j,_,hj⟩
  exact no_deviates hM j hj

 theorem stops_iff {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (tau : ℝ) (ihat : Fin n) (t : Fin n → ℝ) (i : Fin n) :
    Stops theta tau v vhat ihat t i ↔ i=ihat := by
  simp [Stops,no_secretary hM]

 theorem hired_iff {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (tau : ℝ) (ihat : Fin n) (t : Fin n → ℝ) (i : Fin n) :
    Hired theta tau v vhat ihat t i ↔ i=ihat := by
  simp only [Hired,stops_iff hM]
  constructor
  · exact And.left
  · intro h
    subst i
    refine ⟨rfl,?_⟩
    intro j hj he
    subst j
    exact lt_irrefl _ hj

 theorem value_eq {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (tau : ℝ) (ihat : Fin n) (t : Fin n → ℝ) :
    algValue theta tau v vhat ihat t = v ihat := by
  classical
  simp [algValue,hired_iff hM]

 theorem arrival_probability (n : ℕ) : IsProbabilityMeasure (arrivalLaw n) := by
  constructor
  simp [arrivalLaw,Measure.restrict_apply,Real.volume_Icc_pi]

 theorem expected_eq {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ}
    (hM : Mset theta v vhat = ∅) (tau : ℝ) (ihat : Fin n) :
    expectedValue theta tau v vhat ihat = v ihat := by
  letI := arrival_probability n
  simp [expectedValue,value_eq hM]

 theorem consistency {n : ℕ} (v vhat : Fin n → ℝ) (ihat : Fin n)
    (hihat : ∀ j,vhat j≤vhat ihat) (eps : ℝ) (heps : 0≤eps)
    (herr : ∀ i,|v i-vhat i|≤eps*v i) (j : Fin n) :
    (1-eps)/(1+eps)*v j ≤ v ihat := by
  have hl := (abs_le.mp (herr j)).2
  have hr := (abs_le.mp (herr ihat)).1
  have hpred := hihat j
  have hden : 0 < 1+eps := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hden]
  nlinarith
end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory

def classicalSuccess {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (t : Fin n → ℝ) : Prop :=
  tau < t istar ∧ ∀ j, tau < t j → t j < t istar → ¬ BestSoFar v t j

theorem beats_asymm {n : ℕ} {v : Fin n → ℝ} {i j : Fin n}
    (h : Beats v i j) : ¬ Beats v j i := by
  rintro h'
  rcases h with h | ⟨he,h⟩ <;> rcases h' with h' | ⟨he',h'⟩
  · exact lt_asymm h h'
  · simpa [he'] using h
  · simpa [he] using h'
  · exact lt_asymm h h'

theorem best_star {n : ℕ} {v : Fin n → ℝ} {istar : Fin n}
    (hs : ∀ j, j≠istar → Beats v istar j) (t : Fin n → ℝ) : BestSoFar v t istar := by
  intro j hj
  apply hs j
  intro h
  subst j
  exact lt_irrefl _ hj

theorem secretary_star {n : ℕ} {theta : ℝ} {v vhat : Fin n → ℝ} {istar : Fin n}
    (hd : Deviates theta v vhat istar) (t : Fin n → ℝ) : SecretaryAt theta v vhat t istar :=
  ⟨istar,le_rfl,hd⟩

theorem star_stops_iff {n : ℕ} {theta tau : ℝ} {v vhat : Fin n → ℝ} {ihat istar : Fin n}
    (hs : ∀ j, j≠istar → Beats v istar j) (hd : Deviates theta v vhat istar)
    (t : Fin n → ℝ) : Stops theta tau v vhat ihat t istar ↔ tau < t istar := by
  simp [Stops,secretary_star hd t,best_star hs t]

theorem classical_implies_hired {n : ℕ} {theta tau : ℝ} {v vhat : Fin n → ℝ}
    {istar : Fin n} (hs : ∀ j,j≠istar → Beats v istar j)
    (hd : Deviates theta v vhat istar) {t : Fin n → ℝ}
    (hc : classicalSuccess tau v istar t) : Hired theta tau v vhat istar t istar := by
  refine ⟨(star_stops_iff hs hd t).mpr hc.1,?_⟩
  intro j hj hstop
  rcases hstop with ⟨_,he⟩ | ⟨_,ht,hb⟩
  · subst j
    exact lt_irrefl _ hj
  · exact hc.2 j ht hj hb

theorem best_before_cutoff {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar k : Fin n}
    {t : Fin n → ℝ} (ht : tau < t istar) (hk : t k ≤ tau)
    (hb : ∀ j,t j < t istar → j≠k → Beats v k j) : classicalSuccess tau v istar t := by
  refine ⟨ht,?_⟩
  intro j hj hjs hbest
  have hkj : t k < t j := lt_of_le_of_lt hk hj
  have hjk : j≠k := by intro h; subst j; exact lt_irrefl _ hkj
  exact beats_asymm (hb j hjs hjk) (hbest k hkj)

theorem no_earlier_after_cutoff {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar : Fin n}
    {t : Fin n → ℝ} (ht : tau < t istar) (hprev : ∀ j,t j < t istar → t j ≤ tau) :
    classicalSuccess tau v istar t :=
  ⟨ht,fun j hj hjs _ => (not_lt_of_ge (hprev j hjs)) hj⟩

theorem bestSoFar_measurable {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {t : Fin n → ℝ | BestSoFar v t i} := by
  simp only [BestSoFar,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).imp
    (MeasurableSet.const (Beats v i j))

theorem classical_measurable {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n) :
    MeasurableSet {t : Fin n → ℝ | classicalSuccess tau v istar t} := by
  have hm : MeasurableSet {t : Fin n → ℝ |
      ∀ j,tau < t j → t j < t istar → ¬ BestSoFar v t j} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt measurable_const (measurable_pi_apply j)).imp
      ((measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply istar)).imp
        (bestSoFar_measurable v j).compl)
  exact (measurableSet_lt measurable_const (measurable_pi_apply istar)).inter hm

theorem case_i_of_classical_bound {n : ℕ} {theta tau : ℝ} {v vhat : Fin n → ℝ}
    {istar : Fin n} (hs : ∀ j,j≠istar → Beats v istar j)
    (hd : Deviates theta v vhat istar)
    (hprob : tau * Real.log (1/tau) ≤
      (arrivalLaw n).real {t | classicalSuccess tau v istar t}) :
    tau * Real.log (1/tau) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat istar t istar} := by
  letI := arrival_probability n
  apply hprob.trans
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun t ht => classical_implies_hired hs hd ht)

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory

theorem classical_one_iff (tau : ℝ) (v : Fin 1 → ℝ) (t : Fin 1 → ℝ) :
    classicalSuccess tau v 0 t ↔ tau < t 0 := by
  simp [classicalSuccess,Fin.forall_fin_one]

theorem one_arrival_after (tau : ℝ) (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    (arrivalLaw 1).real {t | tau < t 0} = 1-tau := by
  have hs : {t : Fin 1 → ℝ | tau < t 0} ∩
      Set.univ.pi (fun _ : Fin 1 => Set.Icc (0:ℝ) 1) =
      Set.univ.pi (fun _ : Fin 1 => Set.Ioc tau 1) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_univ_pi,Fin.forall_fin_one,
      Set.mem_Icc,Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,le_trans h0 h.1.le,h.2⟩
  unfold Measure.real arrivalLaw
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_pi_apply 0)),hs]
  rw [Real.volume_pi_Ioc_toReal (fun _ : Fin 1 => h1)]
  simp

theorem dynkin_scalar_bound (tau : ℝ) (h0 : 0 < tau) :
    tau*Real.log (1/tau) ≤ 1-tau := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr h0)) h0.le
  calc
    tau*Real.log (1/tau) ≤ tau*(1/tau-1) := h
    _ = 1-tau := by field_simp

theorem one_classical_probability (tau : ℝ) (h0 : 0 ≤ tau) (h1 : tau ≤ 1)
    (v : Fin 1 → ℝ) :
    (arrivalLaw 1).real {t | classicalSuccess tau v 0 t} = 1-tau := by
  simp only [classical_one_iff]
  exact one_arrival_after tau h0 h1

theorem one_case_i (theta tau : ℝ) (v vhat : Fin 1 → ℝ)
    (h0 : 0 < tau) (h1 : tau < 1) (hd : Deviates theta v vhat 0) :
    tau*Real.log (1/tau) ≤ (arrivalLaw 1).real {t | Hired theta tau v vhat 0 t 0} := by
  apply case_i_of_classical_bound (istar:=0) (by intro j hj; exact False.elim (hj (Subsingleton.elim _ _))) hd
  rw [one_classical_probability tau h0.le h1.le v]
  exact dynkin_scalar_bound tau h0

theorem one_hired_iff (theta tau : ℝ) (v vhat : Fin 1 → ℝ)
    (hd : Deviates theta v vhat 0) (t : Fin 1 → ℝ) :
    Hired theta tau v vhat 0 t 0 ↔ tau < t 0 := by
  unfold Hired
  rw [star_stops_iff (by intro j hj; exact False.elim (hj (Subsingleton.elim _ _))) hd]
  simp [Fin.forall_fin_one]

theorem one_hire_probability (theta tau : ℝ) (v vhat : Fin 1 → ℝ)
    (hd : Deviates theta v vhat 0) (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    (arrivalLaw 1).real {t | Hired theta tau v vhat 0 t 0} = 1-tau := by
  simp only [one_hired_iff theta tau v vhat hd]
  exact one_arrival_after tau h0 h1

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

def successBox {n : ℕ} (tau : ℝ) (istar : Fin n) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => Set.Ioc (if i=istar then tau else 0) (if i=istar then 1 else tau))

theorem successBox_measurable {n : ℕ} (tau : ℝ) (istar : Fin n) :
    MeasurableSet (successBox tau istar) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem successBox_subset_cube {n : ℕ} (tau : ℝ) (istar : Fin n)
    (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    successBox tau istar ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1) := by
  intro t ht
  simp only [successBox,Set.mem_univ_pi,Set.mem_Ioc] at ht
  simp only [Set.mem_univ_pi,Set.mem_Icc]
  intro i
  by_cases hi : i=istar
  · subst i
    have h := ht istar
    simp only [ite_true] at h
    exact ⟨h0.trans h.1.le,h.2⟩
  · have h := ht i
    simp only [hi,ite_false] at h
    exact ⟨h.1.le,h.2.trans h1⟩

theorem successBox_probability {n : ℕ} (tau : ℝ) (istar : Fin n)
    (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    (arrivalLaw n).real (successBox tau istar) = (1-tau)*tau^(n-1) := by
  unfold Measure.real arrivalLaw
  rw [Measure.restrict_apply (successBox_measurable tau istar),
    Set.inter_eq_left.mpr (successBox_subset_cube tau istar h0 h1)]
  unfold successBox
  rw [Real.volume_pi_Ioc_toReal (fun i => by split_ifs <;> assumption)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ istar)]
  have hr : (∏ i ∈ Finset.univ.erase istar,
      ((if i=istar then (1:ℝ) else tau)-(if i=istar then tau else 0))) = tau^(n-1) := by
    calc
      _ = ∏ i ∈ Finset.univ.erase istar, tau := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      _ = _ := by simp
  rw [hr]
  simp [mul_comm]

theorem successBox_classical {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar : Fin n}
    {t : Fin n → ℝ} (ht : t ∈ successBox tau istar) : classicalSuccess tau v istar t := by
  simp only [successBox,Set.mem_univ_pi,Set.mem_Ioc] at ht
  have hs : tau < t istar := by simpa using (ht istar).1
  apply no_earlier_after_cutoff hs
  intro j hj
  have hn : j≠istar := by intro h; subst j; exact lt_irrefl _ hj
  simpa [hn] using (ht j).2

theorem successBox_hire_lower_bound {n : ℕ} {theta tau : ℝ} {v vhat : Fin n → ℝ}
    {istar : Fin n} (h0 : 0 ≤ tau) (h1 : tau ≤ 1)
    (hs : ∀ j,j≠istar → Beats v istar j) (hd : Deviates theta v vhat istar) :
    (1-tau)*tau^(n-1) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat istar t istar} := by
  letI := arrival_probability n
  rw [← successBox_probability tau istar h0 h1]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun t ht => classical_implies_hired hs hd (successBox_classical ht))

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

theorem beats_total {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hne : i≠j) :
    Beats v i j ∨ Beats v j i := by
  rcases lt_trichotomy (v j) (v i) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (Or.inr ⟨h,hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm,hji⟩)
  · exact Or.inr (Or.inl h)

def noEarlier {n : ℕ} (tau : ℝ) (istar : Fin n) : Set (Fin n → ℝ) :=
  {t | tau<t istar ∧ ∀ k,k≠istar → t istar≤t k}

def cutoffWinner {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar j : Fin n) : Set (Fin n → ℝ) :=
  {t | j≠istar ∧ tau<t istar ∧ t j≤tau ∧ ∀ k,k≠istar → Beats v k j → t istar≤t k}

theorem noEarlier_success {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar : Fin n}
    {t : Fin n → ℝ} (ht : t ∈ noEarlier tau istar) : classicalSuccess tau v istar t := by
  apply no_earlier_after_cutoff ht.1
  intro j hj
  have hn : j≠istar := by intro h; subst j; exact lt_irrefl _ hj
  exact False.elim (not_lt_of_ge (ht.2 j hn) hj)

theorem cutoffWinner_success {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar j : Fin n}
    {t : Fin n → ℝ} (ht : t ∈ cutoffWinner tau v istar j) : classicalSuccess tau v istar t := by
  apply best_before_cutoff ht.2.1 ht.2.2.1
  intro k hk hkj
  rcases beats_total v hkj with h | h
  · have hks : k≠istar := by intro hh; subst k; exact lt_irrefl _ hk
    exact False.elim (not_lt_of_ge (ht.2.2.2 k hks h) hk)
  · exact h

theorem noEarlier_disjoint_winner {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar j : Fin n) :
    Disjoint (noEarlier tau istar) (cutoffWinner tau v istar j) := by
  apply Set.disjoint_left.mpr
  intro t hn hw
  exact not_lt_of_ge ((hn.2 j hw.1).trans hw.2.2.1) hw.2.1

theorem winner_disjoint {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    {j k : Fin n} (hjk : j≠k) :
    Disjoint (cutoffWinner tau v istar j) (cutoffWinner tau v istar k) := by
  apply Set.disjoint_left.mpr
  intro t hj hk
  rcases beats_total v hjk with h | h
  · exact not_lt_of_ge ((hk.2.2.2 j hj.1 h).trans hj.2.2.1) hj.2.1
  · exact not_lt_of_ge ((hj.2.2.2 k hk.1 h).trans hk.2.2.1) hk.2.1

theorem noEarlier_measurable {n : ℕ} (tau : ℝ) (istar : Fin n) :
    MeasurableSet (noEarlier tau istar) := by
  have hm : MeasurableSet {t : Fin n → ℝ | ∀ k,k≠istar → t istar≤t k} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    exact measurableSet_le (measurable_pi_apply istar) (measurable_pi_apply k)
  exact (measurableSet_lt measurable_const (measurable_pi_apply istar)).inter hm

theorem cutoffWinner_measurable {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar j : Fin n) :
    MeasurableSet (cutoffWinner tau v istar j) := by
  have hm : MeasurableSet {t : Fin n → ℝ | ∀ k,k≠istar → Beats v k j → t istar≤t k} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    apply MeasurableSet.iInter
    intro hb
    exact measurableSet_le (measurable_pi_apply istar) (measurable_pi_apply k)
  exact (MeasurableSet.const (j≠istar)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply istar)).inter
      ((measurableSet_le (measurable_pi_apply j) measurable_const).inter hm))

def successCell {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n) :
    Option {j : Fin n // j≠istar} → Set (Fin n → ℝ)
  | none => noEarlier tau istar
  | some j => cutoffWinner tau v istar j

theorem cells_measurable {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (i : Option {j : Fin n // j≠istar}) : MeasurableSet (successCell tau v istar i) := by
  cases i with
  | none => exact noEarlier_measurable tau istar
  | some j => exact cutoffWinner_measurable tau v istar j

theorem cells_disjoint {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n) :
    Pairwise (fun i j => Disjoint (successCell tau v istar i) (successCell tau v istar j)) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some k => exact noEarlier_disjoint_winner tau v istar k
  | some k =>
    cases j with
    | none => exact (noEarlier_disjoint_winner tau v istar k).symm
    | some l =>
      apply winner_disjoint
      intro h
      exact hij (congrArg some (Subtype.ext h))

theorem cell_success {n : ℕ} {tau : ℝ} {v : Fin n → ℝ} {istar : Fin n}
    {i : Option {j : Fin n // j≠istar}} {t : Fin n → ℝ}
    (ht : t ∈ successCell tau v istar i) : classicalSuccess tau v istar t := by
  cases i with
  | none => exact noEarlier_success ht
  | some j => exact cutoffWinner_success ht

theorem sum_cells_le_hiring {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (istar : Fin n)
    (hs : ∀ j,j≠istar → Beats v istar j) (hd : Deviates theta v vhat istar) :
    (∑ i, (arrivalLaw n).real (successCell tau v istar i)) ≤
      (arrivalLaw n).real {t | Hired theta tau v vhat istar t istar} := by
  letI := arrival_probability n
  rw [← measureReal_iUnion_fintype (cells_disjoint tau v istar) (cells_measurable tau v istar)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro t ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  exact classical_implies_hired hs hd (cell_success hi)

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open MeasureTheory
open scoped BigOperators

def classicalDensity (N : ℕ) (tau t : ℝ) : ℝ :=
  (1-t)^N+tau*∑ k ∈ Finset.range N,(1-t)^k

theorem finite_geom_identity (N : ℕ) (t : ℝ) :
    t*(∑ k ∈ Finset.range N,(1-t)^k)=1-(1-t)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,pow_succ,mul_add,ih]
    ring

theorem density_identity (N : ℕ) (tau t : ℝ) :
    t*classicalDensity N tau t=tau+(t-tau)*(1-t)^N := by
  unfold classicalDensity
  calc
    _ = t*(1-t)^N+tau*(t*∑ k ∈ Finset.range N,(1-t)^k) := by ring
    _ = _ := by rw [finite_geom_identity]; ring

theorem density_ge_inverse (N : ℕ) (tau t : ℝ) (ht : 0<t) (hlo : tau≤t) (hhi : t≤1) :
    tau/t ≤ classicalDensity N tau t := by
  apply (div_le_iff₀ ht).mpr
  rw [mul_comm,density_identity]
  have h : 0 ≤ (t-tau)*(1-t)^N := mul_nonneg (sub_nonneg.mpr hlo) (pow_nonneg (sub_nonneg.mpr hhi) _)
  linarith

theorem density_continuous (N : ℕ) (tau : ℝ) : Continuous (classicalDensity N tau) := by
  unfold classicalDensity
  fun_prop

theorem integral_inverse_cutoff (tau : ℝ) (h0 : 0<tau) :
    (∫ t in tau..1,tau/t)=tau*Real.log (1/tau) := by
  simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos h0 zero_lt_one]
  simp only [one_div,one_mul]

theorem integral_density_lower_bound (N : ℕ) (tau : ℝ) (h0 : 0<tau) (h1 : tau≤1) :
    tau*Real.log (1/tau) ≤ ∫ t in tau..1,classicalDensity N tau t := by
  rw [← integral_inverse_cutoff tau h0]
  have hc : ContinuousOn (fun t : ℝ => tau/t) (Set.Icc tau 1) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (h0.trans_le ht.1))
  apply intervalIntegral.integral_mono_on h1 (hc.intervalIntegrable_of_Icc h1)
    ((density_continuous N tau).intervalIntegrable tau 1)
  intro t ht
  exact density_ge_inverse N tau t (h0.trans_le ht.1) ht.1 ht.2

theorem one_candidate_density (tau t : ℝ) : classicalDensity 0 tau t=1 := by
  simp [classicalDensity]

theorem upper_endpoint_density (N : ℕ) (tau : ℝ) :
    classicalDensity (N+1) tau 1=tau := by
  by_cases h : N=0
  · subst N; simp [classicalDensity]
  · simp [classicalDensity,Finset.sum_range_succ,h]

theorem case_i_of_cell_integral {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (istar : Fin n)
    (h0 : 0<tau) (h1 : tau≤1)
    (hs : ∀ j,j≠istar → SecretaryPred.LearnedDynkin.Beats v istar j)
    (hd : SecretaryPred.LearnedDynkin.Deviates theta v vhat istar)
    (hcell : (∫ t in tau..1,classicalDensity (n-1) tau t) ≤
      ∑ i,(SecretaryPred.LearnedDynkin.arrivalLaw n).real (successCell tau v istar i)) :
    tau*Real.log (1/tau) ≤ (SecretaryPred.LearnedDynkin.arrivalLaw n).real
      {t | SecretaryPred.LearnedDynkin.Hired theta tau v vhat istar t istar} :=
  (integral_density_lower_bound (n-1) tau h0 h1).trans
    (hcell.trans (sum_cells_le_hiring theta tau v vhat istar hs hd))

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

def winnerBox {n : ℕ} (tau s : ℝ) (j : Fin n) (B : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => Set.Ioc (if i∈B then s else 0) (if i=j then tau else 1))

theorem winnerBox_measurable {n : ℕ} (tau s : ℝ) (j : Fin n) (B : Finset (Fin n)) :
    MeasurableSet (winnerBox tau s j B) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem winnerBox_subset_cube {n : ℕ} (tau s : ℝ) (j : Fin n) (B : Finset (Fin n))
    (h0 : 0 ≤ s) (h1 : tau ≤ 1) :
    winnerBox tau s j B ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1) := by
  intro t ht
  simp only [winnerBox,Set.mem_univ_pi,Set.mem_Ioc] at ht
  simp only [Set.mem_univ_pi,Set.mem_Icc]
  intro i
  have h := ht i
  constructor
  · by_cases hi : i∈B
    · simp only [hi,ite_true] at h
      exact h0.trans h.1.le
    · simpa only [hi,ite_false] using h.1.le
  · by_cases hi : i=j
    · have hu := h.2
      rw [if_pos hi] at hu
      exact hu.trans h1
    · simpa only [hi,ite_false] using h.2

theorem indicator_power_product {n : ℕ} (B : Finset (Fin n)) (q : ℝ) :
    (∏ i : Fin n,if i∈B then q else 1)=q^B.card := by
  classical
  calc
    _ = ∏ i ∈ B,if i∈B then q else 1 := by
      exact (Finset.prod_subset (Finset.subset_univ B) (fun i hi hn => by simp [hn])).symm
    _ = _ := by simp

theorem winnerBox_probability {n : ℕ} (tau s : ℝ) (j : Fin n) (B : Finset (Fin n))
    (hj : j∉B) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (arrivalLaw n).real (winnerBox tau s j B)=tau*(1-s)^B.card := by
  unfold Measure.real arrivalLaw
  rw [Measure.restrict_apply (winnerBox_measurable tau s j B),
    Set.inter_eq_left.mpr (winnerBox_subset_cube tau s j B hs0 ht1)]
  unfold winnerBox
  have hends (i : Fin n) : (if i∈B then s else 0)  ≤  (if i=j then tau else 1) := by
    by_cases hi : i=j
    · subst i; simp [hj,ht0]
    · by_cases hB : i∈B
      · simpa [hi,hB] using hs1
      · simp [hi,hB]
  rw [Real.volume_pi_Ioc_toReal hends]
  have hf (i : Fin n) : (if i=j then tau else (1:ℝ))-(if i∈B then s else 0) =
      (if i=j then tau else 1)*(if i∈B then 1-s else 1) := by
    by_cases hi : i=j
    · subst i; simp [hj]
    · by_cases hb : i∈B <;> simp [hi,hb]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib,indicator_power_product]
  simp

noncomputable def betterOthers {n : ℕ} (v : Fin n → ℝ) (istar j : Fin n) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun k => k≠istar ∧ Beats v k j)

theorem self_not_betterOthers {n : ℕ} (v : Fin n → ℝ) (istar j : Fin n) :
    j∉betterOthers v istar j := by
  classical
  intro h
  have hb : Beats v j j := (Finset.mem_filter.mp h).2.2
  exact beats_asymm hb hb

theorem box_update_winner {n : ℕ} {tau s : ℝ} {v : Fin n → ℝ} {istar j : Fin n}
    (hj : j≠istar) (hs : tau<s) {x : Fin n → ℝ}
    (hx : x ∈ winnerBox tau s j (betterOthers v istar j)) :
    Function.update x istar s ∈ cutoffWinner tau v istar j := by
  have hbox : ∀ k,(if k∈betterOthers v istar j then s else 0)<x k ∧
      x k ≤ (if k=j then tau else 1) := by
    simpa only [winnerBox,Set.mem_univ_pi,Set.mem_Ioc] using hx
  refine ⟨hj,by simpa using hs,?_,?_⟩
  · simpa [Function.update_of_ne hj] using (hbox j).2
  · intro k hks hb
    have hkB : k∈betterOthers v istar j := by simp [betterOthers,hks,hb]
    have h := (hbox k).1
    simp only [hkB,ite_true] at h
    simpa [Function.update_of_ne hks] using h.le

theorem winner_slice_probability {n : ℕ} (tau s : ℝ) (v : Fin n → ℝ) (istar j : Fin n)
    (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (arrivalLaw n).real (winnerBox tau s j (betterOthers v istar j)) =
      tau*(1-s)^(betterOthers v istar j).card :=
  winnerBox_probability tau s j _ (self_not_betterOthers v istar j) ht0 ht1 hs0 hs1

theorem noEarlier_box_probability {n : ℕ} (s : ℝ) (istar : Fin n)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (arrivalLaw n).real (winnerBox 1 s istar (Finset.univ.erase istar))=(1-s)^(n-1) := by
  rw [winnerBox_probability 1 s istar _ (by simp) (by norm_num) (by norm_num) hs0 hs1]
  simp

theorem noEarlier_box_update {n : ℕ} {tau s : ℝ} {istar : Fin n} {x : Fin n → ℝ}
    (hs : tau<s) (hx : x ∈ winnerBox 1 s istar (Finset.univ.erase istar)) :
    Function.update x istar s ∈ noEarlier tau istar := by
  have hbox : ∀ k,(if k∈Finset.univ.erase istar then s else 0)<x k ∧
      x k ≤ (if k=istar then (1:ℝ) else 1) := by
    simpa only [winnerBox,Set.mem_univ_pi,Set.mem_Ioc] using hx
  refine ⟨by simpa using hs,?_⟩
  intro k hks
  have hk : k ∈ Finset.univ.erase istar := by simp [hks]
  have h := (hbox k).1
  simp only [hk,ite_true] at h
  simpa [Function.update_of_ne hks] using h.le

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory

noncomputable def uniformTime : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance uniformTime_probability : IsProbabilityMeasure uniformTime := by
  constructor
  simp [uniformTime]

theorem arrival_eq_pi (n : ℕ) : arrivalLaw n=Measure.pi (fun _ : Fin n => uniformTime) := by
  unfold arrivalLaw uniformTime
  exact Measure.restrict_pi_pi (fun _ => volume) (fun _ => Set.Icc (0:ℝ) 1)

theorem split_arrival_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i)
      (arrivalLaw (n+1)) (uniformTime.prod (arrivalLaw n)) := by
  rw [arrival_eq_pi,arrival_eq_pi]
  exact measurePreserving_piFinSuccAbove (fun _ => uniformTime) i

theorem insert_arrival_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i p.1 p.2)
      (uniformTime.prod (arrivalLaw n)) (arrivalLaw (n+1)) :=
  MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i)
    (split_arrival_preserving i)

theorem measurable_insert {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i p.1 p.2) :=
  (insert_arrival_preserving i).measurable

theorem arrival_slice_formula {n : ℕ} (i : Fin (n+1)) (A : Set (Fin (n+1) → ℝ))
    (hA : MeasurableSet A) :
    arrivalLaw (n+1) A = ∫⁻ s,arrivalLaw n {x | Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i s x ∈ A} ∂uniformTime := by
  letI := arrival_probability n
  rw [← (insert_arrival_preserving i).measure_preimage hA.nullMeasurableSet]
  exact Measure.prod_apply (hA.preimage (measurable_insert i))

theorem measurable_update_fixed {n : ℕ} (i : Fin n) (s : ℝ) :
    Measurable (fun x : Fin n → ℝ => Function.update x i s) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j
    simpa using (measurable_const : Measurable (fun _ : Fin n → ℝ => s))
  · simpa [Function.update_of_ne h] using (measurable_pi_apply j : Measurable (fun x : Fin n → ℝ => x j))

theorem update_section_measure {n : ℕ} (i : Fin (n+1)) (s : ℝ)
    (A : Set (Fin (n+1) → ℝ)) (hA : MeasurableSet A) :
    arrivalLaw (n+1) {x | Function.update x i s ∈ A} =
      arrivalLaw n {x | Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i s x ∈ A} := by
  change arrivalLaw (n+1) ((fun x => Function.update x i s) ⁻¹' A)=_
  rw [arrival_slice_formula i _ (hA.preimage (measurable_update_fixed i s))]
  simp only [Set.mem_preimage,Fin.update_insertNth]
  simp

theorem arrival_resampling_formula {n : ℕ} (i : Fin (n+1)) (A : Set (Fin (n+1) → ℝ))
    (hA : MeasurableSet A) :
    arrivalLaw (n+1) A =
      ∫⁻ s,arrivalLaw (n+1) {x | Function.update x i s ∈ A} ∂uniformTime := by
  rw [arrival_slice_formula i A hA]
  apply lintegral_congr
  intro s
  exact (update_section_measure i s A hA).symm

theorem measurable_section_measure {n : ℕ} (i : Fin (n+1))
    (A : Set (Fin (n+1) → ℝ)) (hA : MeasurableSet A) :
    Measurable (fun s => arrivalLaw (n+1) {x | Function.update x i s ∈ A}) := by
  letI := arrival_probability n
  simp_rw [update_section_measure i _ A hA]
  exact measurable_measure_prodMk_left (hA.preimage (measurable_insert i))

theorem arrival_resampling_real {n : ℕ} (i : Fin (n+1)) (A : Set (Fin (n+1) → ℝ))
    (hA : MeasurableSet A) :
    (arrivalLaw (n+1)).real A =
      ∫ s,(arrivalLaw (n+1)).real {x | Function.update x i s ∈ A} ∂uniformTime := by
  letI := arrival_probability (n+1)
  unfold Measure.real
  rw [arrival_resampling_formula i A hA]
  exact (integral_toReal (measurable_section_measure i A hA).aemeasurable
    (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))).symm

theorem integrable_section_real {n : ℕ} (i : Fin (n+1)) (A : Set (Fin (n+1) → ℝ))
    (hA : MeasurableSet A) :
    Integrable (fun s => (arrivalLaw (n+1)).real {x | Function.update x i s ∈ A}) uniformTime := by
  letI := arrival_probability (n+1)
  apply integrable_toReal_of_lintegral_ne_top (measurable_section_measure i A hA).aemeasurable
  rw [← arrival_resampling_formula i A hA]
  exact measure_ne_top _ _

theorem integral_slice_lower {n : ℕ} (i : Fin (n+1)) (A : Set (Fin (n+1) → ℝ))
    (hA : MeasurableSet A) (tau : ℝ) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ s ∈ Set.Ioc tau 1,
      f s ≤ (arrivalLaw (n+1)).real {x | Function.update x i s ∈ A}) :
    (∫ s in tau..1,f s) ≤ (arrivalLaw (n+1)).real A := by
  let g := fun s => (arrivalLaw (n+1)).real {x | Function.update x i s ∈ A}
  have hg : IntegrableOn g (Set.Icc (0:ℝ) 1) volume := integrable_section_real i A hA
  have hsub : Set.Ioc tau 1 ⊆ Set.Icc (0:ℝ) 1 := fun s hs => ⟨ht0.trans hs.1.le,hs.2⟩
  rw [intervalIntegral.integral_of_le ht1,arrival_resampling_real i A hA]
  change (∫ s in Set.Ioc tau 1,f s) ≤ ∫ s in Set.Icc (0:ℝ) 1,g s
  apply (setIntegral_mono_on (hf.intervalIntegrable tau 1).1 (hg.mono_set hsub)
    measurableSet_Ioc hbound).trans
  exact setIntegral_mono_set hg (Filter.Eventually.of_forall (fun s => ENNReal.toReal_nonneg))
    (Filter.Eventually.of_forall hsub)

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin
open scoped BigOperators

theorem beats_trans {n : ℕ} {v : Fin n → ℝ} {i j k : Fin n}
    (hij : Beats v i j) (hjk : Beats v j k) : Beats v i k := by
  rcases hij with hij | ⟨hij,hij'⟩ <;> rcases hjk with hjk | ⟨hjk,hjk'⟩
  · exact Or.inl (hjk.trans hij)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨hjk.trans hij, hij'.trans hjk'⟩

theorem better_rank_strict {n : ℕ} (v : Fin n → ℝ) (istar : Fin n)
    {j k : Fin n} (hj : j≠istar) (hjk : Beats v j k) :
    (betterOthers v istar j).card < (betterOthers v istar k).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    obtain ⟨hzs,hzj⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzs,beats_trans hzj hjk⟩
  · intro he
    have hmem : j∈betterOthers v istar k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hjk⟩
    rw [← he] at hmem
    exact self_not_betterOthers v istar j hmem

theorem better_rank_lt {n : ℕ} (v : Fin n → ℝ) (istar j : Fin n) (hj : j≠istar) :
    (betterOthers v istar j).card < n-1 := by
  classical
  have hs : betterOthers v istar j ⊂ Finset.univ.erase istar := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1,Finset.mem_univ _⟩
    · intro he
      have hm : j∈Finset.univ.erase istar := by simp [hj]
      rw [← he] at hm
      exact self_not_betterOthers v istar j hm
  simpa using Finset.card_lt_card hs

noncomputable def winnerRank {n : ℕ} (v : Fin n → ℝ) (istar : Fin n)
    (j : {j : Fin n // j≠istar}) : Fin (n-1) :=
  ⟨(betterOthers v istar j).card,better_rank_lt v istar j j.property⟩

theorem winnerRank_injective {n : ℕ} (v : Fin n → ℝ) (istar : Fin n) :
    Function.Injective (winnerRank v istar) := by
  intro j k he
  by_contra hne
  have hv : j.val≠k.val := fun h => hne (Subtype.ext h)
  have hcard : (betterOthers v istar j).card=(betterOthers v istar k).card := congrArg Fin.val he
  rcases beats_total v hv with h | h
  · exact (ne_of_lt (better_rank_strict v istar j.property h)) hcard
  · exact (ne_of_lt (better_rank_strict v istar k.property h)) hcard.symm

theorem others_card {n : ℕ} (istar : Fin n) :
    Fintype.card {j : Fin n // j≠istar}=n-1 := by
  simp

theorem winnerRank_bijective {n : ℕ} (v : Fin n → ℝ) (istar : Fin n) :
    Function.Bijective (winnerRank v istar) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨winnerRank_injective v istar,by simp [others_card]⟩

theorem rank_power_sum {n : ℕ} (v : Fin n → ℝ) (istar : Fin n) (q : ℝ) :
    (∑ j : {j : Fin n // j≠istar},q^(betterOthers v istar j).card) =
      ∑ k ∈ Finset.range (n-1),q^k := by
  let e := Equiv.ofBijective (winnerRank v istar) (winnerRank_bijective v istar)
  have he := e.sum_comp (fun k : Fin (n-1) => q^k.val)
  simpa [e,winnerRank,Fin.sum_univ_eq_sum_range] using he

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

theorem winner_integral_lower {n : ℕ} (tau : ℝ) (v : Fin (n+1) → ℝ)
    (istar j : Fin (n+1)) (hj : j≠istar) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) :
    (∫ s in tau..1,tau*(1-s)^(betterOthers v istar j).card) ≤
      (arrivalLaw (n+1)).real (cutoffWinner tau v istar j) := by
  letI := arrival_probability (n+1)
  apply integral_slice_lower istar _ (cutoffWinner_measurable tau v istar j) tau ht0 ht1 _
    (by fun_prop)
  intro s hs
  rw [← winner_slice_probability tau s v istar j ht0 ht1 (ht0.trans hs.1.le) hs.2]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono (fun x hx => box_update_winner hj hs.1 hx)

theorem noEarlier_integral_lower {n : ℕ} (tau : ℝ) (istar : Fin (n+1))
    (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) :
    (∫ s in tau..1,(1-s)^n) ≤ (arrivalLaw (n+1)).real (noEarlier tau istar) := by
  letI := arrival_probability (n+1)
  apply integral_slice_lower istar _ (noEarlier_measurable tau istar) tau ht0 ht1 _ (by fun_prop)
  intro s hs
  have hb := noEarlier_box_probability s istar (ht0.trans hs.1.le) hs.2
  simp only [Nat.add_sub_cancel] at hb
  rw [← hb]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono (fun x hx => noEarlier_box_update hs.1 hx)

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin
open scoped BigOperators
open Classical

noncomputable def betterIn {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n)) (j : Fin n) : Finset (Fin n) :=
  E.filter (fun k => Beats v k j)

theorem betterIn_rank_strict {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n))
    {j k : Fin n} (hj : j ∈ E) (hjk : Beats v j k) :
    (betterIn v E j).card < (betterIn v E k).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,beats_trans (Finset.mem_filter.mp hz).2 hjk⟩
  · intro he
    have hm : j ∈ betterIn v E k := Finset.mem_filter.mpr ⟨hj,hjk⟩
    rw [←he] at hm
    exact beats_asymm (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm).2

theorem betterIn_rank_lt {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n))
    (j : Fin n) (hj : j ∈ E) : (betterIn v E j).card < E.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro he
  have hm := hj
  rw [←he] at hm
  exact beats_asymm (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm).2

noncomputable def subsetRank {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n)) (j : E) : Fin E.card :=
  ⟨(betterIn v E j).card,betterIn_rank_lt v E j j.property⟩

theorem subsetRank_bijective {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n)) :
    Function.Bijective (subsetRank v E) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro j k he
    by_contra hne
    have hv : j.val≠k.val := fun h => hne (Subtype.ext h)
    have hc : (betterIn v E j).card=(betterIn v E k).card := congrArg Fin.val he
    rcases beats_total v hv with h | h
    · exact (ne_of_lt (betterIn_rank_strict v E j.property h)) hc
    · exact (ne_of_lt (betterIn_rank_strict v E k.property h)) hc.symm
  · simp

theorem subset_rank_power_sum {n : ℕ} (v : Fin n → ℝ) (E : Finset (Fin n)) (q : ℝ) :
    (∑ j ∈ E,q^(betterIn v E j).card)=∑ k ∈ Finset.range E.card,q^k := by
  let e := Equiv.ofBijective (subsetRank v E) (subsetRank_bijective v E)
  have he := e.sum_comp (fun k : Fin E.card => q^k.val)
  have hh : (∑ j : E,q^(betterIn v E j).card)=∑ k ∈ Finset.range E.card,q^k := by
    simpa [e,subsetRank,Fin.sum_univ_eq_sum_range] using he
  rw [←Finset.sum_coe_sort E (fun j => q^(betterIn v E j).card)]
  exact hh

theorem late_rank_sum {n : ℕ} (v : Fin n → ℝ) (istar : Fin n)
    (D : Finset (Fin n)) (hD : istar ∉ D) (q : ℝ) :
    (∑ j ∈ Finset.univ.erase istar,if j∈D then 0 else q^((betterOthers v istar j) ∪ D).card)=
      q^D.card*∑ k ∈ Finset.range (n-1-D.card),q^k := by
  let O := Finset.univ.erase istar
  let E := O \ D
  have hdsub : D ⊆ O := by intro j hj; simp only [O,Finset.mem_erase,Finset.mem_univ,and_true]; exact fun h => hD (h ▸ hj)
  have hc : E.card=n-1-D.card := by simp [E,O,Finset.card_sdiff_of_subset hdsub]
  have hu (j : Fin n) : ((betterOthers v istar j)∪D).card=D.card+(betterIn v E j).card := by
    have he : (betterOthers v istar j)∪D = D ∪ betterIn v E j := by
      ext k
      simp [betterOthers,betterIn,E,O]
      tauto
    rw [he,Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro k hk hd
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 hk
  calc
    _ = ∑ j ∈ E,q^((betterOthers v istar j)∪D).card := by
      simp only [E,O,Finset.sdiff_eq_filter,Finset.sum_filter,ite_not]
    _ = ∑ j ∈ E,q^D.card*q^(betterIn v E j).card := by simp only [hu,pow_add]
    _ = _ := by rw [←Finset.mul_sum,subset_rank_power_sum,hc]
end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

theorem density_as_cells {n : ℕ} (tau : ℝ) (v : Fin (n+1) → ℝ)
    (istar : Fin (n+1)) (s : ℝ) :
    classicalDensity n tau s = (1-s)^n +
      ∑ j : {j : Fin (n+1) // j≠istar},tau*(1-s)^(betterOthers v istar j).card := by
  rw [← Finset.mul_sum,rank_power_sum]
  simp [classicalDensity]

theorem integral_density_cells {n : ℕ} (tau : ℝ) (v : Fin (n+1) → ℝ)
    (istar : Fin (n+1)) (ht0 : 0≤tau) (ht1 : tau≤1) :
    (∫ s in tau..1,classicalDensity n tau s) ≤
      ∑ i,(arrivalLaw (n+1)).real (successCell tau v istar i) := by
  classical
  simp_rw [density_as_cells tau v istar]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun s : ℝ => (1-s)^n)).intervalIntegrable tau 1)
    ((by fun_prop : Continuous (fun s : ℝ => ∑ j : {j : Fin (n+1) // j≠istar},
      tau*(1-s)^(betterOthers v istar j).card)).intervalIntegrable tau 1)]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (fun (j : {j : Fin (n+1) // j≠istar}) hj =>
    (by fun_prop : Continuous (fun s : ℝ => tau*(1-s)^(betterOthers v istar j).card)).intervalIntegrable tau 1)]
  rw [Fintype.sum_option]
  exact add_le_add (noEarlier_integral_lower tau istar ht0 ht1)
    (Finset.sum_le_sum (fun j hj => winner_integral_lower tau v istar j j.property ht0 ht1))

theorem case_i_complete {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (istar : Fin n)
    (h0 : 0<tau) (h1 : tau≤1) (hs : ∀ j,j≠istar → Beats v istar j)
    (hd : Deviates theta v vhat istar) :
    tau*Real.log (1/tau) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat istar t istar} := by
  cases n with
  | zero => exact Fin.elim0 istar
  | succ n =>
    apply case_i_of_cell_integral theta tau v vhat istar h0 h1 hs hd
    simpa using integral_density_cells tau v istar h0.le h1

end Queelius.SecretaryPred

open SecretaryPred.LearnedDynkin in
theorem case_i_solution (n : ℕ) (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat istar : Fin n)
    (hv : ∀ i, 0 ≤ v i) (hvhat : ∀ i, 0 ≤ vhat i) (hihat : ∀ j, vhat j ≤ vhat ihat)
    (histar : ∀ j, j ≠ istar → Beats v istar j)
    (htheta : 0 ≤ theta) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hcase : ihat = istar) (hstarM : Deviates theta v vhat istar) :
    tau * Real.log (1 / tau) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} := by
  subst ihat
  exact Queelius.SecretaryPred.case_i_complete theta tau v vhat istar htau0 htau1.le histar hstarM

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory

theorem classical_probability {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (h0 : 0 < tau) (h1 : tau ≤ 1) :
    tau * Real.log (1 / tau) ≤
      (arrivalLaw n).real {t | classicalSuccess tau v istar t} := by
  cases n with
  | zero => exact Fin.elim0 istar
  | succ n =>
    letI := arrival_probability (n+1)
    apply (integral_density_lower_bound n tau h0 h1).trans
    apply (integral_density_cells tau v istar h0.le h1).trans
    rw [← measureReal_iUnion_fintype (cells_disjoint tau v istar) (cells_measurable tau v istar)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact cell_success hi

theorem prediction_disabled {n : ℕ} {theta tau : ℝ} {v vhat : Fin n → ℝ}
    {ihat : Fin n} (hd : Deviates theta v vhat ihat) (t : Fin n → ℝ) (j : Fin n) :
    Stops theta tau v vhat ihat t j ↔
      SecretaryAt theta v vhat t j ∧ tau < t j ∧ BestSoFar v t j := by
  constructor
  · rintro (⟨hn, rfl⟩ | h)
    · exact False.elim (hn ⟨j, le_rfl, hd⟩)
    · exact h
  · exact Or.inr

theorem classical_hired_deviating_prediction {n : ℕ} {theta tau : ℝ}
    {v vhat : Fin n → ℝ} {ihat istar : Fin n}
    (hs : ∀ j, j ≠ istar → Beats v istar j)
    (hd : Deviates theta v vhat istar) (hhat : Deviates theta v vhat ihat)
    {t : Fin n → ℝ} (hc : classicalSuccess tau v istar t) :
    Hired theta tau v vhat ihat t istar := by
  refine ⟨(star_stops_iff hs hd t).mpr hc.1, ?_⟩
  intro j hj hjstop
  have h := (prediction_disabled hhat t j).mp hjstop
  exact hc.2 j h.2.1 hj h.2.2

theorem case_iii_complete {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (h0 : 0 < tau) (h1 : tau ≤ 1)
    (hs : ∀ j, j ≠ istar → Beats v istar j)
    (hd : Deviates theta v vhat istar) (hhat : Deviates theta v vhat ihat) :
    tau * Real.log (1 / tau) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} := by
  letI := arrival_probability n
  apply (classical_probability tau v istar h0 h1).trans
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ ht => classical_hired_deviating_prediction hs hd hhat ht)

theorem two_candidate_consistency {n : ℕ} (theta : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (htheta : 0 ≤ theta) (hpred : vhat istar ≤ vhat ihat)
    (hh : ¬ Deviates theta v vhat ihat) (hs : ¬ Deviates theta v vhat istar) :
    (1-theta)/(1+theta)*v istar ≤ v ihat := by
  have hh' := (abs_le.mp (le_of_not_gt hh)).1
  have hs' := (abs_le.mp (le_of_not_gt hs)).2
  have hden : 0 < 1+theta := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

end Queelius.SecretaryPred

namespace SecretaryPred.LearnedDynkin
theorem inequality_2 (n : ℕ) (theta : ℝ) (v vhat : Fin n → ℝ) (ihat istar : Fin n)
    (hv : ∀ i, 0 ≤ v i) (hvhat : ∀ i, 0 ≤ vhat i) (hihat : ∀ j, vhat j ≤ vhat ihat)
    (histar : ∀ j, j ≠ istar → Beats v istar j) (htheta : 0 ≤ theta)
    (hhatM : ¬ Deviates theta v vhat ihat) (hstarM : ¬ Deviates theta v vhat istar) :
    (1 - theta) / (1 + theta) * v istar ≤ v ihat :=
  Queelius.SecretaryPred.two_candidate_consistency theta v vhat ihat istar htheta
    (hihat istar) hhatM hstarM
end SecretaryPred.LearnedDynkin

open SecretaryPred.LearnedDynkin in
theorem caseIII_solution (n : ℕ) (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat istar : Fin n)
    (hv : ∀ i, 0 ≤ v i) (hvhat : ∀ i, 0 ≤ vhat i) (hihat : ∀ j, vhat j ≤ vhat ihat)
    (histar : ∀ j, j ≠ istar → Beats v istar j)
    (htheta : 0 ≤ theta) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hcase : ihat ≠ istar) (hhatM : Deviates theta v vhat ihat)
    (hstarM : Deviates theta v vhat istar) :
    tau * Real.log (1 / tau) ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} :=
  Queelius.SecretaryPred.case_iii_complete theta tau v vhat ihat istar htau0 htau1.le
    histar hstarM hhatM

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

def firstBefore {n : ℕ} (D : Finset (Fin n)) (i : Fin n) : Set (Fin n → ℝ) :=
  {t | ∀ j ∈ D, t i < t j}

theorem firstBefore_measurable {n : ℕ} (D : Finset (Fin n)) (i : Fin n) :
    MeasurableSet (firstBefore D i) := by
  simp only [firstBefore, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem uniform_later (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    uniformTime.real (Set.Ioi s) = 1-s := by
  have he : Set.Ioi s ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc s 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h0.trans h.1.le,h.2⟩⟩
  simp [Measure.real,uniformTime,Measure.restrict_apply,he,Real.volume_Ioc,h1]

theorem firstBefore_section {n : ℕ} (D : Finset (Fin n)) (i : Fin n) (hi : i ∉ D)
    (s : ℝ) :
    {x | Function.update x i s ∈ firstBefore D i} =
      Set.univ.pi (fun j => if j ∈ D then Set.Ioi s else Set.univ) := by
  classical
  ext x
  simp only [firstBefore,Set.mem_ofPred_eq,Function.update_self,Set.mem_univ_pi]
  constructor
  · intro h j
    by_cases hj : j ∈ D
    · have hji : j ≠ i := by rintro rfl; exact hi hj
      simpa [hj,Function.update_of_ne hji] using h j hj
    · simp [hj]
  · intro h j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simpa [hj,Function.update_of_ne hji] using h j

theorem firstBefore_slice_probability {n : ℕ} (D : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ D) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (arrivalLaw n).real {x | Function.update x i s ∈ firstBefore D i} = (1-s)^D.card := by
  classical
  rw [firstBefore_section D i hi s,arrival_eq_pi]
  unfold Measure.real
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  have hp : (∏ j : Fin n, (uniformTime (if j ∈ D then Set.Ioi s else Set.univ)).toReal) =
      ∏ j : Fin n, if j ∈ D then 1-s else 1 := by
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hd : j ∈ D
    · simpa only [if_pos hd,Measure.real] using uniform_later s h0 h1
    · simp [hd]
  rw [hp]
  simp

theorem integral_one_sub_pow (m : ℕ) :
    (∫ s in (0:ℝ)..1, (1-s)^m) = 1 / ((m:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^m) 1]
  simp [integral_pow]

theorem firstBefore_probability {n : ℕ} (D : Finset (Fin n)) (i : Fin n) (hi : i ∉ D) :
    (arrivalLaw n).real (firstBefore D i) = 1 / ((D.card:ℝ)+1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [arrival_resampling_real i _ (firstBefore_measurable D i)]
    have he : (∫ s, (arrivalLaw (n+1)).real {x | Function.update x i s ∈ firstBefore D i} ∂uniformTime) =
        ∫ s in Set.Icc (0:ℝ) 1, (1-s)^D.card := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact firstBefore_slice_probability D i hi s hs.1 hs.2
    rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact integral_one_sub_pow D.card

theorem firstBefore_hired {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat : Fin n)
    {t : Fin n → ℝ} (h : t ∈ firstBefore (Mset theta v vhat) ihat) :
    Hired theta tau v vhat ihat t ihat := by
  have hn : ¬ SecretaryAt theta v vhat t ihat := by
    rintro ⟨j,hj,hd⟩
    exact not_lt_of_ge hj (h j (by simp [Mset,hd]))
  refine ⟨Or.inl ⟨hn,rfl⟩,?_⟩
  intro j hj hstop
  rcases hstop with ⟨_,rfl⟩ | ⟨hs,_,_⟩
  · exact lt_irrefl _ hj
  · obtain ⟨k,hk,hd⟩ := hs
    exact hn ⟨k,hk.trans hj.le,hd⟩

theorem prediction_hiring_lower {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat : Fin n) (hh : ¬ Deviates theta v vhat ihat) :
    1 / (((Mset theta v vhat).card:ℝ)+1) ≤
      (arrivalLaw n).real {t | Hired theta tau v vhat ihat t ihat} := by
  letI := arrival_probability n
  rw [← firstBefore_probability (Mset theta v vhat) ihat (by simpa [Mset] using hh)]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ ht => firstBefore_hired theta tau v vhat ihat ht)

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators
open Classical

theorem secretaryAt_measurable {n : ℕ} (theta : ℝ) (v vhat : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {t | SecretaryAt theta v vhat t i} := by
  simp only [SecretaryAt,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)).inter
    (MeasurableSet.const (Deviates theta v vhat j))

theorem stops_measurable {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat i : Fin n) :
    MeasurableSet {t | Stops theta tau v vhat ihat t i} :=
  ((secretaryAt_measurable theta v vhat i).compl.inter (MeasurableSet.const (i=ihat))).union
    ((secretaryAt_measurable theta v vhat i).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter (bestSoFar_measurable v i)))

theorem hired_measurable {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat i : Fin n) :
    MeasurableSet {t | Hired theta tau v vhat ihat t i} := by
  have hm : MeasurableSet {t : Fin n → ℝ | ∀ j, t j < t i → ¬ Stops theta tau v vhat ihat t j} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).imp
      (stops_measurable theta tau v vhat ihat j).compl
  exact (stops_measurable theta tau v vhat ihat i).inter hm

theorem hired_reward_integrable {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat i : Fin n) :
    Integrable (fun t => if Hired theta tau v vhat ihat t i then v i else 0) (arrivalLaw n) := by
  classical
  letI := arrival_probability n
  have he : (fun t => if Hired theta tau v vhat ihat t i then v i else 0) =
      {t | Hired theta tau v vhat ihat t i}.indicator (fun _ => v i) := by
    funext t
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  rw [he]
  exact (integrable_const (v i) : Integrable (fun _ : Fin n → ℝ => v i) (arrivalLaw n)).indicator
    (hired_measurable theta tau v vhat ihat i)

theorem expected_reward_sum {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat : Fin n) :
    expectedValue theta tau v vhat ihat =
      ∑ i, (arrivalLaw n).real {t | Hired theta tau v vhat ihat t i} * v i := by
  classical
  unfold expectedValue algValue
  rw [integral_finsetSum _ (fun i _ => hired_reward_integrable theta tau v vhat ihat i)]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [Set.indicator,Set.mem_ofPred_eq,smul_eq_mul] using
    integral_indicator_const (μ := arrivalLaw n) (v i) (hired_measurable theta tau v vhat ihat i)

theorem expected_reward_single_lower {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat i : Fin n) (hv : ∀ j, 0 ≤ v j) :
    (arrivalLaw n).real {t | Hired theta tau v vhat ihat t i} * v i ≤
      expectedValue theta tau v vhat ihat := by
  rw [expected_reward_sum]
  exact Finset.single_le_sum
    (f := fun k => (arrivalLaw n).real {t | Hired theta tau v vhat ihat t k} * v k)
    (fun j _ => mul_nonneg measureReal_nonneg (hv j)) (Finset.mem_univ i)

theorem expected_reward_pair_lower {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat i j : Fin n) (hij : i ≠ j) (hv : ∀ k, 0 ≤ v k) :
    (arrivalLaw n).real {t | Hired theta tau v vhat ihat t i} * v i +
      (arrivalLaw n).real {t | Hired theta tau v vhat ihat t j} * v j ≤
      expectedValue theta tau v vhat ihat := by
  classical
  rw [expected_reward_sum]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset (Fin n))) (t := Finset.univ)
    (f := fun k => (arrivalLaw n).real {t | Hired theta tau v vhat ihat t k} * v k)
    (Finset.subset_univ _) (fun k _ _ => mul_nonneg measureReal_nonneg (hv k))
  simpa [hij] using h

theorem prediction_expected_lower {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat : Fin n) (hv : ∀ j, 0 ≤ v j) (hh : ¬ Deviates theta v vhat ihat) :
    v ihat / (((Mset theta v vhat).card:ℝ)+1) ≤ expectedValue theta tau v vhat ihat := by
  have h := mul_le_mul_of_nonneg_right (prediction_hiring_lower theta tau v vhat ihat hh) (hv ihat)
  calc
    _ ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t ihat} * v ihat := by
      simpa [div_eq_mul_inv,mul_comm] using h
    _ ≤ _ := expected_reward_single_lower theta tau v vhat ihat ihat hv

theorem both_deviate_expected_lower {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (hv : ∀ j, 0 ≤ v j) (h0 : 0 < tau) (h1 : tau ≤ 1)
    (hs : ∀ j, j ≠ istar → Beats v istar j)
    (hd : Deviates theta v vhat istar) (hhat : Deviates theta v vhat ihat) :
    (tau * Real.log (1/tau)) * v istar ≤ expectedValue theta tau v vhat ihat :=
  (mul_le_mul_of_nonneg_right
    (case_iii_complete theta tau v vhat ihat istar h0 h1 hs hd hhat) (hv istar)).trans
    (expected_reward_single_lower theta tau v vhat ihat istar hv)

/-- The remaining case(vi) obligation is the secretary-mode probability for the true best. -/
theorem case_vi_of_best_probability {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (hv : ∀ j, 0 ≤ v j) (htheta : 0 ≤ theta)
    (hneq : ihat ≠ istar) (hpred : vhat istar ≤ vhat ihat)
    (hh : ¬ Deviates theta v vhat ihat) (hs : ¬ Deviates theta v vhat istar)
    (q : ℝ) (hq : q ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar}) :
    (1 / (((Mset theta v vhat).card:ℝ)+1) * ((1-theta)/(1+theta)) + q) * v istar ≤
      expectedValue theta tau v vhat ihat := by
  have hc := two_candidate_consistency theta v vhat ihat istar htheta hpred hh hs
  have hinv : 0 ≤ 1 / (((Mset theta v vhat).card:ℝ)+1) := by positivity
  have hhiring := prediction_hiring_lower theta tau v vhat ihat hh
  have ha := (mul_le_mul_of_nonneg_left hc hinv).trans
    (mul_le_mul_of_nonneg_right hhiring (hv ihat))
  have hb := mul_le_mul_of_nonneg_right hq (hv istar)
  have hp := expected_reward_pair_lower theta tau v vhat ihat ihat istar hneq hv
  nlinarith

end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators
open Classical

noncomputable def lateSet {n : ℕ} (D : Finset (Fin n)) (s : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun j => if j∈D then Set.Ioi s else Set.univ)

theorem lateSet_measurable {n : ℕ} (D : Finset (Fin n)) (s : ℝ) : MeasurableSet (lateSet D s) := by
  apply MeasurableSet.univ_pi
  intro j
  split_ifs <;> measurability

theorem box_late_inter {n : ℕ} (tau s : ℝ) (j : Fin n) (B D : Finset (Fin n))
    (hs : 0 ≤ s) (ht : tau<s) :
    winnerBox tau s j B ∩ lateSet D s =
      if j∈D then ∅ else winnerBox tau s j (B∪D) := by
  by_cases hj : j∈D
  · rw [if_pos hj]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hb := (Set.mem_univ_pi.mp hx.1) j
    have hl := (Set.mem_univ_pi.mp hx.2) j
    simp only [ite_true,hj,Set.mem_Ioi] at hl
    have hb' : x j ≤ tau := by simpa using hb.2
    exact not_lt_of_ge hb' (ht.trans hl)
  · rw [if_neg hj]
    ext x
    constructor
    · intro hx
      apply Set.mem_univ_pi.mpr
      intro k
      have hb := (Set.mem_univ_pi.mp hx.1) k
      have hl := (Set.mem_univ_pi.mp hx.2) k
      change (if k∈B∪D then s else 0)<x k ∧ x k≤(if k=j then tau else 1)
      constructor
      · by_cases hk : k∈D
        · simpa [hk] using hl
        · simpa [hk] using hb.1
      · exact hb.2
    · intro hx
      constructor
      · apply Set.mem_univ_pi.mpr
        intro k
        have hb := (Set.mem_univ_pi.mp hx) k
        change (if k∈B then s else 0)<x k ∧ x k≤(if k=j then tau else 1)
        refine ⟨?_,hb.2⟩
        by_cases hk : k∈B
        · simpa [hk] using hb.1
        · by_cases hd : k∈D
          · have hl : s<x k := by simpa [hk,hd] using hb.1
            simpa [hk] using hs.trans_lt hl
          · simpa [hk,hd] using hb.1
      · apply Set.mem_univ_pi.mpr
        intro k
        by_cases hk : k∈D
        · have hb := (Set.mem_univ_pi.mp hx) k
          simpa [hk] using hb.1
        · simp [hk]

theorem active_box_probability {n : ℕ} (tau s : ℝ) (j : Fin n) (B D : Finset (Fin n))
    (hjB : j∉B) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hts : tau<s) :
    (arrivalLaw n).real (winnerBox tau s j B \ lateSet D s) =
      tau*((1-s)^B.card-(if j∈D then 0 else (1-s)^(B∪D).card)) := by
  letI := arrival_probability n
  have hd := measureReal_sdiff_add_inter (μ := arrivalLaw n)
    (s := winnerBox tau s j B) (t := lateSet D s) (lateSet_measurable D s)
  rw [box_late_inter tau s j B D hs0 hts,winnerBox_probability tau s j B hjB ht0 ht1 hs0 hs1] at hd
  by_cases hjD : j∈D
  · simp only [if_pos hjD,measureReal_empty,add_zero] at hd ⊢
    simpa using hd
  · rw [if_neg hjD,winnerBox_probability tau s j (B∪D) (by simp [hjB,hjD]) ht0 ht1 hs0 hs1] at hd
    rw [if_neg hjD]
    linarith
end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred.Controls
open SecretaryPred.LearnedDynkin MeasureTheory

 theorem firstBefore_self_empty {n : ℕ} (D : Finset (Fin n)) (i : Fin n) (hi : i ∈ D) :
    firstBefore D i = ∅ := by
  ext t
  simp only [firstBefore,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
  intro h
  exact lt_irrefl _ (h i hi)

 theorem firstBefore_empty_probability {n : ℕ} (i : Fin n) :
    (arrivalLaw n).real (firstBefore ∅ i) = 1 := by
  simpa using firstBefore_probability ∅ i (by simp)

 theorem one_competitor_probability :
    (arrivalLaw 2).real (firstBefore ({1} : Finset (Fin 2)) 0) = 1/2 := by
  have h := firstBefore_probability ({1} : Finset (Fin 2)) 0 (by decide)
  norm_num at h
  exact h

 theorem equal_arrivals_not_first (t : Fin 2 → ℝ) (ht : t 0 = t 1) :
    t ∉ firstBefore ({1} : Finset (Fin 2)) 0 := by
  intro h
  exact lt_irrefl _ (ht ▸ h 1 (by simp))

 theorem prediction_hired_at_one_iff {n : ℕ} (theta : ℝ) (v vhat : Fin n → ℝ)
    (ihat : Fin n) (t : Fin n → ℝ) (ht : ∀ i,t i ≤ 1) :
    Hired theta 1 v vhat ihat t ihat ↔ t ∈ firstBefore (Mset theta v vhat) ihat := by
  constructor
  · intro hh j hj
    have hd : Deviates theta v vhat j := by simpa [Mset] using hj
    rcases hh.1 with ⟨hn,_⟩ | ⟨_,hbad,_⟩
    · exact lt_of_not_ge (fun hle => hn ⟨j,hle,hd⟩)
    · exact False.elim (not_lt_of_ge (ht ihat) hbad)
  · exact firstBefore_hired theta 1 v vhat ihat

end Queelius.SecretaryPred.Controls

end

section
set_option maxHeartbeats 800000
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators
open Classical

noncomputable def activatedSuccess {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (D : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {t | classicalSuccess tau v istar t} \ firstBefore D istar

theorem activatedSuccess_measurable {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (D : Finset (Fin n)) : MeasurableSet (activatedSuccess tau v istar D) :=
  (classical_measurable tau v istar).diff (firstBefore_measurable D istar)

theorem active_weight_sum {n : ℕ} (v : Fin n → ℝ) (istar : Fin n) (D : Finset (Fin n))
    (hD : istar ∉ D) (tau q : ℝ) :
    (∑ j ∈ Finset.univ.erase istar,
      tau*(q^(betterOthers v istar j).card-(if j∈D then 0 else q^((betterOthers v istar j)∪D).card)))=
      tau*∑ k ∈ Finset.range D.card,q^k := by
  have hdsub : D ⊆ Finset.univ.erase istar := by
    intro j hj
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact fun h => hD (h ▸ hj)
  have hdcard : D.card ≤ n-1 := by simpa using Finset.card_le_card hdsub
  have hr : (∑ j ∈ Finset.univ.erase istar,q^(betterOthers v istar j).card)=
      ∑ k ∈ Finset.range (n-1),q^k := by
    rw [Finset.sum_subtype (p := fun j : Fin n => j ≠ istar) (Finset.univ.erase istar) (fun j => by simp) (fun j => q^(betterOthers v istar j).card)]
    exact rank_power_sum v istar q
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,hr,late_rank_sum v istar D hD]
  have hg : (∑ k ∈ Finset.range (n-1),q^k)=
      (∑ k ∈ Finset.range D.card,q^k)+q^D.card*∑ k ∈ Finset.range (n-1-D.card),q^k := by
    calc
      _ = ∑ k ∈ Finset.range (D.card+(n-1-D.card)),q^k := by rw [Nat.add_sub_of_le hdcard]
      _ = _ := by rw [Finset.sum_range_add]; simp [pow_add,Finset.mul_sum]
  rw [hg]
  ring

theorem activated_slice_lower {n : ℕ} (tau s : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (D : Finset (Fin n)) (hD : istar ∉ D) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1)
    (hts : tau<s) (hs1 : s ≤ 1) :
    tau*∑ k ∈ Finset.range D.card,(1-s)^k ≤
      (arrivalLaw n).real {x | Function.update x istar s ∈ activatedSuccess tau v istar D} := by
  letI := arrival_probability n
  let O := Finset.univ.erase istar
  let B : O → Set (Fin n → ℝ) := fun j => winnerBox tau s j (betterOthers v istar j) \ lateSet D s
  have hmeas (j : O) : MeasurableSet (B j) :=
    (winnerBox_measurable tau s j.val (betterOthers v istar j.val)).diff (lateSet_measurable D s)
  have hd : Pairwise (fun j k : O => Disjoint (B j) (B k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hxj hxk
    have hj : j.val≠istar := (Finset.mem_erase.mp j.property).1
    have hk : k.val≠istar := (Finset.mem_erase.mp k.property).1
    have hjk' : j.val≠k.val := fun h => hjk (Subtype.ext h)
    exact (Set.disjoint_left.mp (winner_disjoint tau v istar hjk'))
      (box_update_winner hj hts hxj.1) (box_update_winner hk hts hxk.1)
  have hb : (∑ j : O,(arrivalLaw n).real (B j)) ≤
      (arrivalLaw n).real {x | Function.update x istar s ∈ activatedSuccess tau v istar D} := by
    rw [←measureReal_iUnion_fintype hd hmeas]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    refine ⟨cutoffWinner_success (box_update_winner (Finset.mem_erase.mp j.property).1 hts hj.1),?_⟩
    intro hl
    apply hj.2
    have he := firstBefore_section D istar hD s
    exact (Set.ext_iff.mp he x).mp hl
  have he (j : O) : (arrivalLaw n).real (B j)=
      tau*((1-s)^(betterOthers v istar j).card-
        (if j.val∈D then 0 else (1-s)^((betterOthers v istar j)∪D).card)) :=
    active_box_probability tau s j.val (betterOthers v istar j.val) D (self_not_betterOthers v istar j) ht0 ht1
      (ht0.trans hts.le) hs1 hts
  have hsum : (∑ j : O,(arrivalLaw n).real (B j)) =
      ∑ j : O,tau*((1-s)^(betterOthers v istar j).card-
        (if j.val∈D then 0 else (1-s)^((betterOthers v istar j)∪D).card)) :=
    Finset.sum_congr rfl (fun j _ => he j)
  rw [hsum] at hb
  rw [Finset.sum_coe_sort O (fun j => tau*((1-s)^(betterOthers v istar j).card-
    (if j∈D then 0 else (1-s)^((betterOthers v istar j)∪D).card)))] at hb
  rw [active_weight_sum v istar D hD] at hb
  exact hb

theorem geometric_integral (tau : ℝ) (m : ℕ) :
    (∫ s in tau..1, ∑ k ∈ Finset.range m,(1-s)^k)=Numerics.positiveSum m tau := by
  rw [intervalIntegral.integral_finsetSum (f := fun k (s : ℝ) => (1-s)^k)
    (fun k _ => (by fun_prop : Continuous (fun s : ℝ => (1-s)^k)).intervalIntegrable _ _)]
  unfold Numerics.positiveSum
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) 1,integral_pow]
  simp

theorem activated_probability {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n)
    (D : Finset (Fin n)) (hD : istar ∉ D) (ht0 : 0<tau) (ht1 : tau ≤ 1) :
    tau*Numerics.altSum D.card tau ≤ (arrivalLaw n).real (activatedSuccess tau v istar D) := by
  cases n with
  | zero => exact Fin.elim0 istar
  | succ n =>
    rw [Numerics.altSum_eq_positiveSum D.card tau ht0 ht1,←geometric_integral,
      ←intervalIntegral.integral_const_mul]
    apply integral_slice_lower istar _ (activatedSuccess_measurable tau v istar D) tau ht0.le ht1 _ (by fun_prop)
    intro s hs
    exact activated_slice_lower tau s v istar D hD ht0.le ht1 hs.1 hs.2
end Queelius.SecretaryPred

end

section
namespace Queelius.SecretaryPred
open SecretaryPred.LearnedDynkin MeasureTheory
open scoped BigOperators

theorem activated_hired {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (hs : ∀ j,j≠istar → Beats v istar j)
    (hmode : ihat=istar ∨ Deviates theta v vhat ihat) {t : Fin n → ℝ}
    (ht : t ∈ activatedSuccess tau v istar (Mset theta v vhat)) :
    Hired theta tau v vhat ihat t istar := by
  have ha : SecretaryAt theta v vhat t istar := by
    by_contra hn
    apply ht.2
    intro j hj
    have hd : Deviates theta v vhat j := by simpa [Mset] using hj
    exact lt_of_not_ge (fun hjt => hn ⟨j,hjt,hd⟩)
  refine ⟨Or.inr ⟨ha,ht.1.1,best_star hs t⟩,?_⟩
  intro j hj hstop
  rcases hstop with ⟨hn,rfl⟩ | ⟨_,hcut,hbest⟩
  · rcases hmode with he | hd
    · exact (ne_of_lt hj) (congrArg t he)
    · exact hn ⟨j,le_rfl,hd⟩
  · exact ht.1.2 j hcut hj hbest

theorem case_iv_complete {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (ihat istar : Fin n) (h0 : 0<tau) (h1 : tau ≤ 1)
    (hs : ∀ j,j≠istar → Beats v istar j)
    (hhat : Deviates theta v vhat ihat) (hstar : ¬ Deviates theta v vhat istar) :
    tau*Numerics.altSum (Mset theta v vhat).card tau ≤
      (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} := by
  letI := arrival_probability n
  apply (activated_probability tau v istar (Mset theta v vhat) (by simpa [Mset] using hstar) h0 h1).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro t ht
  exact activated_hired theta tau v vhat ihat istar hs (Or.inr hhat) ht

theorem case_ii_complete {n : ℕ} (theta tau : ℝ) (v vhat : Fin n → ℝ)
    (istar : Fin n) (h0 : 0<tau) (h1 : tau ≤ 1)
    (hs : ∀ j,j≠istar → Beats v istar j) (hstar : ¬ Deviates theta v vhat istar) :
    1/(((Mset theta v vhat).card:ℝ)+1)+tau*Numerics.altSum (Mset theta v vhat).card tau ≤
      (arrivalLaw n).real {t | Hired theta tau v vhat istar t istar} := by
  letI := arrival_probability n
  have hd : istar ∉ Mset theta v vhat := by simpa [Mset] using hstar
  rw [←firstBefore_probability (Mset theta v vhat) istar hd]
  apply (add_le_add le_rfl (activated_probability tau v istar (Mset theta v vhat) hd h0 h1)).trans
  have hdis : Disjoint (firstBefore (Mset theta v vhat) istar)
      (activatedSuccess tau v istar (Mset theta v vhat)) := Set.disjoint_sdiff_right
  rw [←measureReal_union hdis (activatedSuccess_measurable _ _ _ _)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro t ht
  rcases ht with ht | ht
  · exact firstBefore_hired theta tau v vhat istar ht
  · exact activated_hired theta tau v vhat istar istar hs (Or.inl rfl) ht
end Queelius.SecretaryPred

end

section
namespace SecretaryPred.LearnedDynkin

theorem case_ii (n : ℕ) (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat istar : Fin n)
    (hv : ∀ i, 0 ≤ v i) (hvhat : ∀ i, 0 ≤ vhat i) (hihat : ∀ j, vhat j ≤ vhat ihat)
    (histar : ∀ j, j ≠ istar → Beats v istar j)
    (htheta : 0 ≤ theta) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hcase : ihat = istar) (hstarM : ¬ Deviates theta v vhat istar)
    (hMne : (Mset theta v vhat).Nonempty) (m : ℕ) (hm : (Mset theta v vhat).card = m) :
    1 / ((m : ℝ) + 1) +
        tau * ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) * (1 - tau ^ k) / (k : ℝ)
      ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} := by
  subst ihat
  simpa only [←hm,Queelius.SecretaryPred.Numerics.altSum] using
    Queelius.SecretaryPred.case_ii_complete theta tau v vhat istar htau0 htau1.le histar hstarM

end SecretaryPred.LearnedDynkin

open SecretaryPred.LearnedDynkin

theorem submission_primary_solution (n : ℕ) (theta tau : ℝ) (v vhat : Fin n → ℝ) (ihat istar : Fin n)
    (hv : ∀ i, 0 ≤ v i) (hvhat : ∀ i, 0 ≤ vhat i) (hihat : ∀ j, vhat j ≤ vhat ihat)
    (histar : ∀ j, j ≠ istar → Beats v istar j)
    (htheta : 0 ≤ theta) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hcase : ihat ≠ istar) (hhatM : Deviates theta v vhat ihat)
    (hstarM : ¬ Deviates theta v vhat istar) (m : ℕ) (hm : (Mset theta v vhat).card = m) :
    tau * ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) * (1 - tau ^ k) / (k : ℝ)
      ≤ (arrivalLaw n).real {t | Hired theta tau v vhat ihat t istar} := by
  simpa only [←hm,Queelius.SecretaryPred.Numerics.altSum] using
    Queelius.SecretaryPred.case_iv_complete theta tau v vhat ihat istar htau0 htau1.le histar hhatM hstarM



end

section
namespace Queelius.SecretaryPred.Controls
open SecretaryPred.LearnedDynkin Queelius.SecretaryPred MeasureTheory

theorem empty_deviations_no_activation {n : ℕ} (tau : ℝ) (v : Fin n → ℝ) (istar : Fin n) :
    activatedSuccess tau v istar ∅=∅ := by
  ext t
  simp [activatedSuccess,firstBefore]

theorem classical_bound_invalid_without_activation {n : ℕ} (tau : ℝ) (v : Fin n → ℝ)
    (istar : Fin n) (ht0 : 0<tau) (ht1 : tau<1) :
    ¬ tau*Real.log (1/tau) ≤ (arrivalLaw n).real (activatedSuccess tau v istar ∅) := by
  rw [empty_deviations_no_activation,measureReal_empty]
  apply not_le.mpr
  apply mul_pos ht0
  apply Real.log_pos
  exact (one_lt_div ht0).mpr ht1
end Queelius.SecretaryPred.Controls

end


theorem solution : (
  ∀ (n : Nat) (theta tau : Real) (v vhat : Fin n → Real) (ihat istar : Fin n),
    (∀ (i : Fin n), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (v i)) →
      (∀ (i : Fin n),
          @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (vhat i)) →
        (∀ (j : Fin n), @LE.le Real Real.instLE (vhat j) (vhat ihat)) →
          (∀ (j : Fin n), @Ne (Fin n) j istar → @SecretaryPred.LearnedDynkin.Beats n v istar j) →
            @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) theta →
              @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tau →
                @LT.lt Real Real.instLT tau (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) →
                  @Eq (Fin n) ihat istar →
                    Not (@SecretaryPred.LearnedDynkin.Deviates n theta v vhat istar) →
                      @Finset.Nonempty (Fin n) (@SecretaryPred.LearnedDynkin.Mset n theta v vhat) →
                        ∀ (m : Nat),
                          @Eq Nat (@Finset.card (Fin n) (@SecretaryPred.LearnedDynkin.Mset n theta v vhat)) m →
                            @LE.le Real Real.instLE
                              (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
                                (@HDiv.hDiv Real Real Real
                                  (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
                                  (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
                                  (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
                                    (@Nat.cast Real Real.instNatCast m)
                                    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
                                (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tau
                                  (@Finset.sum Nat Real Real.instAddCommMonoid
                                    (@Finset.Icc Nat Nat.instPreorder Nat.instLocallyFiniteOrder
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) m)
                                    fun (k : Nat) =>
                                    @HDiv.hDiv Real Real Real
                                      (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
                                      (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                        (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                          (@Nat.cast Real Real.instNatCast (Nat.choose m k))
                                          (@HPow.hPow Real Nat Real
                                            (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
                                            (@Neg.neg Real Real.instNeg
                                              (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
                                            (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) k
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                        (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
                                          (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
                                          (@HPow.hPow Real Nat Real
                                            (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
                                            tau k)))
                                      (@Nat.cast Real Real.instNatCast k))))
                              (@MeasureTheory.Measure.real (Fin n → Real)
                                (@MeasurableSpace.pi (Fin n) (fun (a : Fin n) => Real) fun (a : Fin n) =>
                                  Real.measurableSpace)
                                (SecretaryPred.LearnedDynkin.arrivalLaw n)
                                (@Set.ofPred (Fin n → Real) fun (t : Fin n → Real) =>
                                  @SecretaryPred.LearnedDynkin.Hired n theta tau v vhat ihat t istar))
) := @SecretaryPred.LearnedDynkin.case_ii
