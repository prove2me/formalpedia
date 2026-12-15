-- Prove2me | solution 1 for ImpactInvesting.OmittedFactor.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:33:34.216422+00:00
-- url     : https://prove2.me/submissions/471b4ba5-26cf-472a-94a8-e86b7cace3dc

import Mathlib
import Definitions.hex_9c.hex_94.Def_ImpactInvesting_Portfolio_OrderStat
import Definitions.hex_8a.hex_dd.Def_ImpactInvesting_OmittedFactor_Setting

open MeasureTheory ProbabilityTheory

namespace E20
open ImpactInvesting.OmittedFactor
set_option linter.unusedSectionVars false

section
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

noncomputable def Bm (X : Fin N → Ω → ℝ) : Ω → ℝ := fun ω => (1 / (N : ℝ)) * ∑ j, X j ω

lemma memLp_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (i : Fin N) :
    MemLp (X i) 2 P := (hA2.gaussian.fst.eval i).memLp_two

lemma memLp_lam (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (i : Fin N) :
    MemLp (lam i) 2 P := (hA2.gaussian.snd.eval i).memLp_two

lemma memLp_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) :
    MemLp (Bm X) 2 P := by
  unfold Bm
  exact (memLp_finsetSum _ (fun i _ => memLp_X hA2 i)).const_mul _

lemma cov_XX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[X j, X m; P] = ρx + (1 - ρx) * (if j = m then 1 else 0) := by
  by_cases h : j = m
  · subst h; rw [covariance_self (memLp_X hA2 j).aemeasurable, hA2.var_X]; simp
  · rw [hA2.cov_X_X j m h]; simp [h]

lemma cov_lX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[lam j, X m; P] = σlam * (ρxlamt + (ρxlam - ρxlamt) * (if j = m then 1 else 0)) := by
  rw [covariance_comm]
  by_cases h : j = m
  · subst h; rw [hA2.cov_X_lam]; simp; ring
  · rw [hA2.cov_X_lam_cross m j (Ne.symm h)]; simp [h]; ring

lemma cov_Xl (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[X j, lam m; P] = σlam * (ρxlamt + (ρxlam - ρxlamt) * (if m = j then 1 else 0)) := by
  rw [covariance_comm]; exact cov_lX hA2 m j

lemma cov_ll (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[lam j, lam m; P] = σlam ^ 2 * (ρlam + (1 - ρlam) * (if j = m then 1 else 0)) := by
  by_cases h : j = m
  · subst h; rw [covariance_self (memLp_lam hA2 j).aemeasurable, hA2.var_lam]; simp
  · rw [hA2.cov_lam_lam j m h]; simp [h]; ring

lemma cov_B_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (m : Fin N) :
    cov[Bm X, X m; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  unfold Bm
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_X hA2 m)]
  simp_rw [cov_XX hA2]
  simp [Finset.sum_add_distrib]
  ring_nf
  simp

lemma cov_X_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (m : Fin N) :
    cov[X m, Bm X; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  rw [covariance_comm]; exact cov_B_X hA2 m

lemma cov_B_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hN : 0 < N) :
    cov[Bm X, Bm X; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  show cov[fun ω => (1 / (N : ℝ)) * ∑ j, X j ω, Bm X; P] = _
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_B hA2)]
  simp_rw [cov_X_B hA2]
  simp
  field_simp
  simp

lemma cov_lam_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (k : Fin N) :
    cov[lam k, Bm X; P] = σlam * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt) := by
  rw [covariance_comm]
  unfold Bm
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_lam hA2 k)]
  simp_rw [cov_Xl hA2]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
  ring


noncomputable def Rr (a b σ : ℝ) (X lam : Fin N → Ω → ℝ) (k : Fin N) : Ω → ℝ :=
  fun ω => lam k ω - a * σ * X k ω - b * σ * Bm X ω

lemma memLp_R (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b σ : ℝ) (k : Fin N) :
    MemLp (Rr a b σ X lam k) 2 P := by
  unfold Rr
  exact ((memLp_lam hA2 k).sub ((memLp_X hA2 k).const_mul _)).sub ((memLp_B hA2).const_mul _)

lemma cov_R_left (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b σ : ℝ) (k : Fin N)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    cov[Rr a b σ X lam k, Y; P] = cov[lam k, Y; P] - a * σ * cov[X k, Y; P]
      - b * σ * cov[Bm X, Y; P] := by
  unfold Rr
  have h3 := covariance_fun_sub_left (X := fun ω => lam k ω - a * σ * X k ω)
    (Y := fun ω => b * σ * Bm X ω) (Z := Y) (μ := P)
    ((memLp_lam hA2 k).sub ((memLp_X hA2 k).const_mul (a * σ)))
    ((memLp_B hA2).const_mul (b * σ)) hY
  have h4 := covariance_fun_sub_left (X := lam k)
    (Y := fun ω => a * σ * X k ω) (Z := Y) (μ := P)
    (memLp_lam hA2 k) ((memLp_X hA2 k).const_mul (a * σ)) hY
  rw [h3, h4, covariance_const_mul_left, covariance_const_mul_left]

lemma cov_R_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k m : Fin N) :
    cov[Rr a b σlam X lam k, X m; P] = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [cov_R_left hA2 a b σlam k (memLp_X hA2 m), cov_lX hA2, cov_XX hA2, cov_B_X hA2]
  have e : b * (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) = ρxlam - a := by
    field_simp; linear_combination h2
  by_cases h : k = m
  · simp only [h, if_true]
    linear_combination (-σlam) * e
  · simp only [h, if_false]
    linear_combination (-σlam) * e + σlam * h1

lemma cov_R_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k : Fin N) :
    cov[Rr a b σlam X lam k, Bm X; P] = 0 := by
  rw [covariance_comm]
  show cov[fun ω => (1 / (N : ℝ)) * ∑ j, X j ω, Rr a b σlam X lam k; P] = 0
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_R hA2 a b σlam k)]
  simp [covariance_comm (X _), cov_R_X hA2 a b hN h1 h2]

lemma cov_R_R (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k l : Fin N) :
    cov[Rr a b σlam X lam k, Rr a b σlam X lam l; P] =
      σlam ^ 2 * (ρlam - a * ρxlamt - b * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt))
      + σlam ^ 2 * ((1 - ρlam) - a * (ρxlam - ρxlamt)) * (if k = l then 1 else 0) := by
  have e1 : cov[Rr a b σlam X lam k, Rr a b σlam X lam l; P]
      = cov[lam l, Rr a b σlam X lam k; P] := by
    rw [covariance_comm, cov_R_left hA2 a b σlam l (memLp_R hA2 a b σlam k)]
    rw [covariance_comm (X l), covariance_comm (Bm X), cov_R_X hA2 a b hN h1 h2,
      cov_R_B hA2 a b hN h1 h2]
    simp
  rw [e1, covariance_comm, cov_R_left hA2 a b σlam k (memLp_lam hA2 l), cov_ll hA2, cov_Xl hA2,
    covariance_comm (Bm X), cov_lam_B hA2]
  have : (if l = k then (1:ℝ) else 0) = if k = l then 1 else 0 := by
    by_cases h : k = l <;> simp [h, eq_comm]
  rw [this]
  ring

lemma hS_zero (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hN : 0 < N)
    (hd : 1 + ((N : ℝ) - 1) * ρx = 0) : ρxlam + ((N : ℝ) - 1) * ρxlamt = 0 := by
  set Z : Ω → ℝ := fun ω => ∑ j, X j ω with hZ
  have hZm : MemLp Z 2 P := memLp_finsetSum _ (fun i _ => memLp_X hA2 i)
  have hcXZ : ∀ j, cov[X j, Z; P] = 1 + ((N : ℝ) - 1) * ρx := by
    intro j
    rw [hZ, covariance_fun_sum_right (fun i => memLp_X hA2 i) (memLp_X hA2 j)]
    simp_rw [cov_XX hA2]
    simp [Finset.sum_add_distrib]
    ring
  have hvar : Var[Z; P] = 0 := by
    rw [← covariance_self hZm.aemeasurable, hZ]
    rw [covariance_fun_sum_left (fun i => memLp_X hA2 i) hZm]
    simp_rw [hcXZ, hd]; simp
  have hae := ae_eq_integral_of_variance_eq_zero hZm hvar
  have hEZ : P[Z] = 0 := by
    rw [hZ, integral_finsetSum]
    · simp [hA2.mean_X]
    · exact fun i _ => (memLp_X hA2 i).integrable (by simp)
  have hk : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨k⟩ := hk
  have h0 : cov[lam k, Z; P] = 0 := by
    unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with ω hω
    simp [hω, hEZ]
  have h1 : cov[lam k, Z; P] = σlam * (ρxlam + ((N : ℝ) - 1) * ρxlamt) := by
    rw [hZ, covariance_fun_sum_right (fun i => memLp_X hA2 i) (memLp_lam hA2 k)]
    simp_rw [cov_lX hA2]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    left; ring
  rw [h0] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · exact absurd h hσ.ne'
  · exact h

lemma key_b (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1)
    (hN : 0 < N) :
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - rhoAdj ρxlam ρx ρxlamt) := by
  have h1 : rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt := by
    unfold rhoAdj; field_simp [(sub_pos.2 hρx).ne']
  set a := rhoAdj ρxlam ρx ρxlamt
  by_cases hd : 1 + ((N : ℝ) - 1) * ρx = 0
  · have hS := hS_zero hA2 hσ hN hd
    rw [hd, mul_zero]
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have : (N : ℝ) * (ρxlam - a) = 0 := by
      linear_combination hS - ((N : ℝ) - 1) * h1 - a * hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hN'
    · rw [h]; simp
  · rw [sub_mul, div_mul_cancel₀ _ hd]
    linear_combination ((N : ℝ) - 1) * h1

noncomputable def Lmap (N : ℕ) (a b σ : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun i => p.2 i - a * σ * p.1 i - b * σ * ((1 / (N : ℝ)) * ∑ j, p.1 j), p.1)
      map_add' := by
        intro p q
        ext i <;> simp [Finset.sum_add_distrib] <;> ring
      map_smul' := by
        intro c p
        ext i
        · simp
          simp only [← Finset.mul_sum]
          ring
        · simp }

lemma gaussian_RX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) :
    HasGaussianLaw (fun ω => ((fun i => Rr a b σlam X lam i ω), (fun j => X j ω))) P := by
  have := hA2.gaussian.map_fun (Lmap N a b σlam)
  have e : (fun ω => ((fun i => Rr a b σlam X lam i ω), (fun j => X j ω))) =
      fun ω => (Lmap N a b σlam) (fun i => X i ω, fun i => lam i ω) := by
    funext ω
    simp only [Lmap, Rr, Bm]
    ext <;> simp
  rw [e]; exact this

lemma indep_R_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam)
    (hρx : ρx < 1) :
    IndepFun (fun ω i => Rr (rhoAdj ρxlam ρx ρxlamt)
      ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      σlam X lam i ω) (fun ω i => X i ω) P := by
  refine (gaussian_RX hA2 _ _).indepFun_of_covariance_eval fun i j => ?_
  have hN : 0 < N := Fin.pos i
  have h1 : rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt := by
    unfold rhoAdj; field_simp [(sub_pos.2 hρx).ne']
  exact cov_R_X hA2 _ _ hN h1 (key_b hA2 hσ hρx hN) i j

end


lemma sort_sub_const {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    Tuple.sort (fun j => x j - c) = Tuple.sort x := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨fun a b hab => ?_, fun a b hab h => ?_⟩
  · have := (Tuple.monotone_sort x) hab
    simp only [Function.comp] at this ⊢; linarith
  · have := (Tuple.eq_sort_iff.1 rfl : Monotone (x ∘ Tuple.sort x) ∧ ∀ i j, i < j → x (Tuple.sort x i) = x (Tuple.sort x j) → Tuple.sort x i < Tuple.sort x j).2 a b hab (by simpa using h)
    exact this

lemma measurableSet_sort_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {x : Fin N → ℝ | Tuple.sort x = σ} := by
  have : {x : Fin N → ℝ | Tuple.sort x = σ} =
      {x | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)} ∩
      {x | ∀ a b, a < b → x (σ a) = x (σ b) → σ a < σ b} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    rw [eq_comm, Tuple.eq_sort_iff]
    simp [Monotone]
  rw [this]
  refine MeasurableSet.inter ?_ ?_
  · have e : {x : Fin N → ℝ | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)} =
        ⋂ a, ⋂ b, {x | a ≤ b → x (σ a) ≤ x (σ b)} := by ext x; simp
    rw [e]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a ≤ b
    · have : {x : Fin N → ℝ | a ≤ b → x (σ a) ≤ x (σ b)} = {x | x (σ a) ≤ x (σ b)} := by
        ext x; simp [hab]
      rw [this]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · have : {x : Fin N → ℝ | a ≤ b → x (σ a) ≤ x (σ b)} = Set.univ := by
        ext x; simp [hab]
      rw [this]; exact MeasurableSet.univ
  · have e : {x : Fin N → ℝ | ∀ a b, a < b → x (σ a) = x (σ b) → σ a < σ b} =
        ⋂ a, ⋂ b, {x | a < b → x (σ a) = x (σ b) → σ a < σ b} := by ext x; simp
    rw [e]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a < b
    · by_cases hs : σ a < σ b
      · have : {x : Fin N → ℝ | a < b → x (σ a) = x (σ b) → σ a < σ b} = Set.univ := by
          ext x; simp [hs]
        rw [this]; exact MeasurableSet.univ
      · have : {x : Fin N → ℝ | a < b → x (σ a) = x (σ b) → σ a < σ b} =
            {x | x (σ a) = x (σ b)}ᶜ := by
          ext x; simp [hab, hs]
        rw [this]
        exact (measurableSet_eq_fun (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))).compl
    · have : {x : Fin N → ℝ | a < b → x (σ a) = x (σ b) → σ a < σ b} = Set.univ := by
        ext x; simp [hab]
      rw [this]; exact MeasurableSet.univ

noncomputable def ind {N : ℕ} (i k : Fin N) (x : Fin N → ℝ) : ℝ := if Tuple.sort x i = k then 1 else 0

lemma measurable_ind {N : ℕ} (i k : Fin N) : Measurable (ind i k) := by
  unfold ind
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : Fin N → ℝ | Tuple.sort x i = k} = ⋃ σ ∈ {σ : Equiv.Perm (Fin N) | σ i = k}, {x | Tuple.sort x = σ} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ => measurableSet_sort_eq σ

lemma sum_ind {N : ℕ} (i : Fin N) (x : Fin N → ℝ) : ∑ k, ind i k x = 1 := by
  simp [ind]

lemma orderStat_eq_sum {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    ImpactInvesting.Portfolio.orderStat x i = ∑ k, ind i k x * x k := by
  simp [ind, ImpactInvesting.Portfolio.orderStat]

lemma measurable_orderStat {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => ImpactInvesting.Portfolio.orderStat x i) := by
  simp_rw [orderStat_eq_sum]
  exact Finset.measurable_sum (f := fun k (x : Fin N → ℝ) => ind i k x * x k) Finset.univ
    fun k _ => (measurable_ind i k).mul (measurable_pi_apply k)

lemma orderStat_sub_const {N : ℕ} (i : Fin N) (x : Fin N → ℝ) (c : ℝ) :
    ImpactInvesting.Portfolio.orderStat (fun j => x j - c) i = ImpactInvesting.Portfolio.orderStat x i - c := by
  simp [ImpactInvesting.Portfolio.orderStat, sort_sub_const]

section Abs
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Xv Rv : Ω → Fin N → ℝ}

noncomputable def Qf (Xv Rv : Ω → Fin N → ℝ) (m : ℝ) (i : Fin N) : Ω → ℝ :=
  fun ω => ∑ k, ind i k (Xv ω) * (Rv ω k - m)

lemma ind_nonneg {N : ℕ} (i k : Fin N) (x : Fin N → ℝ) : 0 ≤ ind i k x ∧ ind i k x ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma int_mul_indep {g h : (Fin N → ℝ) → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hind : IndepFun Rv Xv P) (hX : AEMeasurable Xv P) (hR : AEMeasurable Rv P) :
    ∫ ω, h (Xv ω) * g (Rv ω) ∂P = (∫ ω, h (Xv ω) ∂P) * ∫ ω, g (Rv ω) ∂P := by
  have := (hind.symm.comp hh hg)
  exact this.integral_fun_mul_eq_mul_integral (hh.comp_aemeasurable hX).aestronglyMeasurable
    (hg.comp_aemeasurable hR).aestronglyMeasurable

lemma memLp_Rc (hR : AEMeasurable Rv P) (k : Fin N) (m : ℝ) (h : MemLp (fun ω => Rv ω k) 2 P) :
    MemLp (fun ω => Rv ω k - m) 2 P := h.sub (memLp_const m)

lemma memLp_ind_mul (hX : AEMeasurable Xv P) (i k : Fin N) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp (fun ω => ind i k (Xv ω) * f ω) 2 P := by
  refine hf.of_le ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((measurable_ind i k).comp_aemeasurable hX).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := ind_nonneg i k (Xv ω)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma memLp_Q (hX : AEMeasurable Xv P) (m : ℝ) (i : Fin N)
    (h : ∀ k, MemLp (fun ω => Rv ω k - m) 2 P) : MemLp (Qf Xv Rv m i) 2 P := by
  unfold Qf
  exact memLp_finsetSum _ fun k _ => memLp_ind_mul hX i k (h k)

lemma int_Q_mul (hind : IndepFun Rv Xv P) (hX : AEMeasurable Xv P) (hR : AEMeasurable Rv P)
    (m : ℝ) (i : Fin N) (hm : ∀ k, ∫ ω, Rv ω k ∂P = m)
    (hmem : ∀ k, MemLp (fun ω => Rv ω k - m) 2 P)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hfm : MemLp (fun ω => f (Xv ω)) 2 P) :
    ∫ ω, Qf Xv Rv m i ω * f (Xv ω) ∂P = 0 := by
  have e : (fun ω => Qf Xv Rv m i ω * f (Xv ω)) =
      fun ω => ∑ k, (ind i k (Xv ω) * f (Xv ω)) * (fun r : Fin N → ℝ => r k - m) (Rv ω) := by
    funext ω; simp only [Qf, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have := int_mul_indep (g := fun r : Fin N → ℝ => r k - m)
      (h := fun x => ind i k x * f x) (by fun_prop) ((measurable_ind i k).mul hf) hind hX hR
    rw [this]
    have h0 : ∫ ω, (Rv ω k - m) ∂P = 0 := by
      have hI : Integrable (fun ω => Rv ω k - m) P := (hmem k).integrable (by simp)
      have hI2 : Integrable (fun ω => Rv ω k) P := by
        have e : (fun ω => Rv ω k) = fun ω => (Rv ω k - m) + m := by ext; ring
        rw [e]; exact hI.add (integrable_const m)
      rw [integral_sub hI2 (integrable_const m)]
      simp [hm k]
    simp [h0]
  · intro k _
    exact ((memLp_ind_mul hX i k hfm).integrable_mul (hmem k))

end Abs

lemma sum_ind_ind {N : ℕ} (i j : Fin N) (x : Fin N → ℝ) (c e : ℝ) :
    ∑ k, ∑ l, ind i k x * ind j l x * (c + e * (if k = l then 1 else 0))
      = c + e * (if i = j then 1 else 0) := by
  have h1 : ∀ k l, ind i k x * ind j l x * (c + e * (if k = l then 1 else 0))
      = c * (ind i k x * ind j l x) + e * ((if k = l then ind i k x * ind j l x else 0)) := by
    intro k l; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sum_ind, mul_one]
  have h2 : ∑ k, ∑ l, (if k = l then ind i k x * ind j l x else 0) = if i = j then 1 else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      have : ∀ k, ind i k x * ind i k x = ind i k x := by
        intro k; unfold ind; split_ifs <;> simp
      simp [this, sum_ind]
    · simp only [hij, if_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold ind
      by_cases h : Tuple.sort x i = k
      · have : Tuple.sort x j ≠ k := by
          intro h'; exact hij ((Tuple.sort x).injective (h.trans h'.symm))
        simp [this]
      · simp [h]
  rw [h2]

section Abs2
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Xv Rv : Ω → Fin N → ℝ}

lemma int_Q_Q (hind : IndepFun Rv Xv P) (hX : AEMeasurable Xv P) (hR : AEMeasurable Rv P)
    (m c e : ℝ) (hmem : ∀ k, MemLp (fun ω => Rv ω k - m) 2 P)
    (hcov : ∀ k l, ∫ ω, (Rv ω k - m) * (Rv ω l - m) ∂P = c + e * (if k = l then 1 else 0))
    (i j : Fin N) :
    ∫ ω, Qf Xv Rv m i ω * Qf Xv Rv m j ω ∂P = c + e * (if i = j then 1 else 0) := by
  have e1 : (fun ω => Qf Xv Rv m i ω * Qf Xv Rv m j ω) =
      fun ω => ∑ k, ∑ l, (ind i k (Xv ω) * ind j l (Xv ω)) *
        (fun r : Fin N → ℝ => (r k - m) * (r l - m)) (Rv ω) := by
    funext ω; simp only [Qf]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ k l, Integrable (fun ω => (ind i k (Xv ω) * ind j l (Xv ω)) *
        (fun r : Fin N → ℝ => (r k - m) * (r l - m)) (Rv ω)) P := by
    intro k l
    have := (memLp_ind_mul hX i k (hmem k)).integrable_mul (memLp_ind_mul hX j l (hmem l))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  rw [e1, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  have e2 : ∀ k, ∫ ω, ∑ l, (ind i k (Xv ω) * ind j l (Xv ω)) *
        (fun r : Fin N → ℝ => (r k - m) * (r l - m)) (Rv ω) ∂P
      = ∑ l, (∫ ω, ind i k (Xv ω) * ind j l (Xv ω) ∂P) * (c + e * (if k = l then 1 else 0)) := by
    intro k
    rw [integral_finsetSum _ fun l _ => hint k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [int_mul_indep (g := fun r : Fin N → ℝ => (r k - m) * (r l - m))
      (h := fun x => ind i k x * ind j l x) (by fun_prop)
      ((measurable_ind i k).mul (measurable_ind j l)) hind hX hR]
    rw [hcov k l]
  simp_rw [e2]
  have e3 : ∀ k l, (∫ ω, ind i k (Xv ω) * ind j l (Xv ω) ∂P) * (c + e * (if k = l then 1 else 0))
      = ∫ ω, ind i k (Xv ω) * ind j l (Xv ω) * (c + e * (if k = l then 1 else 0)) ∂P := by
    intro k l; rw [integral_mul_const]
  have hb : ∀ k l, Integrable (fun ω => ind i k (Xv ω) * ind j l (Xv ω) *
      (c + e * (if k = l then 1 else 0))) P := by
    intro k l
    refine Integrable.of_bound (C := |c + e * (if k = l then 1 else 0)|) ?_ ?_
    · exact ((((measurable_ind i k).mul (measurable_ind j l)).mul_const
        (c + e * (if k = l then 1 else 0))).comp_aemeasurable hX).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      obtain ⟨a0, a1⟩ := ind_nonneg i k (Xv ω)
      obtain ⟨b0, b1⟩ := ind_nonneg j l (Xv ω)
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg a0 b0)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
  simp_rw [e3]
  have e4 : ∀ k, ∑ l, ∫ ω, ind i k (Xv ω) * ind j l (Xv ω) * (c + e * (if k = l then 1 else 0)) ∂P
      = ∫ ω, ∑ l, ind i k (Xv ω) * ind j l (Xv ω) * (c + e * (if k = l then 1 else 0)) ∂P :=
    fun k => (integral_finsetSum _ fun l _ => hb k l).symm
  simp_rw [e4]
  rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hb k l]
  simp_rw [sum_ind_ind]
  simp

end Abs2

section Conc
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma mean_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) : P[Bm X] = 0 := by
  unfold Bm
  rw [integral_const_mul, integral_finsetSum]
  · simp [hA2.mean_X]
  · exact fun i _ => (memLp_X hA2 i).integrable (by simp)

lemma mean_R (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (k : Fin N) :
    P[Rr a b σlam X lam k] = μlam := by
  unfold Rr
  have h1 := (memLp_lam hA2 k).integrable (by simp)
  have h2 := ((memLp_X hA2 k).const_mul (a * σlam)).integrable (by simp)
  have h3 := ((memLp_B hA2).const_mul (b * σlam)).integrable (by simp)
  have h12 : Integrable (fun ω => lam k ω - a * σlam * X k ω) P := h1.sub h2
  rw [integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    hA2.mean_lam, hA2.mean_X, mean_B hA2]
  simp

lemma cov_R_R_int (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k l : Fin N) :
    ∫ ω, (Rr a b σlam X lam k ω - μlam) * (Rr a b σlam X lam l ω - μlam) ∂P =
      σlam ^ 2 * (ρlam - a * ρxlamt - b * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt))
      + σlam ^ 2 * ((1 - ρlam) - a * (ρxlam - ρxlamt)) * (if k = l then 1 else 0) := by
  rw [← cov_R_R hA2 a b hN h1 h2 k l]
  unfold covariance
  simp only [mean_R hA2]

end Conc

section Ord
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma aem_Xv (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) :
    AEMeasurable (fun ω j => X j ω) P := hA2.gaussian.fst.aemeasurable

lemma memLp_A (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (i : Fin N) :
    MemLp (ImpactInvesting.Portfolio.orderStatRV X i) 2 P := by
  have hs : MemLp (fun ω => ∑ k, ‖X k ω‖) 2 P := memLp_finsetSum _ fun k _ => (memLp_X hA2 k).norm
  refine hs.of_le ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((measurable_orderStat i).comp_aemeasurable (aem_Xv hA2)).aestronglyMeasurable
  · simp only [ImpactInvesting.Portfolio.orderStatRV, orderStat_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans (le_abs_self _)
    obtain ⟨h0, h1⟩ := ind_nonneg i k (fun j => X j ω)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

noncomputable def Lmap2 (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Unit → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (fun j => x j - (1 / (N : ℝ)) * ∑ l, x l, fun _ => (1 / (N : ℝ)) * ∑ l, x l)
      map_add' := by
        intro p q
        ext i <;> simp [Finset.sum_add_distrib] <;> ring
      map_smul' := by
        intro c p
        ext i
        · simp
          simp only [← Finset.mul_sum]
          ring
        · simp
          simp only [← Finset.mul_sum]
          ring }

lemma cov_orderStat_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hN : 0 < N)
    (i : Fin N) :
    cov[ImpactInvesting.Portfolio.orderStatRV X i, Bm X; P]
      = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  have hG : HasGaussianLaw (fun ω => ((fun j => X j ω - Bm X ω), (fun _ : Unit => Bm X ω))) P := by
    have := hA2.gaussian.fst.map_fun (Lmap2 N)
    have e : (fun ω => ((fun j => X j ω - Bm X ω), (fun _ : Unit => Bm X ω))) =
        fun ω => (Lmap2 N) (fun i => X i ω) := by
      funext ω
      simp only [Lmap2, Bm]
      ext <;> simp
    rw [e]; exact this
  have hind := hG.indepFun_of_covariance_eval (X := fun j ω => X j ω - Bm X ω)
    (Y := fun _ : Unit => Bm X) (fun j u => by
      rw [covariance_fun_sub_left (memLp_X hA2 j) (memLp_B hA2) (memLp_B hA2),
        cov_X_B hA2, cov_B_B hA2 hN]
      ring)
  have hind2 := hind.comp (measurable_orderStat i) (measurable_pi_apply ())
  have hcov : cov[fun ω => ImpactInvesting.Portfolio.orderStatRV X i ω - Bm X ω, Bm X; P] = 0 := by
    refine IndepFun.covariance_eq_zero ?_ ((memLp_A hA2 i).sub (memLp_B hA2)) (memLp_B hA2)
    refine hind2.congr ?_ ?_
    · refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Function.comp, ImpactInvesting.Portfolio.orderStatRV]
      exact orderStat_sub_const i _ _
    · exact Filter.EventuallyEq.rfl
  rw [covariance_fun_sub_left (memLp_A hA2 i) (memLp_B hA2) (memLp_B hA2), cov_B_B hA2 hN] at hcov
  linarith

end Ord

section Fin
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma cov_add_add {A B C D : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P)
    (hD : MemLp D 2 P) :
    cov[fun ω => A ω + B ω, fun ω => C ω + D ω; P] =
      cov[A, C; P] + cov[A, D; P] + cov[B, C; P] + cov[B, D; P] := by
  have h1 : cov[fun ω => A ω + B ω, fun ω => C ω + D ω; P]
      = cov[A + B, C + D; P] := rfl
  rw [h1, covariance_add_left hA hB (hC.add hD), covariance_add_right hA hC hD,
    covariance_add_right hB hC hD]
  ring

lemma cov_const_add_add {A B C D : Ω → ℝ} (m m' : ℝ) (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hC : MemLp C 2 P) (hD : MemLp D 2 P) :
    cov[fun ω => m + (A ω + B ω), fun ω => m' + (C ω + D ω); P] =
      cov[A, C; P] + cov[A, D; P] + cov[B, C; P] + cov[B, D; P] := by
  have hi1 : Integrable (fun ω => A ω + B ω) P := (hA.add hB).integrable (by simp)
  have hi2 : Integrable (fun ω => C ω + D ω) P := (hC.add hD).integrable (by simp)
  have h1 := covariance_const_add_left (μ := P) (Y := fun ω => m' + (C ω + D ω))
    (X := fun ω => A ω + B ω) hi1 m
  have h2 := covariance_const_add_right (μ := P) (X := fun ω => A ω + B ω)
    (Y := fun ω => C ω + D ω) hi2 m'
  exact h1.trans (h2.trans (cov_add_add hA hB hC hD))

noncomputable def Uf (N : ℕ) (a b σ : ℝ) (j : Fin N) (x : Fin N → ℝ) : ℝ :=
  a * σ * ImpactInvesting.Portfolio.orderStat x j + b * σ * ((1 / (N : ℝ)) * ∑ l, x l)

lemma measurable_Uf (a b σ : ℝ) (j : Fin N) : Measurable (Uf N a b σ j) := by
  unfold Uf
  refine ((measurable_orderStat j).const_mul _).add ?_
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  exact Finset.measurable_sum (f := fun l (x : Fin N → ℝ) => x l) Finset.univ
    fun l _ => measurable_pi_apply l

lemma memLp_Uf (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (j : Fin N) :
    MemLp (fun ω => Uf N a b σlam j (fun l => X l ω)) 2 P := by
  have := ((memLp_A hA2 j).const_mul (a * σlam)).add ((memLp_B hA2).const_mul (b * σlam))
  exact this

lemma T_eq (a b σ μ : ℝ) (i : Fin N) (ω : Ω) :
    ImpactInvesting.Portfolio.inducedOrderStatRV X lam i ω =
      μ + (Qf (fun ω j => X j ω) (fun ω k => Rr a b σ X lam k ω) μ i ω
        + Uf N a b σ i (fun l => X l ω)) := by
  simp only [Qf, Uf, ind, ImpactInvesting.Portfolio.inducedOrderStatRV,
    ImpactInvesting.Portfolio.inducedOrderStat, ImpactInvesting.Portfolio.orderStat, Rr, Bm]
  simp [Finset.sum_ite_eq]
  ring

end Fin

section Main
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma indep_gen (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) :
    IndepFun (fun ω k => Rr a b σlam X lam k ω) (fun ω j => X j ω) P :=
  (gaussian_RX hA2 a b).indepFun_of_covariance_eval fun i j => cov_R_X hA2 a b hN h1 h2 i j

lemma mem_Q (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (i : Fin N) :
    MemLp (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i) 2 P :=
  memLp_Q (aem_Xv hA2) μlam i fun k => (memLp_R hA2 a b σlam k).sub (memLp_const μlam)

lemma int_Q_zero (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (i : Fin N)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hfm : MemLp (fun ω => f (fun j => X j ω)) 2 P) :
    ∫ ω, Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
      * f (fun j => X j ω) ∂P = 0 :=
  int_Q_mul (indep_gen hA2 a b hN h1 h2) (aem_Xv hA2) (gaussian_RX hA2 a b).fst.aemeasurable μlam i
    (mean_R hA2 a b) (fun k => (memLp_R hA2 a b σlam k).sub (memLp_const μlam)) hf hfm

lemma exp_T (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (i : Fin N) :
    P[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i]
      = μlam + a * σlam * P[ImpactInvesting.Portfolio.orderStatRV X i] := by
  have e : ImpactInvesting.Portfolio.inducedOrderStatRV X lam i = fun ω => μlam +
      (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
        + (a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω + b * σlam * Bm X ω)) := by
    funext ω; exact T_eq a b σlam μlam i ω
  have hQ := (mem_Q hA2 a b i).integrable (by simp)
  have hA := ((memLp_A hA2 i).const_mul (a * σlam)).integrable (by simp)
  have hB := ((memLp_B hA2).const_mul (b * σlam)).integrable (by simp)
  have hQ0 : ∫ ω, Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω ∂P = 0 := by
    have := int_Q_zero hA2 a b hN h1 h2 i (f := fun _ => 1) measurable_const (memLp_const 1)
    simpa using this
  have hAB : Integrable (fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω
      + b * σlam * Bm X ω) P := hA.add hB
  have hQAB : Integrable (fun ω => Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
      + (a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω + b * σlam * Bm X ω)) P :=
    hQ.add hAB
  rw [e]
  show ∫ ω, (μlam + (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
      + (a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω + b * σlam * Bm X ω))) ∂P = _
  rw [integral_add (integrable_const _) hQAB, integral_add hQ hAB,
    integral_add hA hB, integral_const_mul, integral_const_mul, hQ0, mean_B hA2]
  simp

lemma cov_T (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (i j : Fin N) :
    cov[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i,
        ImpactInvesting.Portfolio.inducedOrderStatRV X lam j; P]
      = (a * σlam) ^ 2 * cov[ImpactInvesting.Portfolio.orderStatRV X i,
          ImpactInvesting.Portfolio.orderStatRV X j; P]
        + (2 * (a * σlam) * (b * σlam) + (b * σlam) ^ 2) * ((1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx))
        + σlam ^ 2 * (ρlam - a * ρxlamt - b * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt))
        + σlam ^ 2 * ((1 - ρlam) - a * (ρxlam - ρxlamt)) * (if i = j then 1 else 0) := by
  set Qi := Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i with hQi
  set Qj := Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam j with hQj
  set Ui : Ω → ℝ := fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω
    + b * σlam * Bm X ω with hUi
  set Uj : Ω → ℝ := fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X j ω
    + b * σlam * Bm X ω with hUj
  have mQi : MemLp Qi 2 P := mem_Q hA2 a b i
  have mQj : MemLp Qj 2 P := mem_Q hA2 a b j
  have mUi : MemLp Ui 2 P := ((memLp_A hA2 i).const_mul (a * σlam)).add ((memLp_B hA2).const_mul (b * σlam))
  have mUj : MemLp Uj 2 P := ((memLp_A hA2 j).const_mul (a * σlam)).add ((memLp_B hA2).const_mul (b * σlam))
  have eT : ∀ k : Fin N, ImpactInvesting.Portfolio.inducedOrderStatRV X lam k = fun ω => μlam +
      (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam k ω
        + (a * σlam * ImpactInvesting.Portfolio.orderStatRV X k ω + b * σlam * Bm X ω)) := by
    intro k; funext ω; exact T_eq a b σlam μlam k ω
  rw [eT i, eT j]
  rw [cov_const_add_add μlam μlam mQi mUi mQj mUj]
  have hQ0 : ∀ k : Fin N, ∫ ω, Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam k ω ∂P = 0 := by
    intro k
    have := int_Q_zero hA2 a b hN h1 h2 k (f := fun _ => 1) measurable_const (memLp_const 1)
    simpa using this
  have hQU : ∀ k l : Fin N, cov[Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam k,
      fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X l ω + b * σlam * Bm X ω; P] = 0 := by
    intro k l
    have hm : MemLp (fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X l ω
        + b * σlam * Bm X ω) 2 P := ((memLp_A hA2 l).const_mul (a * σlam)).add ((memLp_B hA2).const_mul (b * σlam))
    rw [covariance_eq_sub (mem_Q hA2 a b k) hm]
    have := int_Q_zero hA2 a b hN h1 h2 k (f := Uf N a b σlam l) (measurable_Uf a b σlam l)
      (memLp_Uf hA2 a b l)
    have e : (fun ω => Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam k ω
        * Uf N a b σlam l (fun j => X j ω)) = (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam k
          * fun ω => a * σlam * ImpactInvesting.Portfolio.orderStatRV X l ω + b * σlam * Bm X ω) := rfl
    rw [e] at this
    rw [this, hQ0 k]; simp
  have hQQ : cov[Qi, Qj; P] = σlam ^ 2 * (ρlam - a * ρxlamt - b * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt))
      + σlam ^ 2 * ((1 - ρlam) - a * (ρxlam - ρxlamt)) * (if i = j then 1 else 0) := by
    rw [covariance_eq_sub mQi mQj]
    have := int_Q_Q (indep_gen hA2 a b hN h1 h2) (aem_Xv hA2) (gaussian_RX hA2 a b).fst.aemeasurable
      μlam _ _ (fun k => (memLp_R hA2 a b σlam k).sub (memLp_const μlam))
      (cov_R_R_int hA2 a b hN h1 h2) i j
    have e : (fun ω => Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
        * Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam j ω) = Qi * Qj := rfl
    rw [e] at this
    simp only [Pi.mul_apply]
    have this' : ∫ x, Qi x * Qj x ∂P = _ := this
    have hq : ∫ x, Qi x ∂P = 0 := hQ0 i
    rw [this', hq]; simp
  have hUU : cov[Ui, Uj; P] = (a * σlam) ^ 2 * cov[ImpactInvesting.Portfolio.orderStatRV X i,
          ImpactInvesting.Portfolio.orderStatRV X j; P]
        + (2 * (a * σlam) * (b * σlam) + (b * σlam) ^ 2) * ((1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx)) := by
    have hAi := (memLp_A hA2 i).const_mul (a * σlam)
    have hAj := (memLp_A hA2 j).const_mul (a * σlam)
    have hB' := (memLp_B hA2).const_mul (b * σlam)
    show cov[fun ω => (a * σlam * ImpactInvesting.Portfolio.orderStatRV X i ω) + b * σlam * Bm X ω,
      fun ω => (a * σlam * ImpactInvesting.Portfolio.orderStatRV X j ω) + b * σlam * Bm X ω; P] = _
    rw [cov_add_add hAi hB' hAj hB']
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    rw [cov_orderStat_B hA2 hN i, covariance_comm (Bm X), cov_orderStat_B hA2 hN j, cov_B_B hA2 hN]
    ring
  rw [hQQ, hQU i j, covariance_comm Ui Qj, hQU j i, hUU]
  ring

end Main

section Final
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma alg_K1 (σ a b ρxl ρt ρx ρlam n d S : ℝ) (h1 : a * (1 - ρx) = ρxl - ρt)
    (e1 : b * (1 / n) * d = ρxl - a) (hSd : S = (a + b) * d) :
    (2 * (a * σ) * (b * σ) + (b * σ) ^ 2) * ((1 / n) * d)
      + σ ^ 2 * (ρlam - a * ρt - b * (1 / n) * S) = σ ^ 2 * (ρlam - ρx * a ^ 2) := by
  subst hSd
  linear_combination (σ ^ 2 * a) * e1 + (-σ ^ 2 * a) * h1

lemma alg_K2 (σ a b ρxl ρt ρx ρlam n d S : ℝ) (h1 : a * (1 - ρx) = ρxl - ρt)
    (e1 : b * (1 / n) * d = ρxl - a) (hSd : S = (a + b) * d) :
    (2 * (a * σ) * (b * σ) + (b * σ) ^ 2) * ((1 / n) * d)
      + σ ^ 2 * (ρlam - a * ρt - b * (1 / n) * S)
      + σ ^ 2 * ((1 - ρlam) - a * (ρxl - ρt)) = σ ^ 2 * (1 - a ^ 2) := by
  subst hSd
  linear_combination (σ ^ 2 * a) * e1

lemma S_eq (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hN : 0 < N) :
    ρxlam + ((N : ℝ) - 1) * ρxlamt = (rhoAdj ρxlam ρx ρxlamt
      + ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt))
      * (1 + ((N : ℝ) - 1) * ρx) := by
  by_cases hd : 1 + ((N : ℝ) - 1) * ρx = 0
  · rw [hd, mul_zero]; exact hS_zero hA2 hσ hN hd
  · rw [add_sub_cancel, div_mul_cancel₀ _ hd]

end Final

section Thms
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

lemma consts (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1)
    (hN : 0 < N) :
    rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt ∧
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - rhoAdj ρxlam ρx ρxlamt) ∧
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      * (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) = ρxlam - rhoAdj ρxlam ρx ρxlamt ∧
    ρxlam + ((N : ℝ) - 1) * ρxlamt = (rhoAdj ρxlam ρx ρxlamt
      + ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt))
      * (1 + ((N : ℝ) - 1) * ρx) := by
  have h1 : rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt := by
    unfold rhoAdj; field_simp [(sub_pos.2 hρx).ne']
  have h2 := key_b hA2 hσ hρx hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine ⟨h1, h2, ?_, S_eq hA2 hσ hN⟩
  field_simp
  linear_combination h2

lemma memLp_T (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (i : Fin N) :
    MemLp (ImpactInvesting.Portfolio.inducedOrderStatRV X lam i) 2 P := by
  have e : ImpactInvesting.Portfolio.inducedOrderStatRV X lam i = fun ω => μlam +
      (Qf (fun ω j => X j ω) (fun ω k => Rr a b σlam X lam k ω) μlam i ω
        + Uf N a b σlam i (fun l => X l ω)) := by
    funext ω; exact T_eq a b σlam μlam i ω
  rw [e]
  exact (memLp_const μlam).add ((mem_Q hA2 a b i).add (memLp_Uf hA2 a b i))

theorem expected_induced_main (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt)
    (hσ : 0 < σlam) (hρx : ρx < 1) :
    ∀ i : Fin N, P[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i]
      = μlam + rhoAdj ρxlam ρx ρxlamt * σlam * P[ImpactInvesting.Portfolio.orderStatRV X i] := by
  intro i
  obtain ⟨h1, h2, -, -⟩ := consts hA2 hσ hρx (Fin.pos i)
  exact exp_T hA2 _ _ (Fin.pos i) h1 h2 i

theorem variance_induced_main (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt)
    (hσ : 0 < σlam) (hρx : ρx < 1) :
    ∀ i : Fin N, Var[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i; P]
      = σlam ^ 2 * (1 - rhoAdj ρxlam ρx ρxlamt ^ 2
          + rhoAdj ρxlam ρx ρxlamt ^ 2 * Var[ImpactInvesting.Portfolio.orderStatRV X i; P]) := by
  intro i
  obtain ⟨h1, h2, e1, hSd⟩ := consts hA2 hσ hρx (Fin.pos i)
  have := cov_T hA2 _ _ (Fin.pos i) h1 h2 i i
  rw [covariance_self (memLp_T hA2 (rhoAdj ρxlam ρx ρxlamt) 0 i).aemeasurable,
    covariance_self (memLp_A hA2 i).aemeasurable] at this
  rw [this]
  have k2 := alg_K2 σlam (rhoAdj ρxlam ρx ρxlamt)
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
    ρxlam ρxlamt ρx ρlam (N : ℝ) (1 + ((N : ℝ) - 1) * ρx) (ρxlam + ((N : ℝ) - 1) * ρxlamt) h1 e1 hSd
  simp only [if_true, mul_one]
  linear_combination k2

theorem cov_induced_main (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt)
    (hσ : 0 < σlam) (hρx : ρx < 1) :
    ∀ i j : Fin N, i ≠ j →
        cov[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i, ImpactInvesting.Portfolio.inducedOrderStatRV X lam j; P]
          = σlam ^ 2 * rhoAdj ρxlam ρx ρxlamt ^ 2 * cov[ImpactInvesting.Portfolio.orderStatRV X i, ImpactInvesting.Portfolio.orderStatRV X j; P]
            + σlam ^ 2 * (ρlam - ρx * rhoAdj ρxlam ρx ρxlamt ^ 2) := by
  intro i j hij
  obtain ⟨h1, h2, e1, hSd⟩ := consts hA2 hσ hρx (Fin.pos i)
  have := cov_T hA2 _ _ (Fin.pos i) h1 h2 i j
  rw [this]
  have k1 := alg_K1 σlam (rhoAdj ρxlam ρx ρxlamt)
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
    ρxlam ρxlamt ρx ρlam (N : ℝ) (1 + ((N : ℝ) - 1) * ρx) (ρxlam + ((N : ℝ) - 1) * ρxlamt) h1 e1 hSd
  simp only [hij, if_false, mul_zero, add_zero]
  linear_combination k1

end Thms

end E20

open E20 ImpactInvesting.OmittedFactor in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ)
    (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1) :
    (∀ i : Fin N, P[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i] - μlam
        = rhoAdj ρxlam ρx ρxlamt * σlam * P[ImpactInvesting.Portfolio.orderStatRV X i]) ∧
    (∀ i : Fin N, Var[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i; P]
        = σlam ^ 2 * (1 - rhoAdj ρxlam ρx ρxlamt ^ 2
            + rhoAdj ρxlam ρx ρxlamt ^ 2 * Var[ImpactInvesting.Portfolio.orderStatRV X i; P])) ∧
    (∀ i j : Fin N, i ≠ j →
        cov[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i, ImpactInvesting.Portfolio.inducedOrderStatRV X lam j; P]
          = σlam ^ 2 * rhoAdj ρxlam ρx ρxlamt ^ 2 * cov[ImpactInvesting.Portfolio.orderStatRV X i, ImpactInvesting.Portfolio.orderStatRV X j; P]
            + σlam ^ 2 * (ρlam - ρx * rhoAdj ρxlam ρx ρxlamt ^ 2)) :=
  ⟨fun i => by rw [expected_induced_main hA2 hσ hρx i]; ring,
    variance_induced_main hA2 hσ hρx, cov_induced_main hA2 hσ hρx⟩
