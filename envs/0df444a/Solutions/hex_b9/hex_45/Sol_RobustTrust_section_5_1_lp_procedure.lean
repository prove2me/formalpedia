-- Prove2me | solution 1 for RobustTrust.section_5_1_lp_procedure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:21.946296+00:00
-- url     : https://prove2.me/submissions/a5ec41a3-07e1-4c84-96ce-f7b07f0a921f

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
import Theorems.hex_41.hex_db.Thm_RobustTrust_lp_minimax
import Theorems.hex_a4.hex_28.Thm_RobustTrust_finite_strategies
import Theorems.hex_93.hex_ac.Thm_RobustTrust_finite_worstCase
import Theorems.hex_1e.hex_4c.Thm_RobustTrust_bo_region_connected
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
namespace S51
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]

/-- profile of a stochastic matrix -/
noncomputable def matProf (x : D.Θ → D.A → ℝ) : Ω → ℝ :=
  fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * x θ a

def IsStoch (x : D.Θ → D.A → ℝ) : Prop := (∀ θ a, 0 ≤ x θ a) ∧ ∀ θ, ∑ a, x θ a = 1

lemma dot_matProf (p : Ω → ℝ) (x : D.Θ → D.A → ℝ) :
    dot p (matProf D x) = ∑ θ, ∑ a, (∑ ω, p ω * (D.f ω).real {θ} * D.u a ω θ) * x θ a := by
  unfold dot matProf
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro θ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ω _
  ring

lemma dot_matProf_uCoef {I : ℕ} (μs : Fin I → Belief Ω) (i : Fin I) (x : D.Θ → D.A → ℝ) :
    dot (μs i).1 (matProf D x) = ∑ θ, ∑ a, uCoef D μs i θ a * x θ a := by
  rw [dot_matProf]; rfl

lemma lpProfile_eq {I : ℕ} (σv : Fin I → D.Θ → D.A → ℝ) (j : Fin I) :
    lpProfile D σv j = matProf D (σv j) := rfl

lemma matProf_add (x y : D.Θ → D.A → ℝ) (a b : ℝ) :
    matProf D (a • x + b • y) = a • matProf D x + b • matProf D y := by
  funext ω
  simp only [matProf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro θ _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma matProf_cont : Continuous (matProf D) := by
  unfold matProf; fun_prop

variable (hD : D.IsAdmissible)
include hD

lemma feasible_iff (w : Ω → ℝ) :
    w ∈ feasibleProfiles D ↔ ∃ x, IsStoch D x ∧ w = matProf D x := by
  obtain ⟨h1, h2, h3, -, -⟩ := finite_strategies D hD
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun θ a => (σ.1 θ).real {a}, ⟨fun θ a => (h2 σ θ).1 a, fun θ => (h2 σ θ).2⟩, h1 σ⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := h3 x hx.1 hx.2
    refine ⟨σ, ?_⟩
    rw [h1 σ]
    funext ω
    simp only [matProf, hσ]

lemma stratProfile_eq (σ : AgentStrat D) (m : Belief Ω) :
    stratProfile D σ m = matProf D (fun θ a => (σ.1 (m, θ)).real {a}) :=
  (finite_strategies D hD).2.2.2.2 σ m

lemma stratProfile_mem (σ : AgentStrat D) (m : Belief Ω) :
    stratProfile D σ m ∈ feasibleProfiles D := ⟨privAt D σ m, rfl⟩

lemma isStoch_strat (σ : AgentStrat D) (m : Belief Ω) :
    IsStoch D (fun θ a => (σ.1 (m, θ)).real {a}) := by
  have := (finite_strategies D hD).2.1 (privAt D σ m)
  exact ⟨fun θ a => (this θ).1 a, fun θ => (this θ).2⟩

lemma exists_strat (F : Belief Ω → D.Θ → D.A → ℝ) (hF : Measurable F) (hs : ∀ m, IsStoch D (F m)) :
    ∃ σ : AgentStrat D, ∀ m, stratProfile D σ m = matProf D (F m) := by
  obtain ⟨σ, hσ⟩ := (finite_strategies D hD).2.2.2.1 F hF (fun m => (hs m).1) (fun m => (hs m).2)
  refine ⟨σ, fun m => ?_⟩
  rw [stratProfile_eq D hD]
  congr 1; funext θ a; exact hσ m θ a

lemma bo_of_profile (σ : AgentStrat D) (m μ : Belief Ω)
    (h : IsBayesOptimalProfile D μ (stratProfile D σ m)) :
    IsBayesOptimal D μ (privAt D σ m) := by
  intro σ'
  exact h.2 _ ⟨σ', rfl⟩

lemma feasible_compact : IsCompact (feasibleProfiles D) := by
  have : feasibleProfiles D = matProf D '' {x | IsStoch D x} := by
    ext w; rw [feasible_iff D hD]; simp [eq_comm]
  rw [this]
  apply IsCompact.image _ (matProf_cont D)
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have : {x | IsStoch D x} = (⋂ θ, ⋂ a, {x : D.Θ → D.A → ℝ | 0 ≤ x θ a}) ∩
        ⋂ θ, {x : D.Θ → D.A → ℝ | ∑ a, x θ a = 1} := by
      ext x; simp [IsStoch]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun θ => isClosed_iInter fun a => ?_)
      (isClosed_iInter fun θ => ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro θ a
    refine ⟨hx.1 θ a, ?_⟩
    rw [← hx.2 θ]
    exact Finset.single_le_sum (fun b _ => hx.1 θ b) (Finset.mem_univ a)

lemma feasible_convex' : Convex ℝ (feasibleProfiles D) := by
  intro w1 h1 w2 h2 a b ha hb hab
  rw [feasible_iff D hD] at h1 h2 ⊢
  obtain ⟨x1, hx1, rfl⟩ := h1
  obtain ⟨x2, hx2, rfl⟩ := h2
  refine ⟨a • x1 + b • x2, ⟨fun θ c => ?_, fun θ => ?_⟩, (matProf_add D x1 x2 a b).symm⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (hx1.1 θ c), mul_nonneg hb (hx2.1 θ c)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1.2 θ, hx2.2 θ]; linarith


omit hD in
lemma Zc_pos {I : ℕ} (τw : Fin I → ℝ) (α : ℝ) (βv : Fin I → Fin I → ℝ) (hτ : ∀ i, 0 < τw i)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : IsReportMatrix βv) (j : Fin I) :
    0 < ∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) := by
  have hnn : ∀ i, 0 ≤ τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) := by
    intro i
    apply mul_nonneg (hτ i).le
    have := hβ.2 i j
    have h1 : 0 ≤ 1 - α := by linarith [hα.2]
    split_ifs <;> nlinarith [hα.1]
  calc 0 < τw j * (α * (if j = j then 1 else 0) + (1 - α) * βv j j) := by
        simp only [if_true, mul_one]
        apply mul_pos (hτ j)
        nlinarith [hα.1, hα.2, hβ.2 j j]
    _ ≤ _ := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)

omit hD in
lemma interim_mem {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (hτ : ∀ i, 0 < τw i) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : IsReportMatrix βv) (j : Fin I) :
    interimBelief μs τw α βv j ∈ stdSimplex ℝ Ω := by
  have hZ := Zc_pos τw α βv hτ hα hβ j
  have hk : ∀ i, 0 ≤ α * (if i = j then 1 else 0) + (1 - α) * βv i j := by
    intro i; have := hβ.2 i j; have h1 : 0 ≤ 1 - α := by linarith [hα.2]
    split_ifs <;> nlinarith [hα.1]
  refine ⟨fun ω => div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg ((μs i).2.1 ω) (hτ i).le) (hk i)) hZ.le, ?_⟩
  unfold interimBelief
  rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne', Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_mul, ← Finset.sum_mul, (μs i).2.2, one_mul]

omit hD in
lemma cco_eq {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (hτ : ∀ i, 0 < τw i) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : IsReportMatrix βv) (j : Fin I) (x : D.Θ → D.A → ℝ) :
    ∑ θ, ∑ a, (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) *
        uCoef D μs i θ a) * x θ a =
      (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j)) *
        dot (interimBelief μs τw α βv j) (matProf D x) := by
  have hZ := Zc_pos τw α βv hτ hα hβ j
  set Z := ∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j)
  have : dot (interimBelief μs τw α βv j) (matProf D x) =
      dot (fun ω => ∑ i, (μs i).1 ω * τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j))
        (matProf D x) / Z := by
    unfold dot interimBelief
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [this, mul_div_cancel₀ _ hZ.ne', dot_matProf]
  apply Finset.sum_congr rfl; intro θ _
  apply Finset.sum_congr rfl; intro a _
  congr 1
  unfold uCoef
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- interim belief as a belief -/
noncomputable def μh {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (hτ : ∀ i, 0 < τw i) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : IsReportMatrix βv) (j : Fin I) : Belief Ω :=
  ⟨interimBelief μs τw α βv j, interim_mem μs τw α βv hτ hα hβ j⟩


omit hD in
lemma measurable_ite_finite {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (S : Set X) (hS : S.Finite) (h g : X → Y) (hg : Measurable g) :
    Measurable (fun x => @ite _ (x ∈ S) (Classical.propDecidable _) (h x) (g x)) := by
  intro B hB
  have : (fun x => @ite _ (x ∈ S) (Classical.propDecidable _) (h x) (g x)) ⁻¹' B =
      {x | x ∈ S ∧ h x ∈ B} ∪ (Sᶜ ∩ g ⁻¹' B) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [this]
  exact ((hS.subset fun x hx => hx.1).measurableSet).union (hS.measurableSet.compl.inter (hg hB))

omit hD in
lemma dot_add_smul (m x y : Ω → ℝ) (a b : ℝ) :
    dot m (a • x + b • y) = a * dot m x + b * dot m y := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _; ring

omit hD in
lemma dot_add_smul_left (m m' w : Ω → ℝ) (a b : ℝ) :
    dot (a • m + b • m') w = a * dot m w + b * dot m' w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _; ring

omit hD in
lemma primal_value_eq {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (σv : Fin I → D.Θ → D.A → ℝ) (Uv : Fin I → ℝ) (h : IsPrimalOptimal D μs τw α σv Uv) :
    lpPrimalValue D μs τw α = primalObj D μs τw α σv Uv := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨σv, Uv, h.1, rfl⟩, fun b ⟨σ', U', h', hb⟩ => hb ▸ h.2 σ' U' h'⟩


end S51

open S51 in
theorem main_proof {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω)
    (hD : D.IsAdmissible) [Fintype D.Θ] [Fintype D.A] {I : ℕ} (μ₀ : Belief Ω)
    (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hfin : IsFiniteAdvice μ₀ μs τw) (α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    optValue D (finiteTau μs τw) α = lpPrimalValue D μs τw α ∧
      lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        ((∀ σv', IsStrategyMatrix D σv' →
            lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
          ∀ βv', IsReportMatrix βv' →
            lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ (j : Fin I) (μ : Belief Ω), μ.1 = interimBelief μs τw α βv j →
            IsBayesOptimalProfile D μ (lpProfile D σv j)) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (implementedSet μs τw α βv) P) ∧
        implementedSet μs τw α βv ⊆ guaranteeRegion D μs Uv ∧
        (∀ S : Set (Belief Ω), (∀ μ ∈ S, ∃ w, IsBayesOptimalProfile D μ w ∧
            ∀ i, Uv i ≤ dot (μs i).1 w) → S ⊆ guaranteeRegion D μs Uv) ∧
        (∃ σ : AgentStrat D, ∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) ∧
        (∀ σ : AgentStrat D, (∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
              IsOptimal D (finiteTau μs τw) α σ) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (guaranteeRegion D μs Uv) P) ∧
        IsConnected (guaranteeRegion D μs Uv) := by
  classical
  obtain ⟨hinj, hτ, hτ1, hμ₀, hbar⟩ := hfin
  haveI : Nonempty D.A := hD.1
  haveI hΩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have := μ₀.2.2; simp at this
  have hIne : Nonempty (Fin I) := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hτ1
  obtain ⟨j0⟩ := hIne
  have hα' : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  obtain ⟨hPD, ⟨σo, Uo, hPo⟩, ⟨βo, Ubo, hDo⟩, hpair⟩ := lp_minimax D μs τw hτ hτ1 α hα
  obtain ⟨hmeas, hbound, hwc⟩ := finite_worstCase D hD
  set Bs := ∑ ω, ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω) with hBs
  have hb : ∀ (σ : AgentStrat D) (s m : Belief Ω), |dot s.1 (stratProfile D σ m)| ≤ Bs := by
    intro σ s m
    unfold dot
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    rw [abs_mul, abs_of_nonneg (s.2.1 ω)]
    have h1 : s.1 ω ≤ 1 := by
      rw [← s.2.2]; exact Finset.single_le_sum (fun ω _ => s.2.1 ω) (Finset.mem_univ ω)
    calc s.1 ω * |stratProfile D σ m ω| ≤ 1 * ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω) :=
          mul_le_mul h1 (hbound σ m ω) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hbdd : ∀ (σ : AgentStrat D) (s : Belief Ω),
      BddBelow (range fun m => dot s.1 (stratProfile D σ m)) := fun σ s =>
    ⟨-Bs, by rintro _ ⟨m, rfl⟩; linarith [abs_le.1 (hb σ s m)]⟩
  have hτ0 : ∀ i, 0 ≤ τw i := fun i => (hτ i).le
  -- upper bound on every guarantee
  have hUp : ∀ σ : AgentStrat D, worstCase D (finiteTau μs τw) α σ ≤ lpPrimalValue D μs τw α := by
    intro σ
    let σx : Fin I → D.Θ → D.A → ℝ := fun j θ a => (σ.1 (μs j, θ)).real {a}
    let U : Fin I → ℝ := fun i => ⨅ m, dot (μs i).1 (stratProfile D σ m)
    have hfeas : PrimalFeasible D μs σx U := by
      refine ⟨⟨fun j θ => (isStoch_strat D hD σ (μs j)).2 θ,
        fun j θ a => (isStoch_strat D hD σ (μs j)).1 θ a⟩, fun i j => ?_⟩
      have := ciInf_le (hbdd σ (μs i)) (μs j)
      rw [stratProfile_eq D hD, dot_matProf_uCoef] at this
      exact this
    have hobj : primalObj D μs τw α σx U = worstCase D (finiteTau μs τw) α σ := by
      rw [hwc μs τw hτ0 α hα' σ]
      unfold primalObj
      apply Finset.sum_congr rfl; intro i _
      rw [stratProfile_eq D hD, dot_matProf_uCoef]
    rw [← hobj]
    exact le_csSup ⟨primalObj D μs τw α σo Uo, fun b ⟨σ', U', h', hb⟩ => hb ▸ hPo.2 σ' U' h'⟩
      ⟨σx, U, hfeas, rfl⟩
  -- the optimality criterion
  have hgood : ∀ σv Uv, IsPrimalOptimal D μs τw α σv Uv → ∀ σ : AgentStrat D,
      (∀ m i, Uv i ≤ dot (μs i).1 (stratProfile D σ m)) →
      (∀ i, dot (μs i).1 (lpProfile D σv i) ≤ dot (μs i).1 (stratProfile D σ (μs i))) →
      lpPrimalValue D μs τw α ≤ worstCase D (finiteTau μs τw) α σ := by
    intro σv Uv hP σ hG1 hG2
    rw [primal_value_eq D μs τw α σv Uv hP, hwc μs τw hτ0 α hα' σ]
    unfold primalObj
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hτ0 i)
    have h2 := hG2 i
    rw [lpProfile_eq, dot_matProf_uCoef] at h2
    have h1 : Uv i ≤ ⨅ m, dot (μs i).1 (stratProfile D σ m) := le_ciInf fun m => hG1 m i
    have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα.1.le, mul_le_mul_of_nonneg_left h1 hα1]
  -- a good strategy for the optimal primal solution `σo`
  let kk : Belief Ω → Fin I := fun m => if h : m ∈ range μs then h.choose else j0
  let k₀ : Belief Ω → Fin I := fun m => @ite _ (m ∈ range μs) (Classical.propDecidable _) (kk m) j0
  have hk₀ : Measurable k₀ := measurable_ite_finite (range μs) (finite_range μs) kk _ measurable_const
  have hk₀μ : ∀ i, k₀ (μs i) = i := by
    intro i
    have hmem : μs i ∈ range μs := ⟨i, rfl⟩
    simp only [k₀, kk, hmem, if_true]
    exact hinj hmem.choose_spec
  have hfeasprof : ∀ σv Uv, PrimalFeasible D μs σv Uv → ∀ i j,
      Uv i ≤ dot (μs i).1 (matProf D (σv j)) := by
    intro σv Uv h i j; rw [dot_matProf_uCoef]; exact h.2 i j
  obtain ⟨σ₀, hσ₀⟩ := exists_strat D hD (fun m => σo (k₀ m))
    ((Measurable.of_discrete (f := σo)).comp hk₀)
    (fun m => ⟨hPo.1.1.2 (k₀ m), hPo.1.1.1 (k₀ m)⟩)
  have hσ₀good : lpPrimalValue D μs τw α ≤ worstCase D (finiteTau μs τw) α σ₀ :=
    hgood σo Uo hPo σ₀ (fun m i => by rw [hσ₀ m]; exact hfeasprof σo Uo hPo.1 i _)
      (fun i => by rw [hσ₀, hk₀μ, lpProfile_eq])
  have hopt : optValue D (finiteTau μs τw) α = lpPrimalValue D μs τw α := by
    haveI : Nonempty (AgentStrat D) := ⟨σ₀⟩
    apply le_antisymm (ciSup_le hUp)
    exact hσ₀good.trans (le_ciSup ⟨_, by rintro _ ⟨σ, rfl⟩; exact hUp σ⟩ σ₀)
  have hoptimal : ∀ σ : AgentStrat D,
      lpPrimalValue D μs τw α ≤ worstCase D (finiteTau μs τw) α σ →
      IsOptimal D (finiteTau μs τw) α σ := fun σ h σ' => (hUp σ').trans h
  refine ⟨hopt, hPD, ⟨σo, Uo, hPo⟩, ⟨βo, Ubo, hDo⟩, ?_⟩
  intro σv Uv βv Ub hP hDl
  obtain ⟨hobj, hL, hsad1, hsad2, hUmin, hcs⟩ := hpair σv Uv βv Ub hP hDl
  have hβ : IsReportMatrix βv := hDl.1.1
  -- Bayes-optimality at the interim beliefs
  have hBO : ∀ j, IsBayesOptimalProfile D (μh μs τw α βv hτ hα hβ j) (matProf D (σv j)) := by
    intro j
    refine ⟨(feasible_iff D hD _).2 ⟨σv j, ⟨hP.1.1.2 j, hP.1.1.1 j⟩, rfl⟩, fun w' hw' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (feasible_iff D hD w').1 hw'
    have h := hcs j x hx.2 hx.1
    rw [cco_eq D μs τw α βv hτ hα hβ, cco_eq D μs τw α βv hτ hα hβ] at h
    exact le_of_mul_le_mul_left h (Zc_pos τw α βv hτ hα hβ j)
  have hBO' : ∀ (j : Fin I) (μ : Belief Ω), μ.1 = interimBelief μs τw α βv j →
      IsBayesOptimalProfile D μ (lpProfile D σv j) := by
    intro j μ hμ
    have : μ = μh μs τw α βv hτ hα hβ j := Subtype.ext hμ
    rw [this, lpProfile_eq]; exact hBO j
  have hTimp : implementedSet μs τw α βv = range (μh μs τw α βv hτ hα hβ) := by
    ext μ; constructor
    · rintro ⟨j, hj⟩; exact ⟨j, (Subtype.ext hj).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  have hguar : ∀ j, ∀ i, Uv i ≤ dot (μs i).1 (matProf D (σv j)) :=
    fun j i => hfeasprof σv Uv hP.1 i j
  have hsub : implementedSet μs τw α βv ⊆ guaranteeRegion D μs Uv := by
    rw [hTimp]; rintro _ ⟨j, rfl⟩
    exact ⟨matProf D (σv j), hBO j, hguar j⟩
  have hWc := feasible_compact D hD
  have hWconv := feasible_convex' D hD
  set G' := guaranteeProfiles D μs Uv with hG'
  have hG'mem : ∀ j, matProf D (σv j) ∈ G' := fun j =>
    ⟨⟨μh μs τw α βv hτ hα hβ j, hBO j⟩, hguar j⟩
  -- the set of Bayes-optimal-somewhere profiles is compact
  have hBOS : IsCompact {w : Ω → ℝ | ∃ μ, IsBayesOptimalProfile D μ w} := by
    set K : Set ((Ω → ℝ) × (Ω → ℝ)) := {p | p.1 ∈ feasibleProfiles D ∧ p.2 ∈ stdSimplex ℝ Ω ∧
      ∀ w' ∈ feasibleProfiles D, dot p.2 w' ≤ dot p.2 p.1} with hK
    have hKc : IsCompact K := by
      apply (hWc.prod (isCompact_stdSimplex ℝ Ω)).of_isClosed_subset
      · have : K = (feasibleProfiles D ×ˢ stdSimplex ℝ Ω) ∩ ⋂ w' ∈ feasibleProfiles D,
            {p : (Ω → ℝ) × (Ω → ℝ) | dot p.2 w' ≤ dot p.2 p.1} := by
          ext p; simp [K, and_assoc]
        rw [this]
        refine ((hWc.prod (isCompact_stdSimplex ℝ Ω)).isClosed).inter
          (isClosed_biInter fun w' _ => isClosed_le ?_ ?_)
        · unfold dot; fun_prop
        · unfold dot; fun_prop
      · intro p hp; exact ⟨hp.1, hp.2.1⟩
    have : {w : Ω → ℝ | ∃ μ, IsBayesOptimalProfile D μ w} = Prod.fst '' K := by
      ext w; constructor
      · rintro ⟨μ, hw, hbo⟩; exact ⟨(w, μ.1), ⟨hw, μ.2, hbo⟩, rfl⟩
      · rintro ⟨p, ⟨hw, hμ, hbo⟩, rfl⟩; exact ⟨⟨p.2, hμ⟩, hw, hbo⟩
    rw [this]; exact hKc.image continuous_fst
  have hG'c : IsCompact G' := by
    apply hBOS.of_isClosed_subset
    · have : G' = {w : Ω → ℝ | ∃ μ, IsBayesOptimalProfile D μ w} ∩
          ⋂ i, {w : Ω → ℝ | Uv i ≤ dot (μs i).1 w} := by
        ext w; simp [G', guaranteeProfiles]
      rw [this]
      exact hBOS.isClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
        (by unfold dot; fun_prop))
    · intro w hw; exact hw.1
  -- measurable selection
  have hsel : ∃ σ : AgentStrat D, ∀ m, stratProfile D σ m ∈ G' ∧
      ∀ w ∈ G', dot m.1 w ≤ dot m.1 (stratProfile D σ m) := by
    set Ys : Set (D.Θ → D.A → ℝ) := {x | IsStoch D x ∧ matProf D x ∈ G'} with hYs
    have hYc : IsCompact Ys := by
      apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
        isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1))
      · have : Ys = (⋂ θ, ⋂ a, {x : D.Θ → D.A → ℝ | 0 ≤ x θ a}) ∩
            (⋂ θ, {x : D.Θ → D.A → ℝ | ∑ a, x θ a = 1}) ∩ matProf D ⁻¹' G' := by
          ext x; simp [Ys, IsStoch, and_assoc]
        rw [this]
        refine IsClosed.inter (IsClosed.inter
          (isClosed_iInter fun θ => isClosed_iInter fun a => ?_) (isClosed_iInter fun θ => ?_))
          (hG'c.isClosed.preimage (matProf_cont D))
        · exact isClosed_le continuous_const (by fun_prop)
        · exact isClosed_eq (by fun_prop) continuous_const
      · intro x hx
        simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
        intro θ a
        refine ⟨hx.1.1 θ a, ?_⟩
        rw [← hx.1.2 θ]
        exact Finset.single_le_sum (fun b _ => hx.1.1 θ b) (Finset.mem_univ a)
    haveI : CompactSpace Ys := isCompact_iff_compactSpace.1 hYc
    haveI : Nonempty Ys := ⟨⟨σv j0, ⟨hP.1.1.2 j0, hP.1.1.1 j0⟩, hG'mem j0⟩⟩
    have hcont : Continuous fun p : Belief Ω × Ys => dot p.1.1 (matProf D p.2.1) := by
      have h1 : Continuous fun p : Belief Ω × Ys => p.1.1 := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun p : Belief Ω × Ys => matProf D p.2.1 :=
        (matProf_cont D).comp (continuous_subtype_val.comp continuous_snd)
      unfold dot
      exact continuous_finsetSum _ fun ω _ =>
        ((continuous_apply ω).comp h1).mul ((continuous_apply ω).comp h2)
    obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc (X := Belief Ω)
      (Y := Ys) (fun p => ((dot p.1.1 (matProf D p.2.1) : ℝ) : EReal))
      (Continuous.upperSemicontinuous (continuous_coe_real_ereal.comp hcont))
    obtain ⟨σ, hσ⟩ := exists_strat D hD (fun m => (f m).1) (measurable_subtype_coe.comp hf)
      (fun m => (f m).2.1)
    refine ⟨σ, fun m => ⟨by rw [hσ]; exact (f m).2.2, fun w hw => ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := (feasible_iff D hD w).1 hw.1.choose_spec.1
    have h1 := hfmax m
    have h2 : ((dot m.1 (matProf D x) : ℝ) : EReal) ≤ ⨆ y : Ys, ((dot m.1 (matProf D y.1) : ℝ) : EReal) :=
      le_iSup (fun y : Ys => ((dot m.1 (matProf D y.1) : ℝ) : EReal)) ⟨x, hx, hw⟩
    rw [← h1] at h2
    rw [hσ]
    exact EReal.coe_le_coe_iff.1 h2
  have hselopt : ∀ σ : AgentStrat D, (∀ m, stratProfile D σ m ∈ G' ∧
      ∀ w ∈ G', dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
        IsOptimal D (finiteTau μs τw) α σ := by
    intro σ hσ
    apply hoptimal
    apply hgood σv Uv hP σ (fun m i => (hσ m).1.2 i)
    intro i
    rw [lpProfile_eq]
    exact (hσ (μs i)).2 _ (hG'mem i)
  have hregTRS : ∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
      IsTRS D σ (guaranteeRegion D μs Uv) P := by
    obtain ⟨σs, hσs⟩ := hsel
    set T := guaranteeRegion D μs Uv with hT
    have hTe : ∀ μ, μ ∈ T ↔ ∃ w ∈ G', IsBayesOptimalProfile D μ w := by
      intro μ; constructor
      · rintro ⟨w, hbo, hg⟩; exact ⟨w, ⟨⟨μ, hbo⟩, hg⟩, hbo⟩
      · rintro ⟨w, hw, hbo⟩; exact ⟨w, hbo, hw.2⟩
    have hTv : IsCompact (Subtype.val '' T) := by
      set K : Set ((Ω → ℝ) × (Ω → ℝ)) := {p | p.1 ∈ G' ∧ p.2 ∈ stdSimplex ℝ Ω ∧
        ∀ w' ∈ feasibleProfiles D, dot p.2 w' ≤ dot p.2 p.1} with hK
      have hKc : IsCompact K := by
        apply (hG'c.prod (isCompact_stdSimplex ℝ Ω)).of_isClosed_subset
        · have : K = (G' ×ˢ stdSimplex ℝ Ω) ∩ ⋂ w' ∈ feasibleProfiles D,
              {p : (Ω → ℝ) × (Ω → ℝ) | dot p.2 w' ≤ dot p.2 p.1} := by
            ext p; simp [K, and_assoc]
          rw [this]
          refine ((hG'c.prod (isCompact_stdSimplex ℝ Ω)).isClosed).inter
            (isClosed_biInter fun w' _ => isClosed_le ?_ ?_)
          · unfold dot; fun_prop
          · unfold dot; fun_prop
        · intro p hp; exact ⟨hp.1, hp.2.1⟩
      have : Subtype.val '' T = Prod.snd '' K := by
        ext x; constructor
        · rintro ⟨μ, hμ, rfl⟩
          obtain ⟨w, hw, hbo⟩ := (hTe μ).1 hμ
          exact ⟨(w, μ.1), ⟨hw, μ.2, hbo.2⟩, rfl⟩
        · rintro ⟨p, ⟨hw, hμ, hbo⟩, rfl⟩
          exact ⟨⟨p.2, hμ⟩, (hTe _).2 ⟨p.1, hw, hw.1.choose_spec.1, hbo⟩, rfl⟩
      rw [this]; exact hKc.image continuous_snd
    have hTc : IsCompact T := Subtype.isCompact_iff.2 hTv
    have hex : ∀ m, m ∉ T → ∃ p, p ∈ visible T m ∧
        IsBayesOptimalProfile D p (stratProfile D σs m) := by
      intro m hm
      obtain ⟨hgm, hgmax⟩ := hσs m
      obtain ⟨μ, hμbo⟩ := hgm.1
      have hμT : μ ∈ T := (hTe μ).2 ⟨_, hgm, hμbo⟩
      let line : ℝ → (Ω → ℝ) := fun t => (1 - t) • m.1 + t • μ.1
      have hline : Continuous line := by fun_prop
      set St := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ line t ∈ Subtype.val '' T} with hSt
      have hStc : IsClosed St := isClosed_Icc.inter (hTv.isClosed.preimage hline)
      have h1 : (1:ℝ) ∈ St := ⟨⟨zero_le_one, le_rfl⟩, ⟨μ, hμT, by simp [line]⟩⟩
      have hbdd : BddBelow St := ⟨0, fun t ht => ht.1.1⟩
      set ts := sInf St with hts
      have htsS : ts ∈ St := hStc.csInf_mem ⟨1, h1⟩ hbdd
      obtain ⟨⟨p, hpT, hpx⟩, ht0, ht1⟩ := And.intro htsS.2 htsS.1
      have hts_le : ∀ t ∈ St, ts ≤ t := fun t ht => csInf_le hbdd ht
      refine ⟨p, ⟨hpT, fun t h0 h1' q hqT hq => ?_⟩, ?_⟩
      · -- visibility
        have hq' : q.1 = line (t * ts) := by
          rw [hq, hpx]; simp only [line]; funext ω; simp only [Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        have hmem : t * ts ∈ St := ⟨⟨mul_nonneg h0 ht0, by nlinarith⟩, ⟨q, hqT, hq'⟩⟩
        have := hts_le _ hmem
        have hts0 : ts = 0 := by nlinarith
        apply hm
        have : p = m := by
          apply Subtype.ext; rw [hpx]; simp only [line, hts0]; simp
        rw [← this]; exact hpT
      · -- Bayes-optimality at p
        obtain ⟨w', hw', hbo'⟩ := (hTe p).1 hpT
        refine ⟨stratProfile_mem D hD σs m, fun w'' hw'' => (hbo'.2 w'' hw'').trans ?_⟩
        rw [hpx]
        simp only [line]
        rw [dot_add_smul_left, dot_add_smul_left]
        have e1 := hgmax w' hw'
        have e2 := hμbo.2 w' hbo'.1
        have : 0 ≤ 1 - ts := by linarith
        nlinarith [mul_le_mul_of_nonneg_left e1 this, mul_le_mul_of_nonneg_left e2 ht0]
    choose! Pc hPc using hex
    refine ⟨σs, fun m => if m ∈ T then m else Pc m, hselopt σs hσs, ?_⟩
    refine ⟨⟨μh μs τw α βv hτ hα hβ j0, hsub ⟨j0, rfl⟩⟩, hTc, fun m => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · by_cases h : m ∈ T
      · simp [h]
      · simp only [h, if_false]; exact (hPc m h).1.1
    · refine bo_of_profile D hD σs m m ?_
      obtain ⟨w', hw', hbo'⟩ := (hTe m).1 hm
      exact ⟨stratProfile_mem D hD σs m, fun w'' hw'' => (hbo'.2 w'' hw'').trans ((hσs m).2 w' hw')⟩
    · simp only [hm, if_false]
      exact ⟨(hPc m hm).1, bo_of_profile D hD σs m _ (hPc m hm).2⟩
  have himpTRS : ∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
      IsTRS D σ (implementedSet μs τw α βv) P := by
    set μh' := μh μs τw α βv hτ hα hβ with hμh'
    set w : Fin I → Ω → ℝ := fun j => matProf D (σv j) with hw
    set T := implementedSet μs τw α βv with hT
    have hTr : T = range μh' := hTimp
    have hkey : ∀ j k, dot (μh' j).1 (w k) ≤ dot (μh' j).1 (w j) := fun j k =>
      (hBO j).2 (w k) (hBO k).1
    haveI : Nonempty (Fin I) := ⟨j0⟩
    -- nearest point index
    obtain ⟨k₁, hk₁m, hk₁⟩ := MeasurableSelection.exists_measurable_argmax_usc (X := Belief Ω)
      (Y := Fin I) (fun p => ((-dist p.1 (μh' p.2) : ℝ) : EReal))
      (Continuous.upperSemicontinuous (continuous_coe_real_ereal.comp
        ((continuous_fst.dist ((continuous_of_discreteTopology (f := μh')).comp
          continuous_snd)).neg)))
    have hnear : ∀ m j, dist m (μh' (k₁ m)) ≤ dist m (μh' j) := by
      intro m j
      have h1 := hk₁ m
      have h2 : ((-dist m (μh' j) : ℝ) : EReal) ≤ ⨆ y : Fin I, ((-dist m (μh' y) : ℝ) : EReal) :=
        le_iSup (fun y : Fin I => ((-dist m (μh' y) : ℝ) : EReal)) j
      rw [← h1] at h2
      have := EReal.coe_le_coe_iff.1 h2
      linarith
    have hTval : (Subtype.val '' T).Finite := by rw [hTr]; exact (finite_range μh').image _
    -- first-point rule on the adviser's posteriors
    have hc : ∀ j, ∃ c, dot (μs j).1 (w j) ≤ dot (μs j).1 (w c) ∧ (μs j ∈ T → μh' c = μs j) ∧
        (μs j ∉ T → μh' c ∈ visible T (μs j)) := by
      intro j
      by_cases heq : μh' j = μs j
      · refine ⟨j, le_rfl, fun _ => heq, fun h => absurd (hTr ▸ ⟨j, heq⟩ : μs j ∈ T) h⟩
      let line : ℝ → (Ω → ℝ) := fun t => (1 - t) • (μs j).1 + t • (μh' j).1
      have hline : Continuous line := by fun_prop
      set St := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ line t ∈ Subtype.val '' T} with hSt
      have hStc : IsClosed St := isClosed_Icc.inter (hTval.isClosed.preimage hline)
      have h1 : (1:ℝ) ∈ St := ⟨⟨zero_le_one, le_rfl⟩, ⟨μh' j, hTr ▸ ⟨j, rfl⟩, by simp [line]⟩⟩
      have hbdd : BddBelow St := ⟨0, fun t ht => ht.1.1⟩
      set ts := sInf St with hts
      have htsS : ts ∈ St := hStc.csInf_mem ⟨1, h1⟩ hbdd
      have hts_le : ∀ t ∈ St, ts ≤ t := fun t ht => csInf_le hbdd ht
      obtain ⟨⟨ht0, ht1⟩, ⟨p, hpT, hpx⟩⟩ := htsS
      obtain ⟨k, rfl⟩ : ∃ k, μh' k = p := by rw [hTr] at hpT; exact hpT
      -- the chosen index
      have hvis : ∀ c, (μh' c).1 = line ts → μs j ∉ T → μh' c ∈ visible T (μs j) := by
        intro c hcx hjT
        refine ⟨hTr ▸ ⟨c, rfl⟩, fun t h0 h1' q hqT hq => ?_⟩
        have hq' : q.1 = line (t * ts) := by
          rw [hq, hcx]; simp only [line]; funext ω
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hmem : t * ts ∈ St := ⟨⟨mul_nonneg h0 ht0, by nlinarith⟩, ⟨q, hqT, hq'⟩⟩
        have := hts_le _ hmem
        have hts0 : ts = 0 := by nlinarith
        apply hjT
        have : μh' c = μs j := by
          apply Subtype.ext; rw [hcx]; simp only [line, hts0]; simp
        rw [← this]; exact hTr ▸ ⟨c, rfl⟩
      by_cases ht1' : ts = 1
      · refine ⟨j, le_rfl, fun hjT => ?_, fun hjT => hvis j (by simp [line, ht1']) hjT⟩
        exfalso
        have h0S : (0:ℝ) ∈ St := ⟨⟨le_rfl, zero_le_one⟩, ⟨μs j, hjT, by simp [line]⟩⟩
        have := hts_le 0 h0S
        linarith
      · have hlt : ts < 1 := lt_of_le_of_ne ht1 ht1'
        refine ⟨k, ?_, fun hjT => ?_, fun hjT => hvis k hpx hjT⟩
        · have e1 := hkey k j
          have e2 := hkey j k
          rw [hpx] at e1
          simp only [line] at e1
          rw [dot_add_smul_left, dot_add_smul_left] at e1
          have : 0 < 1 - ts := by linarith
          nlinarith [mul_le_mul_of_nonneg_left e2 ht0]
        · have h0S : (0:ℝ) ∈ St := ⟨⟨le_rfl, zero_le_one⟩, ⟨μs j, hjT, by simp [line]⟩⟩
          have hts0 : ts = 0 := le_antisymm (hts_le 0 h0S) ht0
          apply Subtype.ext; rw [hpx]; simp only [line, hts0]; simp
    choose c hcp using hc
    let kk : Belief Ω → Fin I := fun m => if h : m ∈ range μs then c h.choose else k₁ m
    let k : Belief Ω → Fin I := fun m =>
      @ite _ (m ∈ range μs) (Classical.propDecidable _) (kk m) (k₁ m)
    have hkm : Measurable k := measurable_ite_finite (range μs) (finite_range μs) kk k₁ hk₁m
    have hkμ : ∀ j, k (μs j) = c j := by
      intro j
      have hmem : μs j ∈ range μs := ⟨j, rfl⟩
      simp only [k, kk, hmem, if_true]
      rw [dif_pos trivial]; congr 1
      generalize_proofs h
      exact hinj h.choose_spec
    have hkn : ∀ m, m ∉ range μs → k m = k₁ m := by
      intro m hm; simp only [k, hm, if_false]
    obtain ⟨σ, hσ⟩ := exists_strat D hD (fun m => σv (k m))
      ((Measurable.of_discrete (f := σv)).comp hkm)
      (fun m => ⟨hP.1.1.2 (k m), hP.1.1.1 (k m)⟩)
    -- trusted messages are answered at themselves
    have hself : ∀ m ∈ T, μh' (k m) = m := by
      intro m hm
      by_cases hmM : m ∈ range μs
      · obtain ⟨j, rfl⟩ := hmM
        rw [hkμ]; exact (hcp j).2.1 hm
      · rw [hkn m hmM]
        obtain ⟨l, rfl⟩ : ∃ l, μh' l = m := by rw [hTr] at hm; exact hm
        have := hnear (μh' l) l
        rw [dist_self] at this
        exact (dist_le_zero.1 this).symm
    have hvisk : ∀ m, m ∉ T → μh' (k m) ∈ visible T m := by
      intro m hm
      by_cases hmM : m ∈ range μs
      · obtain ⟨j, rfl⟩ := hmM
        rw [hkμ]; exact (hcp j).2.2 hm
      · rw [hkn m hmM]
        refine ⟨hTr ▸ ⟨_, rfl⟩, fun t h0 h1 q hqT hq => ?_⟩
        obtain ⟨l, rfl⟩ : ∃ l, μh' l = q := by rw [hTr] at hqT; exact hqT
        have hd := hnear m l
        have e : dist m (μh' l) = t * dist m (μh' (k₁ m)) := by
          rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hq]
          rw [show m.1 - ((1 - t) • m.1 + t • (μh' (k₁ m)).1) = t • (m.1 - (μh' (k₁ m)).1) by
            module]
          rw [norm_smul, Real.norm_of_nonneg h0]
        rw [e] at hd
        have hpos : 0 ≤ dist m (μh' (k₁ m)) := dist_nonneg
        have hz : dist m (μh' (k₁ m)) = 0 := by nlinarith
        apply hm
        rw [dist_eq_zero.1 hz]; exact hTr ▸ ⟨_, rfl⟩
    refine ⟨σ, fun m => if m ∈ T then m else μh' (k m), ?_, ?_⟩
    · apply hoptimal
      apply hgood σv Uv hP σ (fun m i => by rw [hσ m]; exact hguar (k m) i)
      intro i
      rw [hσ, hkμ, lpProfile_eq]
      exact (hcp i).1
    · refine ⟨⟨μh' j0, by rw [hTr]; exact ⟨j0, rfl⟩⟩, ?_, fun m => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [hTr]; exact (finite_range μh').isCompact
      · by_cases h : m ∈ T
        · simp [h]
        · simp only [h, if_false]; rw [hTr]; exact ⟨_, rfl⟩
      · refine bo_of_profile D hD σ m m ?_
        rw [hσ m]
        have := hBO (k m)
        rw [hself m hm] at this
        exact this
      · simp only [hm, if_false]
        exact ⟨hvisk m hm, bo_of_profile D hD σ m _ (by rw [hσ m]; exact hBO (k m))⟩
  refine ⟨⟨hsad1, hsad2⟩, hBO', himpTRS, hsub, fun S hS μ hμ => hS μ hμ, hsel, hselopt, hregTRS, ?_⟩
  · -- connectedness
    set C : Set (Ω → ℝ) := {w | w ∈ feasibleProfiles D ∧ ∀ i, Uv i ≤ dot (μs i).1 w} with hC
    have hreg : guaranteeRegion D μs Uv = {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w} := by
      ext μ; constructor
      · rintro ⟨w, hbo, hg⟩; exact ⟨w, ⟨hbo.1, hg⟩, hbo⟩
      · rintro ⟨w, ⟨_, hg⟩, hbo⟩; exact ⟨w, hbo, hg⟩
    rw [hreg]
    apply bo_region_connected D hD C (fun w hw => hw.1) ⟨_, (hBO j0).1, hguar j0⟩
    · apply hWc.of_isClosed_subset _ (fun w hw => hw.1)
      have : C = feasibleProfiles D ∩ ⋂ i, {w : Ω → ℝ | Uv i ≤ dot (μs i).1 w} := by
        ext w; simp [C]
      rw [this]
      exact hWc.isClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
        (by unfold dot; fun_prop))
    · intro x hx y hy a b ha hb hab
      refine ⟨hWconv hx.1 hy.1 ha hb hab, fun i => ?_⟩
      rw [dot_add_smul]
      have := mul_le_mul_of_nonneg_left (hx.2 i) ha
      have := mul_le_mul_of_nonneg_left (hy.2 i) hb
      have e : Uv i = a * Uv i + b * Uv i := by rw [← add_mul, hab, one_mul]
      linarith
    · intro w hw v hv hle
      refine ⟨hv, fun i => (hw.2 i).trans ?_⟩
      unfold dot
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) ((μs i).2.1 ω)

end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω)
    (hD : D.IsAdmissible) [Fintype D.Θ] [Fintype D.A] {I : ℕ} (μ₀ : Belief Ω)
    (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hfin : IsFiniteAdvice μ₀ μs τw) (α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    optValue D (finiteTau μs τw) α = lpPrimalValue D μs τw α ∧
      lpPrimalValue D μs τw α = lpDualValue D μs τw α ∧
      (∃ σv Uv, IsPrimalOptimal D μs τw α σv Uv) ∧
      (∃ βv Ub, IsDualOptimal D μs τw α βv Ub) ∧
      ∀ σv Uv βv Ub, IsPrimalOptimal D μs τw α σv Uv → IsDualOptimal D μs τw α βv Ub →
        ((∀ σv', IsStrategyMatrix D σv' →
            lpGamePayoff D μs τw α σv' βv ≤ lpGamePayoff D μs τw α σv βv) ∧
          ∀ βv', IsReportMatrix βv' →
            lpGamePayoff D μs τw α σv βv ≤ lpGamePayoff D μs τw α σv βv') ∧
        (∀ (j : Fin I) (μ : Belief Ω), μ.1 = interimBelief μs τw α βv j →
            IsBayesOptimalProfile D μ (lpProfile D σv j)) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (implementedSet μs τw α βv) P) ∧
        implementedSet μs τw α βv ⊆ guaranteeRegion D μs Uv ∧
        (∀ S : Set (Belief Ω), (∀ μ ∈ S, ∃ w, IsBayesOptimalProfile D μ w ∧
            ∀ i, Uv i ≤ dot (μs i).1 w) → S ⊆ guaranteeRegion D μs Uv) ∧
        (∃ σ : AgentStrat D, ∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) ∧
        (∀ σ : AgentStrat D, (∀ m, stratProfile D σ m ∈ guaranteeProfiles D μs Uv ∧
            ∀ w ∈ guaranteeProfiles D μs Uv, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
              IsOptimal D (finiteTau μs τw) α σ) ∧
        (∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω), IsOptimal D (finiteTau μs τw) α σ ∧
            IsTRS D σ (guaranteeRegion D μs Uv) P) ∧
        IsConnected (guaranteeRegion D μs Uv) :=
  main_proof D hD μ₀ μs τw hfin α hα
