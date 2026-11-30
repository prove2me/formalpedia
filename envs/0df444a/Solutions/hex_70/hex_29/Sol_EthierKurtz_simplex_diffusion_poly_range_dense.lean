-- Prove2me | solution 1 for EthierKurtz.simplex_diffusion_poly_range_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:52:27.965779+00:00
-- url     : https://prove2.me/submissions/088483e6-6beb-41dc-9320-44d92ea42b7d

import Definitions.hex_42.hex_bb.Def_EthierKurtz_WFState
import Definitions.hex_82.hex_09.Def_EthierKurtz_simplexDiffusionGraph
import Theorems.hex_60.hex_2b.Thm_EthierKurtz_simplexDiffusionOperator_nonpos_of_isMax

open Filter MvPolynomial
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-! ### Calculus of polynomial functions -/

theorem hasFDerivAt_eval (p : P) (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ => eval y p)
      (∑ i, eval x (pderiv i p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact (hp x).add (hq x)
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    have h1 : HasFDerivAt (fun y : Fin d → ℝ => eval y p * y j)
        (eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j +
          x j • ∑ i, eval x (pderiv i p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
      (hp x).mul (hasFDerivAt_apply j x)
    refine h1.congr_fderiv ?_
    ext v
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, Finset.mul_sum,
      Finset.sum_add_distrib, Pi.single_apply]
    simp only [apply_ite, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [map_one, mul_one, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_right_inj]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem fderiv_eval_apply (p : P) (x v : Fin d → ℝ) :
    fderiv ℝ (fun y : Fin d → ℝ => eval y p) x v = ∑ i, v i * eval x (pderiv i p) := by
  rw [(hasFDerivAt_eval p x).fderiv]
  simp [mul_comm]

theorem fderiv_eval_single (p : P) (x : Fin d → ℝ) (k : Fin d) :
    fderiv ℝ (fun y : Fin d → ℝ => eval y p) x (Pi.single k 1) = eval x (pderiv k p) := by
  rw [fderiv_eval_apply]
  simp [Pi.single_apply]

theorem contDiff_eval (n : WithTop ℕ∞) (p : P) :
    ContDiff ℝ n (fun y : Fin d → ℝ => eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

/-- The neutral (drift-free) Wright–Fisher operator on polynomials. -/
noncomputable def G0 (u : P) : P :=
  ∑ i, ∑ j, C (1 / 2 : ℝ) * (X i * (C (if i = j then 1 else 0) - X j)) *
    pderiv i (pderiv j u)

/-- The simplex operator with polynomial drift `α`. -/
noncomputable def Gp (α : Fin d → P) (u : P) : P := G0 u + ∑ i, α i * pderiv i u

theorem op_eval (b : WFState d → Fin d → ℝ) (p : P) (x : WFState d) :
    simplexDiffusionOperator b (fun y => eval y p) x =
      eval x.val (G0 p) + ∑ i, b x i * eval x.val (pderiv i p) := by
  unfold simplexDiffusionOperator G0
  have h1 : ∀ j, (fun y : Fin d → ℝ => fderiv ℝ (fun y => eval y p) y (Pi.single j 1)) =
      fun y => eval y (pderiv j p) := fun j => by funext y; exact fderiv_eval_single p y j
  simp only [h1, fderiv_eval_single, map_sum, map_mul, eval_C, eval_X, map_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem op_eval_poly (α : Fin d → P) (p : P) (x : WFState d) :
    simplexDiffusionOperator (fun y i => eval y.val (α i)) (fun y => eval y p) x =
      eval x.val (Gp α p) := by
  rw [op_eval]; simp [Gp]

/-! ### The simplex and the sup norm of polynomials on it -/

theorem isCompact_simplexSet (d : ℕ) :
    IsCompact {p : Fin d → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {p : Fin d → ℝ | ∀ i, 0 ≤ p i} := by
      have : {p : Fin d → ℝ | ∀ i, 0 ≤ p i} = ⋂ i, {p : Fin d → ℝ | 0 ≤ p i} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {p : Fin d → ℝ | ∑ i, p i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ ≤ 1 := hp.2

instance compactSpace_WFState (d : ℕ) : CompactSpace (WFState d) :=
  isCompact_iff_compactSpace.mp (isCompact_simplexSet d)

theorem WFState.coord_le_one (x : WFState d) (i : Fin d) : x.val i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)).trans x.2.2

theorem WFState.coord_nonneg (x : WFState d) (i : Fin d) : 0 ≤ x.val i := x.2.1 i

/-- The zero vector lies in the simplex. -/
def WFState.zero : WFState d := ⟨0, fun _ => le_rfl, by simp⟩

/-- A polynomial restricted to the simplex as a bounded continuous function. -/
noncomputable def polyB (p : P) : BoundedContinuousFunction (WFState d) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : WFState d => eval x.val p, (contDiff_eval 0 p).continuous.comp continuous_subtype_val⟩

@[simp] theorem polyB_apply (p : P) (x : WFState d) : polyB p x = eval x.val p := rfl

/-- Sup norm of a polynomial over the simplex. -/
noncomputable def nK (p : P) : ℝ := ‖polyB p‖

theorem nK_nonneg (p : P) : 0 ≤ nK p := norm_nonneg _

theorem abs_eval_le_nK (p : P) (x : WFState d) : |eval x.val p| ≤ nK p := by
  have := (polyB p).norm_coe_le_norm x
  simpa [Real.norm_eq_abs, nK] using this

theorem nK_le {p : P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : WFState d, |eval x.val p| ≤ c) :
    nK p ≤ c :=
  (BoundedContinuousFunction.norm_le hc).2 fun x => by simpa [Real.norm_eq_abs] using h x

theorem nK_add_le (p q : P) : nK (p + q) ≤ nK p + nK q :=
  nK_le (add_nonneg (nK_nonneg _) (nK_nonneg _)) fun x => by
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_eval_le_nK p x) (abs_eval_le_nK q x))

theorem nK_sub_le (p q : P) : nK (p - q) ≤ nK p + nK q :=
  nK_le (add_nonneg (nK_nonneg _) (nK_nonneg _)) fun x => by
    rw [map_sub]
    exact (abs_sub _ _).trans (add_le_add (abs_eval_le_nK p x) (abs_eval_le_nK q x))

theorem nK_mul_le (p q : P) : nK (p * q) ≤ nK p * nK q :=
  nK_le (mul_nonneg (nK_nonneg _) (nK_nonneg _)) fun x => by
    rw [map_mul, abs_mul]
    exact mul_le_mul (abs_eval_le_nK p x) (abs_eval_le_nK q x) (abs_nonneg _) (nK_nonneg _)

theorem nK_C_mul (c : ℝ) (p : P) : nK (C c * p) = |c| * nK p := by
  apply le_antisymm
  · exact nK_le (mul_nonneg (abs_nonneg _) (nK_nonneg _)) fun x => by
      rw [map_mul, eval_C, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_eval_le_nK p x) (abs_nonneg _)
  · rcases eq_or_ne c 0 with hc | hc
    · simp [hc, nK_nonneg]
    · have : nK p ≤ |c|⁻¹ * nK (C c * p) := by
        refine nK_le (mul_nonneg (inv_nonneg.2 (abs_nonneg _)) (nK_nonneg _)) fun x => ?_
        have h := abs_eval_le_nK (C c * p) x
        rw [map_mul, eval_C, abs_mul] at h
        rw [le_inv_mul_iff₀ (abs_pos.2 hc)]; exact h
      have hc' : 0 < |c| := abs_pos.2 hc
      calc |c| * nK p ≤ |c| * (|c|⁻¹ * nK (C c * p)) := mul_le_mul_of_nonneg_left this hc'.le
        _ = nK (C c * p) := by field_simp

theorem nK_sum_le {ι : Type*} (s : Finset ι) (f : ι → P) :
    nK (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nK (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact nK_le le_rfl fun x => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nK_add_le _ _).trans (add_le_add le_rfl ih)

theorem nK_neg (p : P) : nK (-p) = nK p := by
  have := nK_C_mul (-1) p
  simpa using this

instance instNonemptyWF (d : ℕ) : Nonempty (WFState d) := ⟨WFState.zero⟩

theorem exists_nK_eq (p : P) : ∃ x : WFState d, nK p = |eval x.val p| := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := WFState d))
    ((continuous_abs.comp (polyB p).continuous).continuousOn)
  refine ⟨x, le_antisymm (nK_le (abs_nonneg _) fun y => ?_) (abs_eval_le_nK p x)⟩
  exact hx (Set.mem_univ y)

/-! ### Dissipativity for polynomial drifts -/

/-- Inward boundary conditions for a polynomial drift. -/
def Inward (α : Fin d → P) : Prop :=
  (∀ x : WFState d, ∀ i, x.val i = 0 → 0 ≤ eval x.val (α i)) ∧
  (∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, eval x.val (α i)) ≤ 0)

theorem Gp_nonpos_of_isMax (α : Fin d → P) (hα : Inward α) (w : P) (x : WFState d)
    (hmax : ∀ y : WFState d, eval y.val w ≤ eval x.val w) : eval x.val (Gp α w) ≤ 0 := by
  rw [← op_eval_poly]
  exact simplexDiffusionOperator_nonpos_of_isMax _ hα.1 hα.2 _ (contDiff_eval 2 w) x hmax

theorem dissipative (α : Fin d → P) (hα : Inward α) (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (w : P) : μ * nK w ≤ nK (C μ * w - C ν * Gp α w) := by
  have key : ∀ w : P, ∀ x : WFState d, nK w = eval x.val w →
      μ * nK w ≤ nK (C μ * w - C ν * Gp α w) := by
    intro w x hx
    have hmax : ∀ y : WFState d, eval y.val w ≤ eval x.val w := fun y =>
      hx ▸ (le_abs_self _).trans (abs_eval_le_nK w y)
    have hG := Gp_nonpos_of_isMax α hα w x hmax
    have h2 := abs_eval_le_nK (C μ * w - C ν * Gp α w) x
    rw [map_sub, map_mul, map_mul, eval_C, eval_C] at h2
    rw [hx]
    nlinarith [le_abs_self (μ * eval x.val w - ν * eval x.val (Gp α w))]
  obtain ⟨x, hx⟩ := exists_nK_eq w
  rcases le_or_gt 0 (eval x.val w) with h | h
  · exact key w x (by rw [hx, abs_of_nonneg h])
  · have h1 := key (-w) x (by rw [nK_neg, hx, abs_of_neg h, map_neg])
    have hlin : Gp α (-w) = -Gp α w := by
      simp only [Gp, G0, map_neg, mul_neg, Finset.sum_neg_distrib]; ring
    rw [nK_neg, hlin] at h1
    have : C μ * -w - C ν * -Gp α w = -(C μ * w - C ν * Gp α w) := by ring
    rwa [this, nK_neg] at h1

end EthierKurtz.SR


open Filter MvPolynomial
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-! ### Polynomials vanishing on the simplex -/

theorem eq_zero_of_eval_K (p : P) (h : ∀ x : WFState d, eval x.val p = 0) : p = 0 := by
  have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  refine funext_set (fun _ => Set.Icc (0 : ℝ) (1 / ((d : ℝ) + 1)))
    (fun _ => Set.Icc_infinite hpos) fun y hy => ?_
  have hy' : ∀ i, y i ∈ Set.Icc (0 : ℝ) (1 / ((d : ℝ) + 1)) := fun i => hy i (Set.mem_univ i)
  have hmem : (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := by
    refine ⟨fun i => (hy' i).1, ?_⟩
    calc ∑ i, y i ≤ ∑ _i : Fin d, 1 / ((d : ℝ) + 1) := Finset.sum_le_sum fun i _ => (hy' i).2
      _ = d / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  simpa using h ⟨y, hmem⟩

theorem eq_of_eval_K (p q : P) (h : ∀ x : WFState d, eval x.val p = eval x.val q) : p = q := by
  have := eq_zero_of_eval_K (p - q) fun x => by simp [h x]
  exact sub_eq_zero.1 this

theorem eq_zero_of_nK_zero (p : P) (h : nK p ≤ 0) : p = 0 :=
  eq_zero_of_eval_K p fun x => abs_eq_zero.1 (le_antisymm ((abs_eval_le_nK p x).trans h)
    (abs_nonneg _))

/-! ### Degree bounds -/

theorem finsupp_sum_tsub_single (s : Fin d →₀ ℕ) (i : Fin d) (hs : 1 ≤ s i) :
    ((s - Finsupp.single i 1).sum fun _ e => e) + 1 = s.sum fun _ e => e := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have h1 : ∀ j, (s - Finsupp.single i 1 : Fin d →₀ ℕ) j + (Finsupp.single i 1 : Fin d →₀ ℕ) j
      = s j := by
    intro j
    rw [Finsupp.tsub_apply]
    by_cases hj : j = i
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hj]
  calc (∑ j, (s - Finsupp.single i 1 : Fin d →₀ ℕ) j) + 1
      = ∑ j, (s - Finsupp.single i 1 : Fin d →₀ ℕ) j
          + ∑ j, (Finsupp.single i 1 : Fin d →₀ ℕ) j := by
        simp [Finsupp.single_apply]
    _ = ∑ j, s j := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => h1 j

theorem totalDegree_pderiv_le (p : P) (i : Fin d) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree ∨ pderiv i p = 0 := by
  classical
  by_cases h0 : pderiv i p = 0
  · exact Or.inr h0
  left
  have hp : p = ∑ s ∈ p.support, monomial s (coeff s p) := p.as_sum
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    conv_lhs => rw [hp, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    rw [pderiv_monomial]
    by_cases hsi : s i = 0
    · simp [hsi]
    · refine (totalDegree_monomial_le _ _).trans ?_
      have h1 := finsupp_sum_tsub_single s i (Nat.one_le_iff_ne_zero.2 hsi)
      have h2 := le_totalDegree hs
      show ((s - Finsupp.single i 1).sum fun _ e => e) ≤ p.totalDegree - 1
      generalize p.totalDegree = D at h2 ⊢
      generalize ((s - Finsupp.single i 1).sum fun _ e => e) = A at h1 ⊢
      omega
  have hpos : 1 ≤ p.totalDegree := by
    by_contra hc
    push Not at hc
    have : p.totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.1 this
    exact h0 (by rw [hc, pderiv_C])
  omega

theorem pderiv_pderiv_eq_zero_of_le_one (u : P) (h : u.totalDegree ≤ 1) (i j : Fin d) :
    pderiv i (pderiv j u) = 0 := by
  rcases totalDegree_pderiv_le u j with h1 | h1
  · have : (pderiv j u).totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.1 this
    rw [hc, pderiv_C]
  · rw [h1, map_zero]

theorem totalDegree_pderiv_pderiv (u : P) (i j : Fin d) :
    (pderiv i (pderiv j u)).totalDegree + 2 ≤ u.totalDegree ∨ pderiv i (pderiv j u) = 0 := by
  rcases totalDegree_pderiv_le (pderiv j u) i with h1 | h1
  · rcases totalDegree_pderiv_le u j with h2 | h2
    · left; omega
    · right; rw [h2, map_zero]
  · right; exact h1

theorem totalDegree_G0_le (u : P) : (G0 u).totalDegree ≤ u.totalDegree := by
  unfold G0
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  have hc : (C (1 / 2 : ℝ) * (X i * (C (if i = j then (1:ℝ) else 0) - X j)) : P).totalDegree
      ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    have h3 : (C (if i = j then (1:ℝ) else 0) - X j : P).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]; omega
    have h4 : (X i : P).totalDegree ≤ 1 := by simp
    omega
  rcases totalDegree_pderiv_pderiv u i j with h | h
  · refine (totalDegree_mul _ _).trans ?_
    omega
  · rw [h, mul_zero, totalDegree_zero]; exact Nat.zero_le _

/-! ### Linearity of `G0` -/

theorem G0_add (u v : P) : G0 (u + v) = G0 u + G0 v := by
  simp only [G0, map_add, mul_add, Finset.sum_add_distrib]

theorem G0_C_mul (c : ℝ) (u : P) : G0 (C c * u) = C c * G0 u := by
  simp only [G0, pderiv_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem G0_neg (u : P) : G0 (-u) = -G0 u := by
  have := G0_C_mul (-1) u
  simpa using this

theorem G0_sub (u v : P) : G0 (u - v) = G0 u - G0 v := by
  rw [sub_eq_add_neg, G0_add, G0_neg, ← sub_eq_add_neg]

theorem G0_zero : G0 (0 : P) = 0 := by simp [G0]

theorem Gp_zero_drift (u : P) : Gp (fun _ => (0 : P)) u = G0 u := by simp [Gp]

theorem inward_zero : Inward (fun _ : Fin d => (0 : P)) := by
  refine ⟨fun x i _ => by simp, fun x _ => by simp⟩

/-! ### The neutral resolvent `J s` -/

theorem J_unique (s : ℝ) (hs : 0 ≤ s) (u v : P)
    (h : u - C s * G0 u = v - C s * G0 v) : u = v := by
  have h0 : (u - v) - C s * G0 (u - v) = 0 := by rw [G0_sub]; linear_combination h
  have hd := dissipative (fun _ => (0 : P)) inward_zero 1 s zero_le_one hs (u - v)
  simp only [Gp_zero_drift, map_one, one_mul] at hd
  rw [h0] at hd
  have : nK (0 : P) = 0 := le_antisymm (nK_le le_rfl fun x => by simp) (nK_nonneg _)
  rw [this] at hd
  exact sub_eq_zero.1 (eq_zero_of_nK_zero _ hd)

theorem J_exists (s : ℝ) (hs : 0 ≤ s) (g : P) : ∃ u : P, u - C s * G0 u = g := by
  set n := g.totalDegree
  set W := restrictTotalDegree (Fin d) ℝ n
  have hW : ∀ u ∈ W, u - C s * G0 u ∈ W := by
    intro u hu
    rw [mem_restrictTotalDegree] at hu ⊢
    refine (totalDegree_sub _ _).trans (max_le hu ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_G0_le u).trans hu
  let L : W →ₗ[ℝ] W :=
    { toFun := fun u => ⟨u.1 - C s * G0 u.1, hW u.1 u.2⟩
      map_add' := fun u v => by
        ext1; simp only [Submodule.coe_add, G0_add]; ring
      map_smul' := fun c u => by
        ext1
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_C_mul, G0_C_mul]; ring }
  have hinj : Function.Injective L := by
    intro u v huv
    have : u.1 - C s * G0 u.1 = v.1 - C s * G0 v.1 := congrArg Subtype.val huv
    exact Subtype.ext (J_unique s hs _ _ this)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨u, hu⟩ := hsurj ⟨g, by rw [mem_restrictTotalDegree]⟩
  exact ⟨u.1, congrArg Subtype.val hu⟩

/-- The neutral Wright–Fisher resolvent `(I - s G0)⁻¹` on polynomials. -/
noncomputable def J (s : ℝ) (g : P) : P :=
  if hs : 0 ≤ s then Classical.choose (J_exists s hs g) else 0

theorem J_spec (s : ℝ) (hs : 0 ≤ s) (g : P) : J s g - C s * G0 (J s g) = g := by
  unfold J; rw [dif_pos hs]; exact Classical.choose_spec (J_exists s hs g)

theorem J_eq_of (s : ℝ) (hs : 0 ≤ s) (g u : P) (h : u - C s * G0 u = g) : J s g = u :=
  J_unique s hs _ _ (by rw [J_spec s hs, h])

theorem J_add (s : ℝ) (hs : 0 ≤ s) (g h : P) : J s (g + h) = J s g + J s h := by
  refine J_eq_of s hs _ _ ?_
  rw [G0_add]
  linear_combination J_spec s hs g + J_spec s hs h

theorem J_C_mul (s : ℝ) (hs : 0 ≤ s) (c : ℝ) (g : P) : J s (C c * g) = C c * J s g := by
  refine J_eq_of s hs _ _ ?_
  rw [G0_C_mul]
  linear_combination C c * J_spec s hs g

theorem J_zero (s : ℝ) (hs : 0 ≤ s) : J s (0 : P) = 0 :=
  J_eq_of s hs _ _ (by simp [G0_zero])

theorem J_sub (s : ℝ) (hs : 0 ≤ s) (g h : P) : J s (g - h) = J s g - J s h := by
  refine J_eq_of s hs _ _ ?_
  rw [G0_sub]
  linear_combination J_spec s hs g - J_spec s hs h

theorem J_sum (s : ℝ) (hs : 0 ≤ s) {ι : Type*} (t : Finset ι) (g : ι → P) :
    J s (∑ i ∈ t, g i) = ∑ i ∈ t, J s (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [J_zero s hs]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J_add s hs, ih]

theorem nK_J_le (s : ℝ) (hs : 0 ≤ s) (g : P) : nK (J s g) ≤ nK g := by
  have hd := dissipative (fun _ => (0 : P)) inward_zero 1 s zero_le_one hs (J s g)
  simp only [Gp_zero_drift, map_one, one_mul] at hd
  rwa [J_spec s hs] at hd

theorem J_one (s : ℝ) (hs : 0 ≤ s) : J s (1 : P) = 1 :=
  J_eq_of s hs _ _ (by simp [G0])

end EthierKurtz.SR


open Filter MvPolynomial
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

theorem pderiv_comm (i j : Fin d) (p : P) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, Pi.single_apply]
    rw [hp]
    split_ifs <;> simp <;> ring

/-- Affine drift `c - m x`. -/
noncomputable def aff (c : Fin d → ℝ) (m : ℝ) : Fin d → P := fun j => C (c j) - C m * X j

theorem inward_aff (c : Fin d → ℝ) (m : ℝ) (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, c j ≤ m) :
    Inward (aff c m) := by
  refine ⟨fun x i hi => ?_, fun x hx => ?_⟩
  · simp [aff, hi, hc i]
  · simp only [aff, map_sub, map_mul, eval_C, eval_X, Finset.sum_sub_distrib, ← Finset.mul_sum, hx]
    linarith

theorem sum_sum_ite_left {M : Type*} [AddCommMonoid M] (k : Fin d) (f : Fin d → Fin d → M) :
    ∑ i, ∑ j, (if i = k then f i j else 0) = ∑ j, f k j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem sum_sum_ite_right {M : Type*} [AddCommMonoid M] (k : Fin d) (f : Fin d → Fin d → M) :
    ∑ i, ∑ j, (if j = k then f i j else 0) = ∑ i, f i k :=
  Finset.sum_congr rfl fun i _ => by simp

theorem pderiv_G0_term (k i j : Fin d) (u : P) :
    pderiv k (C (1 / 2 : ℝ) * (X i * (C (if i = j then 1 else 0) - X j)) * pderiv i (pderiv j u))
      = C (1 / 2 : ℝ) * (X i * (C (if i = j then 1 else 0) - X j)) *
          pderiv i (pderiv j (pderiv k u))
        + ((if i = k then C (1 / 2 : ℝ) * (C (if i = j then 1 else 0) - X j) *
              pderiv i (pderiv j u) else 0)
          - (if j = k then C (1 / 2 : ℝ) * X i * pderiv i (pderiv j u) else 0)) := by
  have hc : pderiv k (pderiv i (pderiv j u)) = pderiv i (pderiv j (pderiv k u)) := by
    rw [pderiv_comm k i, pderiv_comm k j]
  simp only [Derivation.leibniz, pderiv_C, pderiv_X, map_sub, smul_eq_mul, Pi.single_apply, hc]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring

theorem pderiv_G0 (k : Fin d) (u : P) :
    pderiv k (G0 u) = G0 (pderiv k u) + C (1 / 2 : ℝ) * pderiv k (pderiv k u)
      - ∑ j, X j * pderiv j (pderiv k u) := by
  unfold G0
  simp only [map_sum, pderiv_G0_term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_sum_ite_left, sum_sum_ite_right]
  have e1 : ∀ i : Fin d, pderiv i (pderiv k u) = pderiv k (pderiv i u) :=
    fun i => pderiv_comm _ _ _
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, apply_ite C, map_one, map_zero, mul_one,
    mul_zero, ite_mul, zero_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  simp only [e1]
  have e2 : ∑ x, C (1 / 2 : ℝ) * X x * pderiv k (pderiv x u)
      = C (1 / 2 : ℝ) * ∑ x, X x * pderiv k (pderiv x u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e2]
  have h2 : (C (1 / 2 : ℝ) : P) * 2 = 1 := by
    have : (C (1 / 2 : ℝ) : P) * C 2 = 1 := by rw [← C_mul]; norm_num
    rw [← this, map_ofNat]
  linear_combination (-(∑ x, X x * pderiv k (pderiv x u))) * h2


/-- Shifted constant part of the drift. -/
noncomputable def shiftC (c : Fin d → ℝ) (k : Fin d) : Fin d → ℝ := fun j => c j + if j = k then 1 / 2 else 0

theorem pderiv_Gp_aff (c : Fin d → ℝ) (m : ℝ) (k : Fin d) (u : P) :
    pderiv k (Gp (aff c m) u) =
      Gp (aff (shiftC c k) (m + 1)) (pderiv k u) - C m * pderiv k u := by
  unfold Gp
  rw [map_add, pderiv_G0, map_sum]
  have e1 : ∀ i, pderiv k (aff c m i * pderiv i u) =
      (if i = k then -C m * pderiv i u else 0) + aff c m i * pderiv i (pderiv k u) := by
    intro i
    simp only [aff, Derivation.leibniz, map_sub, pderiv_C, pderiv_X, Derivation.leibniz,
      smul_eq_mul, Pi.single_apply, pderiv_comm k i]
    by_cases hik : i = k <;> simp [hik] <;> ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e2 : ∀ i, aff (shiftC c k) (m + 1) i * pderiv i (pderiv k u) =
      aff c m i * pderiv i (pderiv k u) + (if i = k then C (1 / 2 : ℝ) * pderiv k (pderiv k u)
        else 0) - X i * pderiv i (pderiv k u) := by
    intro i
    simp only [aff, shiftC, map_add, map_add, apply_ite C, map_zero]
    by_cases hik : i = k <;> simp [hik] <;> ring
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- Iterated partial derivative along a list of coordinates. -/
noncomputable def pd : List (Fin d) → P → P
  | [], u => u
  | k :: γ, u => pderiv k (pd γ u)

@[simp] theorem pd_nil (u : P) : pd [] u = u := rfl
@[simp] theorem pd_cons (k : Fin d) (γ : List (Fin d)) (u : P) :
    pd (k :: γ) u = pderiv k (pd γ u) := rfl

theorem pd_add (γ : List (Fin d)) (u v : P) : pd γ (u + v) = pd γ u + pd γ v := by
  induction γ with
  | nil => rfl
  | cons k γ ih => simp [ih]

theorem pd_sub (γ : List (Fin d)) (u v : P) : pd γ (u - v) = pd γ u - pd γ v := by
  induction γ with
  | nil => rfl
  | cons k γ ih => simp [ih]

theorem pd_C_mul (γ : List (Fin d)) (a : ℝ) (u : P) : pd γ (C a * u) = C a * pd γ u := by
  induction γ with
  | nil => rfl
  | cons k γ ih => simp [ih, pderiv_C_mul]

theorem pd_G0 (γ : List (Fin d)) : ∃ c : Fin d → ℝ, ∃ z : ℝ,
    (∀ j, 0 ≤ c j) ∧ (∑ j, c j ≤ γ.length) ∧ 0 ≤ z ∧
    ∀ u : P, pd γ (G0 u) = Gp (aff c γ.length) (pd γ u) - C z * pd γ u := by
  induction γ with
  | nil =>
    refine ⟨0, 0, fun _ => le_rfl, by simp, le_rfl, fun u => ?_⟩
    simp [Gp, aff]
  | cons k γ ih =>
    obtain ⟨c, z, hc, hsum, hz, h⟩ := ih
    refine ⟨shiftC c k, z + γ.length, fun j => ?_, ?_, by positivity, fun u => ?_⟩
    · unfold shiftC; split_ifs <;> linarith [hc j]
    · simp only [shiftC, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [pd_cons, h u, map_sub, pderiv_Gp_aff, pderiv_C_mul, List.length_cons, Nat.cast_add,
        Nat.cast_one, pd_cons, map_add]
      ring

/-- Derivatives of the neutral resolvent are contracted. -/
theorem nK_pd_J_le (s : ℝ) (hs : 0 ≤ s) (γ : List (Fin d)) (g : P) :
    nK (pd γ (J s g)) ≤ nK (pd γ g) := by
  obtain ⟨c, z, hc, hsum, hz, h⟩ := pd_G0 γ
  have hJ := congrArg (pd γ) (J_spec s hs g)
  rw [pd_sub, pd_C_mul, h] at hJ
  set w := pd γ (J s g)
  have hd := dissipative (aff c γ.length) (inward_aff c _ hc hsum) (1 + s * z) s
    (by positivity) hs w
  have : C (1 + s * z) * w - C s * Gp (aff c γ.length) w = pd γ g := by
    rw [← hJ, map_add, map_mul, map_one]; ring
  rw [this] at hd
  have h1 : nK w ≤ (1 + s * z) * nK w := by
    have := nK_nonneg w
    nlinarith [mul_nonneg hs hz]
  linarith

end EthierKurtz.SR


open Filter MvPolynomial
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

section General

variable {σ τ : Type*}

theorem pderiv_bind₁ [Fintype σ] (ψ : σ → MvPolynomial τ ℝ) (k : τ)
    (f : MvPolynomial σ ℝ) :
    pderiv k (bind₁ ψ f) = ∑ j, bind₁ ψ (pderiv j f) * pderiv k (ψ j) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [bind₁_C_right]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hj : ∀ j, pderiv j (p * X i) = X i * pderiv j p + (if j = i then p else 0) := by
      intro j
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [add_comm]
      · simp [hji, Ne.symm hji]
    simp only [hj, map_add, map_mul, bind₁_X_right, apply_ite (bind₁ ψ), map_zero, add_mul,
      ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem eval_bind₁' (ψ : σ → MvPolynomial τ ℝ) (x : τ → ℝ) (f : MvPolynomial σ ℝ) :
    eval x (bind₁ ψ f) = eval (fun i => eval x (ψ i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [bind₁_C_right]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, bind₁_X_right, eval_X]

/-- Crude bound: a polynomial is bounded on the unit box. -/
theorem exists_bound_box (q : MvPolynomial σ ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : σ → ℝ, (∀ o, |z o| ≤ 1) → |eval z q| ≤ C := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, abs_nonneg _, fun z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    exact ⟨A + B, by positivity, fun z hz => by
      rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (hp z hz) (hq z hz))⟩
  | mul_X p i hp =>
    obtain ⟨A, hA, hp⟩ := hp
    exact ⟨A, hA, fun z hz => by
      rw [map_mul, eval_X, abs_mul]
      calc |eval z p| * |z i| ≤ A * 1 := mul_le_mul (hp z hz) (hz i) (abs_nonneg _) hA
        _ = A := mul_one A⟩

end General

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ
local notation "Q" => MvPolynomial (Option (Fin d)) ℝ

/-- The explicit Euler transport step `f ↦ f ∘ (x + s β(x))`. -/
noncomputable def V (s : ℝ) (β : Fin d → P) (f : P) : P := bind₁ (fun i => X i + C s * β i) f

theorem eval_V (s : ℝ) (β : Fin d → P) (f : P) (x : Fin d → ℝ) :
    eval x (V s β f) = eval (fun i => x i + s * eval x (β i)) f := by
  rw [V, eval_bind₁']; simp

theorem V_add (s : ℝ) (β : Fin d → P) (f g : P) : V s β (f + g) = V s β f + V s β g := by
  simp [V]

theorem V_sub (s : ℝ) (β : Fin d → P) (f g : P) : V s β (f - g) = V s β f - V s β g := by
  simp [V]

theorem V_C_mul (s : ℝ) (β : Fin d → P) (a : ℝ) (f : P) : V s β (C a * f) = C a * V s β f := by
  simp [V, bind₁_C_right]

theorem V_one (s : ℝ) (β : Fin d → P) : V s β 1 = 1 := by simp [V]

theorem V_sum (s : ℝ) (β : Fin d → P) {ι : Type*} (t : Finset ι) (g : ι → P) :
    V s β (∑ i ∈ t, g i) = ∑ i ∈ t, V s β (g i) := by
  simp [V, map_sum]

/-- First-order chain rule for the transport step. -/
theorem pderiv_V (s : ℝ) (β : Fin d → P) (k : Fin d) (f : P) :
    pderiv k (V s β f) = ∑ j, V s β (pderiv j f) *
      (C (if j = k then 1 else 0) + C s * pderiv k (β j)) := by
  rw [V, pderiv_bind₁]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_add, pderiv_X, pderiv_C_mul, Pi.single_apply, V]
  split_ifs <;> simp

/-- The step maps the simplex into itself. -/
def MapsK (s : ℝ) (β : Fin d → P) : Prop :=
  ∀ x : WFState d, (∀ i, 0 ≤ x.val i + s * eval x.val (β i)) ∧
    ∑ i, (x.val i + s * eval x.val (β i)) ≤ 1

/-- The image point of the step. -/
noncomputable def psi (s : ℝ) (β : Fin d → P) (h : MapsK s β) (x : WFState d) : WFState d :=
  ⟨fun i => x.val i + s * eval x.val (β i), (h x).1, (h x).2⟩

theorem eval_V_psi (s : ℝ) (β : Fin d → P) (h : MapsK s β) (f : P) (x : WFState d) :
    eval x.val (V s β f) = eval (psi s β h x).val f := by
  rw [eval_V]; rfl

theorem nK_V_le (s : ℝ) (β : Fin d → P) (h : MapsK s β) (f : P) : nK (V s β f) ≤ nK f :=
  nK_le (nK_nonneg _) fun x => by rw [eval_V_psi s β h]; exact abs_eval_le_nK f _

/-! ### The transport step with `s` as a polynomial variable -/

/-- Variables of `Q`: `none` is the step size `s`, `some i` is `x_i`. -/
noncomputable def Phi (β : Fin d → P) : Fin d → Q :=
  fun i => X (some i) + X none * rename some (β i)

/-- Specialization `s ↦ s₀`. -/
noncomputable def theta (s : ℝ) : Option (Fin d) → P
  | none => C s
  | some i => X i

theorem spec_rename (s : ℝ) (p : P) : bind₁ (theta s) (rename some p) = p := by
  rw [bind₁_rename]
  have : (theta (d := d) s ∘ some) = X := by funext i; rfl
  rw [this, bind₁_X_left]; rfl

theorem spec_V (s : ℝ) (β : Fin d → P) (f : P) :
    bind₁ (theta s) (bind₁ (Phi β) f) = V s β f := by
  rw [bind₁_bind₁, V]
  have : (fun i => bind₁ (theta s) (Phi β i)) = fun i => X i + C s * β i := by
    funext i
    simp only [Phi, map_add, map_mul, bind₁_X_right, spec_rename]
    rfl
  rw [this]

theorem pderiv_spec (s : ℝ) (k : Fin d) (q : Q) :
    pderiv k (bind₁ (theta s) q) = bind₁ (theta s) (pderiv (some k) q) := by
  rw [pderiv_bind₁]
  rw [Fintype.sum_option]
  simp only [theta, pderiv_C, mul_zero, zero_add, pderiv_X, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Iterated derivative in `Q` along `some`-coordinates. -/
noncomputable def pdQ : List (Fin d) → Q → Q
  | [], u => u
  | k :: γ, u => pderiv (some k) (pdQ γ u)

theorem pd_spec (s : ℝ) (γ : List (Fin d)) (q : Q) :
    pd γ (bind₁ (theta s) q) = bind₁ (theta s) (pdQ γ q) := by
  induction γ with
  | nil => rfl
  | cons k γ ih => simp only [pd_cons, pdQ, ih, pderiv_spec]

theorem pderiv_Phi (β : Fin d → P) (k l : Fin d) :
    pderiv (some k) (Phi β l) =
      C (if l = k then 1 else 0) + X none * pderiv (some k) (rename some (β l)) := by
  simp only [Phi, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
  by_cases hl : l = k
  · subst hl; simp
  · have : (some l : Option (Fin d)) ≠ some k := fun h => hl (Option.some_injective _ h)
    simp [hl, this]

theorem pderiv_bind_Phi (β : Fin d → P) (k : Fin d) (g : P) :
    pderiv (some k) (bind₁ (Phi β) g) = bind₁ (Phi β) (pderiv k g) +
      X none * ∑ l, pderiv (some k) (rename some (β l)) * bind₁ (Phi β) (pderiv l g) := by
  rw [pderiv_bind₁]
  simp only [pderiv_Phi, mul_add, Finset.sum_add_distrib, apply_ite C, map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Structure of iterated derivatives of the transported polynomial. -/
theorem pdQ_V_repr (β : Fin d → P) (γ : List (Fin d)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → Q) (j : ι → List (Fin d)),
      (∀ t, (j t).length ≤ γ.length) ∧
      ∀ f : P, pdQ γ (bind₁ (Phi β) f) = bind₁ (Phi β) (pd γ f) +
        X none * ∑ t, c t * bind₁ (Phi β) (pd (j t) f) := by
  induction γ with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun t => t.elim,
      fun f => by simp [pdQ]⟩
  | cons k γ ih =>
    obtain ⟨ι, hι, c, j, hlen, h⟩ := ih
    refine ⟨Fin d ⊕ (ι ⊕ (ι × Fin d)), inferInstance,
      Sum.elim (fun l => pderiv (some k) (rename some (β l)))
        (Sum.elim (fun t => pderiv (some k) (c t)) (fun tl => c tl.1 * pderiv (some k) (Phi β tl.2))),
      Sum.elim (fun l => l :: γ) (Sum.elim (fun t => j t) (fun tl => tl.2 :: j tl.1)),
      ?_, fun f => ?_⟩
    · rintro (l | t | ⟨t, l⟩)
      · simp
      · simp only [Sum.elim_inr, Sum.elim_inl, List.length_cons]; exact (hlen t).trans (Nat.le_succ _)
      · simp only [Sum.elim_inr, List.length_cons]; exact Nat.succ_le_succ (hlen t)
    · simp only [pdQ, h f, map_add, pd_cons, pderiv_bind_Phi, Derivation.leibniz, smul_eq_mul,
        pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false, mul_zero, add_zero, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      have e1 : ∀ x, ∑ i, X none * (c x * pderiv (some k) (Phi β i) *
          bind₁ (Phi β) (pderiv i (pd (j x) f))) =
          X none * (c x * bind₁ (Phi β) (pderiv k (pd (j x) f))) +
          ∑ i, X none * (c x * (X none * (pderiv (some k) (rename some (β i)) *
            bind₁ (Phi β) (pderiv i (pd (j x) f))))) := by
        intro x
        simp only [pderiv_Phi, mul_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_one,
          map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∀ x, X none * (bind₁ (Phi β) (pd (j x) f) * pderiv (some k) (c x)) =
          X none * (pderiv (some k) (c x) * bind₁ (Phi β) (pd (j x) f)) := fun x => by ring
      simp only [e1, e2, Finset.sum_add_distrib]
      ring

end EthierKurtz.SR


open Filter MvPolynomial
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ
local notation "Q" => MvPolynomial (Option (Fin d)) ℝ

/-- Lists of length at most `n`. -/
def LS : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | n + 1 => insert [] ((Finset.univ ×ˢ LS n).image (fun p => p.1 :: p.2))

theorem mem_LS (n : ℕ) (l : List (Fin d)) : l ∈ LS n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l <;> simp [LS]
  | succ n ih =>
    cases l with
    | nil => simp [LS]
    | cons k l =>
      simp only [LS, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, List.cons.injEq,
        List.length_cons]
      constructor
      · rintro ⟨a, b, hb, rfl, rfl⟩; have := (ih b).1 hb; omega
      · intro h; exact ⟨k, l, (ih l).2 (by omega), rfl, rfl⟩

/-- `C⁴`-type seminorm: sum of sup norms of all partial derivatives of order `≤ 4`. -/
noncomputable def N4 (u : P) : ℝ := ∑ γ ∈ LS 4, nK (pd γ u)

/-- Gradient seminorm. -/
noncomputable def N1 (u : P) : ℝ := ∑ k, nK (pderiv k u)

theorem N4_nonneg (u : P) : 0 ≤ N4 u := Finset.sum_nonneg fun _ _ => nK_nonneg _

theorem N1_nonneg (u : P) : 0 ≤ N1 u := Finset.sum_nonneg fun _ _ => nK_nonneg _

theorem nK_pd_le_N4 (γ : List (Fin d)) (hγ : γ.length ≤ 4) (u : P) : nK (pd γ u) ≤ N4 u :=
  Finset.single_le_sum (f := fun γ => nK (pd γ u)) (fun _ _ => nK_nonneg _)
    ((mem_LS 4 γ).2 hγ)

theorem nK_pderiv_le_N1 (k : Fin d) (u : P) : nK (pderiv k u) ≤ N1 u :=
  Finset.single_le_sum (f := fun k => nK (pderiv k u)) (fun _ _ => nK_nonneg _)
    (Finset.mem_univ k)

theorem N4_J_le (s : ℝ) (hs : 0 ≤ s) (g : P) : N4 (J s g) ≤ N4 g :=
  Finset.sum_le_sum fun γ _ => nK_pd_J_le s hs γ g

theorem N1_J_le (s : ℝ) (hs : 0 ≤ s) (g : P) : N1 (J s g) ≤ N1 g :=
  Finset.sum_le_sum fun k _ => by simpa using nK_pd_J_le s hs [k] g

theorem eval_spec (s : ℝ) (x : Fin d → ℝ) (q : Q) :
    eval x (bind₁ (theta s) q) = eval (fun o => Option.elim o s x) q := by
  rw [eval_bind₁']
  have : (fun o => eval x (theta s o)) = fun o => Option.elim o s x := by
    funext o; cases o <;> simp [theta]
  rw [this]

theorem evalQ_Phi (s : ℝ) (β : Fin d → P) (h : MapsK s β) (x : WFState d) (g : P) :
    eval (fun o => Option.elim o s x.val) (bind₁ (Phi β) g) = eval (psi s β h x).val g := by
  rw [← eval_spec, spec_V, eval_V_psi]

theorem V_diff_single (β : Fin d → P) (γ : List (Fin d)) (hγ : γ.length ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : MapsK s β, ∀ f : P,
      nK (pd γ (V s β f) - V s β (pd γ f)) ≤ s * C * N4 f := by
  obtain ⟨ι, hι, c, j, hlen, hrep⟩ := pdQ_V_repr β γ
  have hb : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Option (Fin d) → ℝ, (∀ o, |z o| ≤ 1) →
      |eval z (c t)| ≤ C := fun t => exists_bound_box (c t)
  choose Cb hCb0 hCb using hb
  refine ⟨∑ t, Cb t, Finset.sum_nonneg fun t _ => hCb0 t, fun s hs0 hs1 h f => ?_⟩
  refine nK_le (by have := N4_nonneg f
                   have := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hCb0 t)
                   positivity) fun x => ?_
  have hz : ∀ o, |Option.elim o s x.val| ≤ 1 := by
    intro o; cases o with
    | none => simp [abs_of_nonneg hs0, hs1]
    | some i => simp [abs_of_nonneg (x.2.1 i), WFState.coord_le_one x i]
  have key : eval x.val (pd γ (V s β f)) = eval (psi s β h x).val (pd γ f) +
      s * ∑ t, eval (fun o => Option.elim o s x.val) (c t) *
        eval (psi s β h x).val (pd (j t) f) := by
    rw [← spec_V, pd_spec, eval_spec, hrep f]
    simp only [map_add, map_mul, map_sum, evalQ_Phi s β h x]
    rw [eval_X]; rfl
  rw [map_sub, key, eval_V_psi s β h, add_sub_cancel_left]
  rw [abs_mul, abs_of_nonneg hs0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hCb t _ hz) ((abs_eval_le_nK _ _).trans
    (nK_pd_le_N4 _ ((hlen t).trans hγ) f)) (abs_nonneg _) (hCb0 t)

theorem V_stab_single (β : Fin d → P) (γ : List (Fin d)) (hγ : γ.length ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : MapsK s β, ∀ f : P,
      nK (pd γ (V s β f)) ≤ nK (pd γ f) + s * C * N4 f := by
  obtain ⟨ι, hι, c, j, hlen, hrep⟩ := pdQ_V_repr β γ
  have hb : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Option (Fin d) → ℝ, (∀ o, |z o| ≤ 1) →
      |eval z (c t)| ≤ C := fun t => exists_bound_box (c t)
  choose Cb hCb0 hCb using hb
  refine ⟨∑ t, Cb t, Finset.sum_nonneg fun t _ => hCb0 t, fun s hs0 hs1 h f => ?_⟩
  refine nK_le (by have := N4_nonneg f; have := nK_nonneg (pd γ f)
                   have := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hCb0 t)
                   positivity) fun x => ?_
  have hz : ∀ o, |Option.elim o s x.val| ≤ 1 := by
    intro o; cases o with
    | none => simp [abs_of_nonneg hs0, hs1]
    | some i => simp [abs_of_nonneg (x.2.1 i), WFState.coord_le_one x i]
  have key : eval x.val (pd γ (V s β f)) = eval (psi s β h x).val (pd γ f) +
      s * ∑ t, eval (fun o => Option.elim o s x.val) (c t) *
        eval (psi s β h x).val (pd (j t) f) := by
    rw [← spec_V, pd_spec, eval_spec, hrep f]
    simp only [map_add, map_mul, map_sum, evalQ_Phi s β h x]
    rw [eval_X]; rfl
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add (abs_eval_le_nK _ _) ?_)
  rw [abs_mul, abs_of_nonneg hs0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hCb t _ hz) ((abs_eval_le_nK _ _).trans
    (nK_pd_le_N4 _ ((hlen t).trans hγ) f)) (abs_nonneg _) (hCb0 t)

theorem V_stab (β : Fin d → P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → MapsK s β → ∀ f : P,
      N4 (V s β f) ≤ (1 + s * C) * N4 f := by
  have hb : ∀ γ : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ (γ.length ≤ 4 →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : MapsK s β, ∀ f : P,
        nK (pd γ (V s β f)) ≤ nK (pd γ f) + s * C * N4 f) := by
    intro γ
    by_cases hγ : γ.length ≤ 4
    · obtain ⟨C, hC, h⟩ := V_stab_single β γ hγ
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hγ⟩
  choose Cb hCb0 hCb using hb
  refine ⟨∑ γ ∈ LS 4, Cb γ, Finset.sum_nonneg fun γ _ => hCb0 γ, fun s hs0 hs1 h f => ?_⟩
  show ∑ γ ∈ LS 4, nK (pd γ (V s β f)) ≤ _
  calc ∑ γ ∈ LS 4, nK (pd γ (V s β f))
      ≤ ∑ γ ∈ LS 4, (nK (pd γ f) + s * Cb γ * N4 f) :=
        Finset.sum_le_sum fun γ hγ => hCb γ ((mem_LS 4 γ).1 hγ) s hs0 hs1 h f
    _ = N4 f + s * (∑ γ ∈ LS 4, Cb γ) * N4 f := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
    _ = (1 + s * ∑ γ ∈ LS 4, Cb γ) * N4 f := by ring

/-- Bound on the first derivatives of the drift. -/
noncomputable def B1 (β : Fin d → P) : ℝ := ∑ j, ∑ k, nK (pderiv k (β j))

theorem B1_nonneg (β : Fin d → P) : 0 ≤ B1 β :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nK_nonneg _

theorem N1_V_le (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (h : MapsK s β) (f : P) :
    N1 (V s β f) ≤ (1 + s * B1 β) * N1 f := by
  have hk : ∀ k, nK (pderiv k (V s β f)) ≤
      nK (pderiv k f) + s * ∑ j, nK (pderiv j f) * nK (pderiv k (β j)) := by
    intro k
    refine nK_le (add_nonneg (nK_nonneg _) (mul_nonneg hs (Finset.sum_nonneg fun j _ =>
      mul_nonneg (nK_nonneg _) (nK_nonneg _)))) fun x => ?_
    rw [pderiv_V, map_sum]
    simp only [map_mul, map_add, eval_C, eval_V_psi s β h]
    have hsplit : ∑ j, eval (psi s β h x).val (pderiv j f) *
        ((if j = k then 1 else 0) + s * eval x.val (pderiv k (β j))) =
        eval (psi s β h x).val (pderiv k f) +
          s * ∑ j, eval (psi s β h x).val (pderiv j f) * eval x.val (pderiv k (β j)) := by
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add (abs_eval_le_nK _ _) ?_)
    rw [abs_mul, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) hs
    rw [abs_mul]
    exact mul_le_mul (abs_eval_le_nK _ _) (abs_eval_le_nK _ _) (abs_nonneg _) (nK_nonneg _)
  show ∑ k, nK (pderiv k (V s β f)) ≤ _
  calc ∑ k, nK (pderiv k (V s β f))
      ≤ ∑ k, (nK (pderiv k f) + s * ∑ j, nK (pderiv j f) * nK (pderiv k (β j))) :=
        Finset.sum_le_sum fun k _ => hk k
    _ ≤ ∑ k, (nK (pderiv k f) + s * ∑ j, N1 f * nK (pderiv k (β j))) := by
        refine Finset.sum_le_sum fun k _ => add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (nK_pderiv_le_N1 j f) (nK_nonneg _)) hs)
    _ = N1 f + s * (N1 f * B1 β) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        rw [B1, Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = (1 + s * B1 β) * N1 f := by ring

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-- Point on the segment from `x` to `y`. -/
def seg (x y : WFState d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : WFState d :=
  ⟨fun i => x.val i + t * (y.val i - x.val i), fun i => by
    have := x.2.1 i; have := y.2.1 i
    nlinarith [ht.1, ht.2], by
    have hx := x.2.2; have hy := y.2.2
    have : ∑ i, (x.val i + t * (y.val i - x.val i)) =
        (1 - t) * ∑ i, x.val i + t * ∑ i, y.val i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; nlinarith [ht.1, ht.2]⟩

theorem hasDerivAt_line (w : P) (x v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => eval (fun i => x i + t * v i) w)
      (∑ k, v k * eval (fun i => x i + t * v i) (pderiv k w)) t := by
  have hline : HasDerivAt (fun t : ℝ => (fun i => x i + t * v i : Fin d → ℝ)) v t :=
    hasDerivAt_pi.2 fun i => by simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  have := (hasFDerivAt_eval w (fun i => x i + t * v i)).comp_hasDerivAt t hline
  refine this.congr_deriv ?_
  simp [mul_comm]

theorem mvt_K (w : P) (x y : WFState d) :
    |eval y.val w - eval x.val w| ≤ ∑ k, nK (pderiv k w) * |y.val k - x.val k| := by
  set v : Fin d → ℝ := fun i => y.val i - x.val i
  set φ : ℝ → ℝ := fun t => eval (fun i => x.val i + t * v i) w
  have h0 : φ 0 = eval x.val w := by simp [φ]
  have h1 : φ 1 = eval y.val w := by simp [φ, v]
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt φ
      (∑ k, v k * eval (fun i => x.val i + t * v i) (pderiv k w)) (Icc 0 1) t :=
    fun t _ => (hasDerivAt_line w x.val v t).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0:ℝ) 1,
      ‖∑ k, v k * eval (fun i => x.val i + t * v i) (pderiv k w)‖ ≤
        ∑ k, nK (pderiv k w) * |y.val k - x.val k| := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact abs_eval_le_nK (pderiv k w) (seg x y t (Ico_subset_Icc_self ht))
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  rw [h0, h1, Real.norm_eq_abs, sub_zero, mul_one] at this
  exact this

theorem taylor_K (w : P) (x y : WFState d) :
    |eval y.val w - eval x.val w - ∑ k, (y.val k - x.val k) * eval x.val (pderiv k w)| ≤
      (∑ k, |y.val k - x.val k|) ^ 2 * ∑ k, ∑ l, nK (pderiv l (pderiv k w)) := by
  set v : Fin d → ℝ := fun i => y.val i - x.val i
  set A : ℝ := ∑ k, |y.val k - x.val k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set φ : ℝ → ℝ := fun t => eval (fun i => x.val i + t * v i) w -
    t * ∑ k, v k * eval x.val (pderiv k w)
  have h0 : φ 0 = eval x.val w := by simp [φ]
  have h1 : φ 1 = eval y.val w - ∑ k, (y.val k - x.val k) * eval x.val (pderiv k w) := by
    simp [φ, v]
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt φ
      (∑ k, v k * eval (fun i => x.val i + t * v i) (pderiv k w) -
        ∑ k, v k * eval x.val (pderiv k w)) (Icc 0 1) t := by
    intro t _
    have h := (hasDerivAt_line w x.val v t).sub ((hasDerivAt_id' t).mul_const
      (∑ k, v k * eval x.val (pderiv k w)))
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0:ℝ) 1,
      ‖∑ k, v k * eval (fun i => x.val i + t * v i) (pderiv k w) -
        ∑ k, v k * eval x.val (pderiv k w)‖ ≤
        A ^ 2 * ∑ k, ∑ l, nK (pderiv l (pderiv k w)) := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, abs_mul]
    have hm := mvt_K (pderiv k w) x (seg x y t htI)
    have hseg : ∀ l, |(seg x y t htI).val l - x.val l| ≤ |y.val l - x.val l| := by
      intro l
      simp only [seg]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg htI.1]
      exact mul_le_of_le_one_left (abs_nonneg _) htI.2
    have hm2 : |eval (seg x y t htI).val (pderiv k w) - eval x.val (pderiv k w)| ≤
        A * ∑ l, nK (pderiv l (pderiv k w)) := by
      refine hm.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((hseg l).trans ?_) (nK_nonneg _)
      exact Finset.single_le_sum (f := fun l => |y.val l - x.val l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have hvk : |v k| ≤ A := Finset.single_le_sum (f := fun l => |y.val l - x.val l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    calc |v k| * |eval (fun i => x.val i + t * v i) (pderiv k w) - eval x.val (pderiv k w)|
        ≤ A * (A * ∑ l, nK (pderiv l (pderiv k w))) :=
          mul_le_mul hvk hm2 (abs_nonneg _) hA
      _ = A ^ 2 * ∑ l, nK (pderiv l (pderiv k w)) := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  rw [h0, h1, Real.norm_eq_abs, sub_zero, mul_one] at this
  have e : eval y.val w - ∑ k, (y.val k - x.val k) * eval x.val (pderiv k w) - eval x.val w =
      eval y.val w - eval x.val w - ∑ k, (y.val k - x.val k) * eval x.val (pderiv k w) := by ring
  rw [e] at this
  exact this

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

theorem abs_coef_le (x : WFState d) (i j : Fin d) :
    |eval x.val (C (1 / 2 : ℝ) * (X i * (C (if i = j then 1 else 0) - X j)) : P)| ≤ 1 := by
  simp only [map_mul, eval_C, eval_X, map_sub]
  have hi := x.2.1 i; have hj := x.2.1 j
  have hi1 := WFState.coord_le_one x i; have hj1 := WFState.coord_le_one x j
  rw [abs_le]
  constructor <;> split_ifs <;> nlinarith

theorem nK_G0_le (w : P) : nK (G0 w) ≤ ∑ i, ∑ j, nK (pd [i, j] w) := by
  refine (nK_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (nK_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  refine nK_le (nK_nonneg _) fun x => ?_
  rw [map_mul, abs_mul]
  calc _ ≤ 1 * nK (pd [i, j] w) :=
        mul_le_mul (abs_coef_le x i j) (abs_eval_le_nK _ x) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem nK_Gp_le (α : Fin d → P) (w : P) :
    nK (Gp α w) ≤ ∑ i, ∑ j, nK (pd [i, j] w) + ∑ i, nK (α i) * nK (pd [i] w) := by
  refine (nK_add_le _ _).trans (add_le_add (nK_G0_le w) ((nK_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => nK_mul_le _ _)))

theorem sum_sum_pd_le (w : P) (γ : List (Fin d)) (hγ : γ.length ≤ 2) :
    ∑ i, ∑ j, nK (pd ([i, j] ++ γ) w) ≤ (d : ℝ) ^ 2 * N4 w := by
  calc ∑ i, ∑ j, nK (pd ([i, j] ++ γ) w) ≤ ∑ _i : Fin d, ∑ _j : Fin d, N4 w :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          nK_pd_le_N4 _ (by simp; omega) w
    _ = (d : ℝ) ^ 2 * N4 w := by simp; ring

theorem pd_append (γ δ : List (Fin d)) (w : P) : pd (γ ++ δ) w = pd γ (pd δ w) := by
  induction γ with
  | nil => rfl
  | cons k γ ih => simp [ih]

theorem nK_G0_le_N4 (w : P) : nK (G0 w) ≤ (d : ℝ) ^ 2 * N4 w := by
  refine (nK_G0_le w).trans ?_
  have := sum_sum_pd_le w [] (by simp)
  simpa using this

theorem nK_G0G0_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : P, nK (G0 (G0 w)) ≤ K * N4 w := by
  have h : ∀ i j : Fin d, ∃ K : ℝ, 0 ≤ K ∧ ∀ w : P, nK (pd [i, j] (G0 w)) ≤ K * N4 w := by
    intro i j
    obtain ⟨c, z, hc, hsum, hz, hpd⟩ := pd_G0 (d := d) [i, j]
    have hs0 : 0 ≤ ∑ k, nK (aff c 2 k) := Finset.sum_nonneg fun k _ => nK_nonneg _
    refine ⟨(d : ℝ) ^ 2 + (∑ k, nK (aff c 2 k)) + z, by positivity, fun w => ?_⟩
    rw [hpd w]
    refine (nK_sub_le _ _).trans ?_
    rw [nK_C_mul, abs_of_nonneg hz]
    have h1 := nK_Gp_le (aff c ([i, j] : List (Fin d)).length) (pd [i, j] w)
    have h2 : ∑ k, ∑ l, nK (pd [k, l] (pd [i, j] w)) ≤ (d : ℝ) ^ 2 * N4 w := by
      have := sum_sum_pd_le w [i, j] (by simp)
      simpa [pd_append] using this
    have h3 : ∑ k, nK (aff c ([i, j] : List (Fin d)).length k) * nK (pd [k] (pd [i, j] w)) ≤
        (∑ k, nK (aff c 2 k)) * N4 w := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => mul_le_mul (le_of_eq (by simp)) ?_ (nK_nonneg _)
        (nK_nonneg _)
      have := nK_pd_le_N4 ([k] ++ [i, j]) (by simp) w
      simpa [pd_append] using this
    have h4 : nK (pd [i, j] w) ≤ N4 w := nK_pd_le_N4 _ (by simp) w
    have := N4_nonneg w
    nlinarith [mul_le_mul_of_nonneg_left h4 hz]
  choose K hK0 hK using h
  refine ⟨∑ i, ∑ j, K i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK0 i j,
    fun w => ?_⟩
  refine (nK_G0_le _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hK i j w

/-- Sup bound for the drift. -/
noncomputable def B0 (β : Fin d → P) : ℝ := ∑ k, nK (β k)

theorem B0_nonneg (β : Fin d → P) : 0 ≤ B0 β := Finset.sum_nonneg fun _ _ => nK_nonneg _

theorem abs_step_le (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (h : MapsK s β) (x : WFState d) :
    ∑ k, |(psi s β h x).val k - x.val k| ≤ s * B0 β := by
  simp only [psi]
  rw [B0, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (abs_eval_le_nK _ _) hs

theorem nK_V_sub_le (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (h : MapsK s β) (w : P) :
    nK (V s β w - w) ≤ s * B0 β * N1 w := by
  refine nK_le (by have := B0_nonneg β; have := N1_nonneg w; positivity) fun x => ?_
  rw [map_sub, eval_V_psi s β h]
  refine (mvt_K w x (psi s β h x)).trans ?_
  calc ∑ k, nK (pderiv k w) * |(psi s β h x).val k - x.val k|
      ≤ ∑ k, N1 w * |(psi s β h x).val k - x.val k| :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (nK_pderiv_le_N1 k w)
          (abs_nonneg _)
    _ = N1 w * ∑ k, |(psi s β h x).val k - x.val k| := by rw [Finset.mul_sum]
    _ ≤ N1 w * (s * B0 β) := mul_le_mul_of_nonneg_left (abs_step_le s hs β h x) (N1_nonneg w)
    _ = s * B0 β * N1 w := by ring

/-- One splitting step: implicit neutral step after explicit drift transport. -/
noncomputable def F (s : ℝ) (β : Fin d → P) (u : P) : P := J s (V s β u)

theorem consistency (β : Fin d → P) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : MapsK s β, ∀ u : P,
      nK (F s β u - u - C s * Gp β u) ≤ s ^ 2 * Cc * N4 u := by
  obtain ⟨K0, hK0, hG0G0⟩ := nK_G0G0_le (d := d)
  obtain ⟨CV, hCV, hV⟩ := V_stab β
  have hb : ∀ i j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h : MapsK s β,
      ∀ f : P, nK (pd [i, j] (V s β f) - V s β (pd [i, j] f)) ≤ s * C * N4 f :=
    fun i j => V_diff_single β [i, j] (by simp)
  choose Cd hCd0 hCd using hb
  set CD := ∑ i, ∑ j, Cd i j
  have hCD : 0 ≤ CD := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCd0 i j
  refine ⟨K0 * (1 + CV) + (CD + (d : ℝ) ^ 3 * B0 β) + (B0 β) ^ 2 * (d : ℝ) ^ 2,
    by have := B0_nonneg β; positivity, fun s hs0 hs1 h u => ?_⟩
  set g := V s β u
  have hJ := J_spec s hs0 g
  -- decomposition
  have hdec : F s β u - u - C s * Gp β u =
      C s * (C s * G0 (G0 (J s g))) + C s * G0 (g - u) +
        (g - u - C s * ∑ i, β i * pderiv i u) := by
    have e1 : J s g - g = C s * G0 (J s g) := by linear_combination hJ
    have e2 : G0 (J s g) = G0 g + C s * G0 (G0 (J s g)) := by
      rw [← G0_C_mul, ← G0_add, ← e1]; ring_nf
    simp only [F, Gp, G0_sub]
    linear_combination e1 + C s * e2
  rw [hdec]
  -- (a)
  have ha : nK (C s * (C s * G0 (G0 (J s g)))) ≤ s ^ 2 * (K0 * (1 + CV)) * N4 u := by
    rw [nK_C_mul, nK_C_mul, abs_of_nonneg hs0]
    have h1 := hG0G0 (J s g)
    have h2 := N4_J_le s hs0 g
    have h3 := hV s hs0 hs1 h u
    have h4 : (1 + s * CV) * N4 u ≤ (1 + CV) * N4 u :=
      mul_le_mul_of_nonneg_right (by nlinarith) (N4_nonneg u)
    have : nK (G0 (G0 (J s g))) ≤ K0 * ((1 + CV) * N4 u) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hK0)
    have hs2 : 0 ≤ s * s := mul_nonneg hs0 hs0
    calc s * (s * nK (G0 (G0 (J s g)))) = (s * s) * nK (G0 (G0 (J s g))) := by ring
      _ ≤ (s * s) * (K0 * ((1 + CV) * N4 u)) := mul_le_mul_of_nonneg_left this hs2
      _ = s ^ 2 * (K0 * (1 + CV)) * N4 u := by ring
  -- (b)
  have hb' : nK (C s * G0 (g - u)) ≤ s ^ 2 * (CD + (d : ℝ) ^ 3 * B0 β) * N4 u := by
    rw [nK_C_mul, abs_of_nonneg hs0]
    have hij : ∀ i j : Fin d, nK (pd [i, j] (g - u)) ≤ s * Cd i j * N4 u +
        s * B0 β * ((d : ℝ) * N4 u) := by
      intro i j
      have e : pd [i, j] (g - u) = (pd [i, j] (V s β u) - V s β (pd [i, j] u)) +
          (V s β (pd [i, j] u) - pd [i, j] u) := by rw [pd_sub]; ring
      rw [e]
      refine (nK_add_le _ _).trans (add_le_add (hCd i j s hs0 hs1 h u) ?_)
      refine (nK_V_sub_le s hs0 β h _).trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hs0 (B0_nonneg β)))
      calc N1 (pd [i, j] u) ≤ ∑ _k : Fin d, N4 u :=
            Finset.sum_le_sum fun k _ => by
              have := nK_pd_le_N4 [k, i, j] (by simp) u
              simpa using this
        _ = (d : ℝ) * N4 u := by simp
    have hsum : nK (G0 (g - u)) ≤ s * (CD + (d : ℝ) ^ 3 * B0 β) * N4 u := by
      refine (nK_G0_le _).trans ?_
      calc ∑ i, ∑ j, nK (pd [i, j] (g - u))
          ≤ ∑ i, ∑ j, (s * Cd i j * N4 u + s * B0 β * ((d : ℝ) * N4 u)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
        _ = s * CD * N4 u + (d : ℝ) ^ 2 * (s * B0 β * ((d : ℝ) * N4 u)) := by
            simp only [Finset.sum_add_distrib, CD, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            ring
        _ = s * (CD + (d : ℝ) ^ 3 * B0 β) * N4 u := by ring
    calc s * nK (G0 (g - u)) ≤ s * (s * (CD + (d : ℝ) ^ 3 * B0 β) * N4 u) :=
          mul_le_mul_of_nonneg_left hsum hs0
      _ = _ := by ring
  -- (c)
  have hc : nK (g - u - C s * ∑ i, β i * pderiv i u) ≤ s ^ 2 * ((B0 β) ^ 2 * (d : ℝ) ^ 2) * N4 u := by
    refine nK_le (by have := N4_nonneg u; positivity) fun x => ?_
    have ht := taylor_K u x (psi s β h x)
    have hstep : ∀ k, (psi s β h x).val k - x.val k = s * eval x.val (β k) := by
      intro k; simp [psi]
    have e : eval x.val (g - u - C s * ∑ i, β i * pderiv i u) =
        eval (psi s β h x).val u - eval x.val u -
          ∑ k, ((psi s β h x).val k - x.val k) * eval x.val (pderiv k u) := by
      simp only [g, map_sub, map_mul, eval_C, map_sum, eval_V_psi s β h, hstep, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine ht.trans ?_
    have hA := abs_step_le s hs0 β h x
    have hA0 : 0 ≤ ∑ k, |(psi s β h x).val k - x.val k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS : ∑ k, ∑ l, nK (pderiv l (pderiv k u)) ≤ (d : ℝ) ^ 2 * N4 u := by
      have := sum_sum_pd_le u [] (by simp)
      have e2 : ∑ k, ∑ l, nK (pderiv l (pderiv k u)) = ∑ l, ∑ k, nK (pd [l, k] u) := by
        rw [Finset.sum_comm]; rfl
      rw [e2]; simpa using this
    have hS0 : 0 ≤ ∑ k, ∑ l, nK (pderiv l (pderiv k u)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nK_nonneg _
    calc (∑ k, |(psi s β h x).val k - x.val k|) ^ 2 * ∑ k, ∑ l, nK (pderiv l (pderiv k u))
        ≤ (s * B0 β) ^ 2 * ((d : ℝ) ^ 2 * N4 u) :=
          mul_le_mul (pow_le_pow_left₀ hA0 hA 2) hS hS0 (sq_nonneg _)
      _ = _ := by ring
  refine (nK_add_le _ _).trans ?_
  refine (add_le_add (nK_add_le _ _) le_rfl).trans ?_
  have := add_le_add (add_le_add ha hb') hc
  refine this.trans (le_of_eq ?_)
  ring

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

theorem N4_add_le (u v : P) : N4 (u + v) ≤ N4 u + N4 v := by
  unfold N4; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun γ _ => by rw [pd_add]; exact nK_add_le _ _

theorem N4_C_mul (a : ℝ) (u : P) : N4 (C a * u) = |a| * N4 u := by
  unfold N4; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by rw [pd_C_mul, nK_C_mul]

theorem N4_zero : N4 (0 : P) = 0 := by
  have := N4_C_mul 0 (0 : P); simpa using this

theorem N4_sum_le {ι : Type*} (t : Finset ι) (g : ι → P) :
    N4 (∑ i ∈ t, g i) ≤ ∑ i ∈ t, N4 (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [N4_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (N4_add_le _ _).trans (add_le_add le_rfl ih)

theorem N1_add_le (u v : P) : N1 (u + v) ≤ N1 u + N1 v := by
  unfold N1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [map_add]; exact nK_add_le _ _

theorem N1_C_mul (a : ℝ) (u : P) : N1 (C a * u) = |a| * N1 u := by
  unfold N1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [pderiv_C_mul, nK_C_mul]

theorem N1_zero : N1 (0 : P) = 0 := by
  have := N1_C_mul 0 (0 : P); simpa using this

theorem N1_sum_le {ι : Type*} (t : Finset ι) (g : ι → P) :
    N1 (∑ i ∈ t, g i) ≤ ∑ i ∈ t, N1 (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [N1_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (N1_add_le _ _).trans (add_le_add le_rfl ih)

theorem F_add (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (u v : P) :
    F s β (u + v) = F s β u + F s β v := by
  simp [F, V_add, J_add s hs]

theorem F_C_mul (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (a : ℝ) (u : P) :
    F s β (C a * u) = C a * F s β u := by
  simp [F, V_C_mul, J_C_mul s hs]

theorem F_zero (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) : F s β (0 : P) = 0 := by
  have := F_C_mul s hs β 0 0; simpa using this

theorem F_sum (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) {ι : Type*} (t : Finset ι) (g : ι → P) :
    F s β (∑ i ∈ t, g i) = ∑ i ∈ t, F s β (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [F_zero s hs]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F_add s hs, ih]

theorem nK_F_iter (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (h : MapsK s β) (k : ℕ) (u : P) :
    nK ((F s β)^[k] u) ≤ nK u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (nK_J_le s hs _).trans ((nK_V_le s β h _).trans (ih u))

theorem N4_F_iter (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (β : Fin d → P) (h : MapsK s β)
    (CV : ℝ) (hCV : 0 ≤ CV)
    (hV : ∀ f : P, N4 (V s β f) ≤ (1 + s * CV) * N4 f) (k : ℕ) (u : P) :
    N4 ((F s β)^[k] u) ≤ (1 + s * CV) ^ k * N4 u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc N4 (F s β ((F s β)^[k] u)) ≤ (1 + s * CV) * N4 ((F s β)^[k] u) :=
          (N4_J_le s hs _).trans (hV _)
      _ ≤ (1 + s * CV) * ((1 + s * CV) ^ k * N4 u) :=
          mul_le_mul_of_nonneg_left (ih u) (by positivity)
      _ = _ := by ring

theorem N1_F_iter (s : ℝ) (hs : 0 ≤ s) (β : Fin d → P) (h : MapsK s β) (k : ℕ) (u : P) :
    N1 ((F s β)^[k] u) ≤ (1 + s * B1 β) ^ k * N1 u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hB := B1_nonneg β
    calc N1 (F s β ((F s β)^[k] u)) ≤ (1 + s * B1 β) * N1 ((F s β)^[k] u) :=
          (N1_J_le s hs _).trans (N1_V_le s hs β h _)
      _ ≤ (1 + s * B1 β) * ((1 + s * B1 β) ^ k * N1 u) :=
          mul_le_mul_of_nonneg_left (ih u) (by positivity)
      _ = _ := by ring

/-- Sum bound `Σ_{k<K} s ρ^{k+1} a^k ≤ (T+1) e^{c(T+1)}` used for the resolvent sums. -/
theorem geom_bound (s c T : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hc : 0 ≤ c) (hT : 0 ≤ T) (K : ℕ)
    (hK : (K : ℝ) * s ≤ T + 1) :
    ∑ k ∈ Finset.range K, s * (1 / (1 + s)) ^ (k + 1) * (1 + s * c) ^ k ≤
      (T + 1) * Real.exp (c * (T + 1)) := by
  have hρ : 0 ≤ 1 / (1 + s) ∧ 1 / (1 + s) ≤ 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; linarith⟩
  have hterm : ∀ k ∈ Finset.range K, s * (1 / (1 + s)) ^ (k + 1) * (1 + s * c) ^ k ≤
      s * Real.exp (c * (T + 1)) := by
    intro k hk
    have hk' : (k : ℝ) * s ≤ T + 1 := by
      have : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.1 hk).le
      nlinarith
    have h1 : (1 / (1 + s)) ^ (k + 1) ≤ 1 := pow_le_one₀ hρ.1 hρ.2
    have h2 : (1 + s * c) ^ k ≤ Real.exp (c * (T + 1)) := by
      calc (1 + s * c) ^ k ≤ (Real.exp (s * c)) ^ k := by
            gcongr
            linarith [Real.add_one_le_exp (s * c)]
        _ = Real.exp (k * (s * c)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (c * (T + 1)) := by
            apply Real.exp_le_exp.2; nlinarith
    calc s * (1 / (1 + s)) ^ (k + 1) * (1 + s * c) ^ k
        ≤ s * 1 * Real.exp (c * (T + 1)) := by
          gcongr
      _ = s * Real.exp (c * (T + 1)) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (K : ℝ) * (s * Real.exp (c * (T + 1))) = ((K : ℝ) * s) * Real.exp (c * (T + 1)) := by ring
    _ ≤ (T + 1) * Real.exp (c * (T + 1)) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

/-- Approximate resolvent for a polynomial drift, with a gradient bound depending only on
the first derivatives of the drift. -/
theorem approx_resolvent (β : Fin d → P)
    (hmaps : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ → MapsK s β)
    (h : P) (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : P, nK (f - Gp β f - h) ≤ ε + nK h / (1 + T) ∧
      N1 f ≤ (T + 1) * Real.exp (B1 β * (T + 1)) * N1 h := by
  obtain ⟨s₀, hs₀, hmaps⟩ := hmaps
  obtain ⟨Cc, hCc, hcons⟩ := consistency β
  obtain ⟨CV, hCV, hV⟩ := V_stab β
  set A := (T + 1) * Real.exp (CV * (T + 1)) * N4 h with hA
  have hA0 : 0 ≤ A := by have := N4_nonneg h; positivity
  set s : ℝ := min (min s₀ 1) (ε / (Cc * A + 1)) with hs_def
  have hs : 0 < s := lt_min (lt_min hs₀ one_pos) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hss₀ : s ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hsε : s * (Cc * A) ≤ ε := by
    have h1 : s ≤ ε / (Cc * A + 1) := min_le_right _ _
    have h2 : 0 < Cc * A + 1 := by positivity
    rw [le_div_iff₀ h2] at h1
    nlinarith [mul_nonneg hCc hA0, hs.le]
  have hmK : MapsK s β := hmaps s hs.le hss₀
  set K : ℕ := ⌈T / s⌉₊ with hK_def
  have hKs1 : T ≤ (K : ℝ) * s := by
    have := Nat.le_ceil (T / s)
    rw [div_le_iff₀ hs] at this; exact this
  have hKs2 : (K : ℝ) * s ≤ T + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ T / s by positivity)
    have h' : (K : ℝ) < T / s + 1 := this
    have : (K : ℝ) * s < (T / s + 1) * s := mul_lt_mul_of_pos_right h' hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at this
    linarith
  set ρ : ℝ := 1 / (1 + s) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set f : P := ∑ k ∈ Finset.range K, C (s * ρ ^ (k + 1)) * (F s β)^[k] h with hf
  refine ⟨f, ?_, ?_⟩
  · -- telescoping identity
    have htel : C (1 + s) * f - F s β f = C s * h - C (s * ρ ^ K) * (F s β)^[K] h := by
      have hFf : F s β f = ∑ k ∈ Finset.range K, C (s * ρ ^ (k + 1)) * (F s β)^[k + 1] h := by
        rw [hf, F_sum s hs.le]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [F_C_mul s hs.le, Function.iterate_succ_apply']
      have h1s : (1 + s) * ρ = 1 := by rw [hρ]; field_simp
      have hCf : C (1 + s) * f = ∑ k ∈ Finset.range K, C (s * ρ ^ k) * (F s β)^[k] h := by
        rw [hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← C_mul]
        congr 2
        rw [pow_succ]
        linear_combination (s * ρ ^ k) * h1s
      rw [hFf, hCf, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub' (fun k => C (s * ρ ^ k) * (F s β)^[k] h) K]
      simp
    rw [map_add, map_one] at htel
    have hkey : C s * (f - Gp β f - h) =
        (F s β f - f - C s * Gp β f) - C (s * ρ ^ K) * (F s β)^[K] h := by
      linear_combination htel
    have hn : s * nK (f - Gp β f - h) ≤ s ^ 2 * Cc * N4 f + s * ρ ^ K * nK h := by
      have := congrArg nK hkey
      rw [nK_C_mul, abs_of_pos hs] at this
      rw [this]
      refine (nK_sub_le _ _).trans (add_le_add (hcons s hs.le hs1 hmK f) ?_)
      have hpos : 0 ≤ s * ρ ^ K := mul_nonneg hs.le (pow_nonneg hρ0 _)
      rw [nK_C_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (nK_F_iter s hs.le β hmK K h) hpos
    have hN4f : N4 f ≤ A := by
      refine (N4_sum_le _ _).trans ?_
      have hle : ∀ k ∈ Finset.range K, N4 (C (s * ρ ^ (k + 1)) * (F s β)^[k] h) ≤
          s * ρ ^ (k + 1) * (1 + s * CV) ^ k * N4 h := by
        intro k _
        have hpos : 0 ≤ s * ρ ^ (k + 1) := mul_nonneg hs.le (pow_nonneg hρ0 _)
        rw [N4_C_mul, abs_of_nonneg hpos]
        calc s * ρ ^ (k + 1) * N4 ((F s β)^[k] h)
            ≤ s * ρ ^ (k + 1) * ((1 + s * CV) ^ k * N4 h) := mul_le_mul_of_nonneg_left
              (N4_F_iter s hs.le hs1 β hmK CV hCV (fun f => hV s hs.le hs1 hmK f) k h) hpos
          _ = _ := by ring
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.sum_mul, hA]
      exact mul_le_mul_of_nonneg_right (geom_bound s CV T hs hs1 hCV hT K hKs2) (N4_nonneg h)
    have hρK : ρ ^ K ≤ 1 / (1 + T) := by
      have h1 : 1 + T ≤ (1 + s) ^ K := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ s by linarith) K
        linarith
      rw [hρ, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) h1
    have h2 : nK (f - Gp β f - h) ≤ s * Cc * N4 f + ρ ^ K * nK h := by
      have : s * nK (f - Gp β f - h) ≤ s * (s * Cc * N4 f + ρ ^ K * nK h) := by
        nlinarith [hn]
      exact le_of_mul_le_mul_left this hs
    calc nK (f - Gp β f - h) ≤ s * Cc * N4 f + ρ ^ K * nK h := h2
      _ ≤ s * (Cc * A) + 1 / (1 + T) * nK h := by
          have e1 : s * Cc * N4 f ≤ s * (Cc * A) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hN4f hCc) hs.le
          have e2 : ρ ^ K * nK h ≤ 1 / (1 + T) * nK h :=
            mul_le_mul_of_nonneg_right hρK (nK_nonneg h)
          linarith
      _ ≤ ε + nK h / (1 + T) := by rw [one_div_mul_eq_div]; linarith
  · refine (N1_sum_le _ _).trans ?_
    have hB := B1_nonneg β
    have hle : ∀ k ∈ Finset.range K, N1 (C (s * ρ ^ (k + 1)) * (F s β)^[k] h) ≤
        s * ρ ^ (k + 1) * (1 + s * B1 β) ^ k * N1 h := by
      intro k _
      have hpos : 0 ≤ s * ρ ^ (k + 1) := mul_nonneg hs.le (pow_nonneg hρ0 _)
      rw [N1_C_mul, abs_of_nonneg hpos]
      calc s * ρ ^ (k + 1) * N1 ((F s β)^[k] h)
          ≤ s * ρ ^ (k + 1) * ((1 + s * B1 β) ^ k * N1 h) :=
            mul_le_mul_of_nonneg_left (N1_F_iter s hs.le β hmK k h) hpos
        _ = _ := by ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_bound s (B1 β) T hs hs1 hB hT K hKs2) (N1_nonneg h)

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal unitInterval

namespace EthierKurtz.SR

/-! ### One-dimensional Bernstein facts -/

/-- Real Bernstein basis function. -/
noncomputable def bb (n k : ℕ) (t : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval t

theorem bb_eq (n k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : bb n k t = bernstein n k ⟨t, ht⟩ := by
  rw [bernstein_apply, bb, bernsteinPolynomial]
  simp

theorem bb_nonneg (n k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ bb n k t := by
  rw [bb_eq n k t ht]; exact bernstein_nonneg

theorem bb_sum (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∑ k : Fin (n + 1), bb n k t = 1 := by
  simp only [bb_eq _ _ t ht]
  exact bernstein.probability n ⟨t, ht⟩

theorem bb_var (n : ℕ) (hn : n ≠ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ k : Fin (n + 1), (t - (k : ℝ) / n) ^ 2 * bb n k t = t * (1 - t) / n := by
  simp only [bb_eq _ _ t ht]
  exact bernstein.variance hn ⟨t, ht⟩

theorem bb_abs (n : ℕ) (hn : n ≠ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (η : ℝ) (hη : 0 < η) :
    ∑ k : Fin (n + 1), bb n k t * |(k : ℝ) / n - t| ≤ η / 2 + 1 / (8 * n * η) := by
  have hpt : ∀ u : ℝ, |u| ≤ u ^ 2 / (2 * η) + η / 2 := by
    intro u
    have : 0 ≤ (|u| - η) ^ 2 := sq_nonneg _
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_abs u]
  have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc ∑ k : Fin (n + 1), bb n k t * |(k : ℝ) / n - t|
      ≤ ∑ k : Fin (n + 1), bb n k t * ((t - (k : ℝ) / n) ^ 2 / (2 * η) + η / 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (by have := hpt ((k : ℝ) / n - t); rwa [show ((k:ℝ) / n - t) ^ 2 = (t - k / n) ^ 2 by ring] at this)
          (bb_nonneg _ _ _ ht)
    _ = (∑ k : Fin (n + 1), (t - (k : ℝ) / n) ^ 2 * bb n k t) / (2 * η) +
          (∑ k : Fin (n + 1), bb n k t) * (η / 2) := by
        rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = t * (1 - t) / n / (2 * η) + η / 2 := by rw [bb_var n hn t ht, bb_sum n t ht, one_mul]
    _ ≤ η / 2 + 1 / (8 * n * η) := by
        have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1/2)]
        have h2 : t * (1 - t) / n / (2 * η) ≤ (1 / 4) / n / (2 * η) := by gcongr
        have h3 : (1 / 4 : ℝ) / n / (2 * η) = 1 / (8 * n * η) := by field_simp; ring
        linarith

theorem sum_range_bb_eq (n : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    ∑ ν ∈ Finset.range (n + 1), f ν * bb n ν t = ∑ k : Fin (n + 1), f k * bb n k t :=
  (Fin.sum_univ_eq_sum_range (fun ν => f ν * bb n ν t) (n + 1)).symm

/-- Derivative of a one-dimensional Bernstein sum. -/
theorem hasDerivAt_bb_sum (n : ℕ) (φ : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ ν ∈ Finset.range (n + 2), φ ν * bb (n + 1) ν t)
      (((n : ℝ) + 1) * ∑ ν ∈ Finset.range (n + 1), (φ (ν + 1) - φ ν) * bb n ν t) t := by
  set p : Polynomial ℝ := ∑ ν ∈ Finset.range (n + 2),
    Polynomial.C (φ ν) * bernsteinPolynomial ℝ (n + 1) ν with hp
  have hfun : (fun t => ∑ ν ∈ Finset.range (n + 2), φ ν * bb (n + 1) ν t) = fun t => p.eval t := by
    funext t; simp [hp, bb, Polynomial.eval_finset_sum]
  rw [hfun]
  refine (p.hasDerivAt t).congr_deriv ?_
  rw [hp, Polynomial.derivative_sum, Polynomial.eval_finset_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    bernsteinPolynomial.derivative_succ, bernsteinPolynomial.derivative_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_natCast, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hlast : bb n (n + 1) t = 0 := by
    simp [bb, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
  have e1 : ∑ i ∈ Finset.range (n + 1), φ (i + 1) * bb n (i + 1) t =
      ∑ i ∈ Finset.range (n + 1), φ i * bb n i t - φ 0 * bb n 0 t := by
    rw [Finset.sum_range_succ, hlast, mul_zero, add_zero,
      Finset.sum_range_succ' (fun i => φ i * bb n i t)]
    ring
  have hb : ∀ k, Polynomial.eval t (bernsteinPolynomial ℝ n k) = bb n k t := fun k => rfl
  simp only [hb, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_natCast]
  have e2 : ∑ x ∈ Finset.range (n + 1), φ (x + 1) * (((n : ℝ) + 1) * (bb n x t - bb n (x + 1) t))
      = ((n : ℝ) + 1) * (∑ x ∈ Finset.range (n + 1), φ (x + 1) * bb n x t -
          ∑ x ∈ Finset.range (n + 1), φ (x + 1) * bb n (x + 1) t) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : ∑ ν ∈ Finset.range (n + 1), (φ (ν + 1) - φ ν) * bb n ν t =
      ∑ ν ∈ Finset.range (n + 1), φ (ν + 1) * bb n ν t -
        ∑ ν ∈ Finset.range (n + 1), φ ν * bb n ν t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e2, e3, e1]; ring

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal unitInterval

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-- Tensor-product Bernstein polynomial of `g` on the unit cube. -/
noncomputable def TB (n : ℕ) (g : (Fin d → ℝ) → ℝ) : P :=
  ∑ k : Fin d → Fin (n + 1), C (g (fun i => ((k i : ℕ) : ℝ) / n)) *
    ∏ i, Polynomial.aeval (X i) (bernsteinPolynomial ℝ n (k i))

theorem eval_aeval_X (y : Fin d → ℝ) (i : Fin d) (q : Polynomial ℝ) :
    eval y (Polynomial.aeval (X i : P) q) = q.eval (y i) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

theorem eval_TB (n : ℕ) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    eval y (TB n g) = ∑ k : Fin d → Fin (n + 1),
      g (fun i => ((k i : ℕ) : ℝ) / n) * ∏ i, bb n (k i) (y i) := by
  simp only [TB, map_sum, map_mul, eval_C, map_prod, eval_aeval_X]
  rfl

theorem cube_of_K (x : WFState d) (i : Fin d) : x.val i ∈ Icc (0:ℝ) 1 :=
  ⟨x.2.1 i, WFState.coord_le_one x i⟩

theorem sum_prod_bb (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    ∑ k : ι → Fin (n + 1), ∏ i, bb n (k i) (y i) = 1 := by
  rw [← Fintype.prod_sum (fun i (j : Fin (n + 1)) => bb n j (y i))]
  exact Finset.prod_eq_one fun i _ => bb_sum n (y i) (hy i)

theorem sum_prod_bb_mul (n : ℕ) (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) (m : Fin d)
    (ψ : Fin (n + 1) → ℝ) :
    ∑ k : Fin d → Fin (n + 1), (∏ i, bb n (k i) (y i)) * ψ (k m) =
      ∑ j : Fin (n + 1), bb n j (y m) * ψ j := by
  classical
  have h := Fintype.prod_sum (fun i (j : Fin (n + 1)) =>
    bb n j (y i) * (if i = m then ψ j else 1))
  have hl : ∀ k : Fin d → Fin (n + 1), (∏ i, bb n (k i) (y i)) * ψ (k m) =
      ∏ i, bb n (k i) (y i) * (if i = m then ψ (k i) else 1) := by
    intro k
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _)]
  simp only [hl]
  rw [← h, Fintype.prod_eq_mul_prod_subtype_ne _ m]
  simp only [if_true]
  have : ∏ i : {i // i ≠ m}, ∑ j : Fin (n + 1), bb n j (y i) * (if (i : Fin d) = m then ψ j else 1)
      = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [if_neg i.2, mul_one]
    exact bb_sum n (y i) (hy i)
  rw [this, mul_one]

/-- Uniform approximation by tensor Bernstein polynomials. -/
theorem TB_approx (n : ℕ) (hn : n ≠ 0) (g : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g)
    (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) (η : ℝ) (hη : 0 < η) :
    |eval y (TB n g) - g y| ≤ L * (d * (η / 2 + 1 / (8 * n * η))) := by
  rw [eval_TB]
  have h1 : g y = ∑ k : Fin d → Fin (n + 1), g y * ∏ i, bb n (k i) (y i) := by
    rw [← Finset.mul_sum, sum_prod_bb n y hy, mul_one]
  rw [h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hprod0 : ∀ k : Fin d → Fin (n + 1), 0 ≤ ∏ i, bb n (k i) (y i) :=
    fun k => Finset.prod_nonneg fun i _ => bb_nonneg _ _ _ (hy i)
  have hk : ∀ k : Fin d → Fin (n + 1),
      |g (fun i => ((k i : ℕ) : ℝ) / n) * ∏ i, bb n (k i) (y i) - g y * ∏ i, bb n (k i) (y i)|
        ≤ L * ∑ m, (∏ i, bb n (k i) (y i)) * |((k m : ℕ) : ℝ) / n - y m| := by
    intro k
    rw [← sub_mul, abs_mul, abs_of_nonneg (hprod0 k), ← Finset.mul_sum]
    have hd := hg.dist_le_mul (fun i => ((k i : ℕ) : ℝ) / n) y
    rw [Real.dist_eq] at hd
    have hS : dist (fun i => ((k i : ℕ) : ℝ) / n) y ≤ ∑ m, |((k m : ℕ) : ℝ) / n - y m| := by
      refine (dist_pi_le_iff (Finset.sum_nonneg fun m _ => abs_nonneg _)).2 fun m => ?_
      rw [Real.dist_eq]
      exact Finset.single_le_sum (f := fun m => |((k m : ℕ) : ℝ) / n - y m|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    have h2 := hd.trans (mul_le_mul_of_nonneg_left hS L.2)
    calc |g (fun i => ((k i : ℕ) : ℝ) / n) - g y| * ∏ i, bb n (k i) (y i)
        ≤ (L * ∑ m, |((k m : ℕ) : ℝ) / n - y m|) * ∏ i, bb n (k i) (y i) :=
          mul_le_mul_of_nonneg_right h2 (hprod0 k)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ L.2
  rw [Finset.sum_comm]
  calc ∑ m, ∑ k : Fin d → Fin (n + 1), (∏ i, bb n (k i) (y i)) * |((k m : ℕ) : ℝ) / n - y m|
      = ∑ m, ∑ j : Fin (n + 1), bb n j (y m) * |((j : ℕ) : ℝ) / n - y m| :=
        Finset.sum_congr rfl fun m _ =>
          sum_prod_bb_mul n y hy m (fun j => |((j : ℕ) : ℝ) / n - y m|)
    _ ≤ ∑ _m : Fin d, (η / 2 + 1 / (8 * n * η)) :=
        Finset.sum_le_sum fun m _ => bb_abs n hn (y m) (hy m) η hη
    _ = d * (η / 2 + 1 / (8 * n * η)) := by simp; ring


/-- Bernstein-type derivative bound in one coordinate direction. -/
theorem TB_deriv (n : ℕ) (g : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g)
    (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) (m : Fin d) :
    |eval y (pderiv m (TB (n + 1) g))| ≤ L := by
  classical
  set sp := Equiv.funSplitAt m (Fin (n + 2)) with hsp
  have hsp_m : ∀ (j : Fin (n + 2)) (k' : {i // i ≠ m} → Fin (n + 2)), sp.symm (j, k') m = j := by
    intro j k'; simp [hsp, Equiv.funSplitAt, Equiv.piSplitAt]
  have hsp_ne : ∀ (j : Fin (n + 2)) (k' : {i // i ≠ m} → Fin (n + 2)) (i : {i // i ≠ m}),
      sp.symm (j, k') i = k' i := by
    intro j k' i; simp [hsp, Equiv.funSplitAt, Equiv.piSplitAt, i.2]
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  set R : Fin (n + 2) → ℝ := fun j => ∑ k' : {i // i ≠ m} → Fin (n + 2),
    g (fun i => ((sp.symm (j, k') i : ℕ) : ℝ) / N) * ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i)
    with hR
  -- the function along the `m`-th coordinate line
  have hA : ∀ t, eval (Function.update y m t) (TB (n + 1) g) =
      ∑ j : Fin (n + 2), R j * bb (n + 1) j t := by
    intro t
    rw [eval_TB, ← sp.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ m, hsp_m, Function.update_self]
    have : ∏ i : {i // i ≠ m}, bb (n + 1) (sp.symm (j, k') i) (Function.update y m t i) =
        ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hsp_ne, Function.update_of_ne i.2]
    rw [this]
    simp only [Nat.cast_add, Nat.cast_one, hN]
    ring
  -- derivative along the line
  have hB : HasDerivAt (fun t => eval (Function.update y m t) (TB (n + 1) g))
      (eval y (pderiv m (TB (n + 1) g))) (y m) := by
    have h1 := hasDerivAt_line (TB (n + 1) g) y (Pi.single m 1) 0
    have h2 : HasDerivAt (fun t : ℝ => t - y m) 1 (y m) := (hasDerivAt_id _).sub_const _
    have h3 := HasDerivAt.comp_of_eq (x := y m) h1 h2 (by simp)
    have hfun : (fun t => eval (Function.update y m t) (TB (n + 1) g)) =
        (fun τ => eval (fun i => y i + τ * (Pi.single m 1 : Fin d → ℝ) i) (TB (n + 1) g)) ∘
          (fun t => t - y m) := by
      funext t
      simp only [Function.comp]
      have : Function.update y m t = fun i => y i + (t - y m) * (Pi.single m 1 : Fin d → ℝ) i := by
        funext i
        by_cases hi : i = m
        · subst hi; simp
        · simp [Function.update_of_ne hi, hi]
      rw [this]
    rw [hfun]
    refine h3.congr_deriv ?_
    simp [Pi.single_apply]
  -- rewrite as a one-dimensional Bernstein sum
  set R' : ℕ → ℝ := fun ν => if h : ν < n + 2 then R ⟨ν, h⟩ else 0 with hR'
  have hC : (fun t => eval (Function.update y m t) (TB (n + 1) g)) =
      fun t => ∑ ν ∈ Finset.range (n + 2), R' ν * bb (n + 1) ν t := by
    funext t
    rw [hA t, ← Fin.sum_univ_eq_sum_range (fun ν => R' ν * bb (n + 1) ν t) (n + 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hR', j.2]
  have hD := hasDerivAt_bb_sum n R' (y m)
  rw [← hC] at hD
  rw [hB.unique hD]
  -- bound the differences
  have hdiff : ∀ ν ∈ Finset.range (n + 1), |R' (ν + 1) - R' ν| ≤ L / N := by
    intro ν hν
    have hν1 : ν + 1 < n + 2 := by have := Finset.mem_range.1 hν; omega
    have hν0 : ν < n + 2 := by omega
    simp only [hR', dif_pos hν1, dif_pos hν0, hR]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hprod0 : ∀ k' : {i // i ≠ m} → Fin (n + 2),
        0 ≤ ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i) :=
      fun k' => Finset.prod_nonneg fun i _ => bb_nonneg _ _ _ (hy i)
    calc ∑ k' : {i // i ≠ m} → Fin (n + 2),
          |g (fun i => ((sp.symm (⟨ν + 1, hν1⟩, k') i : ℕ) : ℝ) / N) *
              ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i) -
            g (fun i => ((sp.symm (⟨ν, hν0⟩, k') i : ℕ) : ℝ) / N) *
              ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i)|
        ≤ ∑ k' : {i // i ≠ m} → Fin (n + 2),
            (L / N) * ∏ i : {i // i ≠ m}, bb (n + 1) (k' i) (y i) := by
          refine Finset.sum_le_sum fun k' _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hprod0 k')]
          refine mul_le_mul_of_nonneg_right ?_ (hprod0 k')
          have hd := hg.dist_le_mul (fun i => ((sp.symm (⟨ν + 1, hν1⟩, k') i : ℕ) : ℝ) / N)
            (fun i => ((sp.symm (⟨ν, hν0⟩, k') i : ℕ) : ℝ) / N)
          rw [Real.dist_eq] at hd
          refine hd.trans ?_
          rw [div_eq_mul_inv (L : ℝ), mul_comm (L : ℝ)]
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ L.2
          refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
          rw [Real.dist_eq]
          by_cases hi : i = m
          · subst hi
            rw [hsp_m, hsp_m]
            simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]
            rw [← sub_div, show ((ν : ℝ) + 1 - ν) = 1 by ring, abs_of_pos (by positivity),
              one_div]
          · have h1 := hsp_ne ⟨ν + 1, hν1⟩ k' ⟨i, hi⟩
            have h2 := hsp_ne ⟨ν, hν0⟩ k' ⟨i, hi⟩
            simp only at h1 h2
            rw [h1, h2, sub_self, abs_zero]; positivity
      _ = L / N := by
          rw [← Finset.mul_sum, sum_prod_bb (n + 1) (fun i : {i // i ≠ m} => y i)
            (fun i => hy i), mul_one]
  calc |((n : ℝ) + 1) * ∑ ν ∈ Finset.range (n + 1), (R' (ν + 1) - R' ν) * bb n ν (y m)|
      ≤ ((n : ℝ) + 1) * ∑ ν ∈ Finset.range (n + 1), (L / N) * bb n ν (y m) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ν hν => ?_)) (by positivity)
        rw [abs_mul, abs_of_nonneg (bb_nonneg _ _ _ (hy m))]
        exact mul_le_mul_of_nonneg_right (hdiff ν hν) (bb_nonneg _ _ _ (hy m))
    _ = L := by
        rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => bb n i (y m)) (n + 1),
          bb_sum n (y m) (hy m), hN]
        push_cast
        field_simp

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

theorem face_lower (b : WFState d → Fin d → ℝ) (L : ℝ≥0) (hL : LipschitzWith L b)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (x : WFState d) (i : Fin d) : -(L * x.val i) ≤ b x i := by
  classical
  let y : WFState d := ⟨Function.update x.val i 0, fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, x.2.1 j], by
      calc ∑ j, Function.update x.val i 0 j ≤ ∑ j, x.val j :=
            Finset.sum_le_sum fun j _ => by
              by_cases hj : j = i
              · subst hj; simp [x.2.1 j]
              · simp [Function.update_of_ne hj]
        _ ≤ 1 := x.2.2⟩
  have hy : 0 ≤ b y i := hfaces y i (by simp [y])
  have hd : dist x y ≤ x.val i := by
    rw [Subtype.dist_eq]
    refine (dist_pi_le_iff (x.2.1 i)).2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [y, Real.dist_eq, abs_of_nonneg (x.2.1 j)]
    · simp [y, Function.update_of_ne hj, x.2.1 i]
  have h1 : |b x i - b y i| ≤ L * x.val i := by
    have := (dist_le_pi_dist (b x) (b y) i).trans (hL.dist_le_mul x y)
    rw [Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left hd L.2)
  have := neg_abs_le (b x i - b y i)
  linarith

theorem top_upper (hd0 : 0 < d) (b : WFState d → Fin d → ℝ) (L : ℝ≥0) (hL : LipschitzWith L b)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0)
    (x : WFState d) : ∑ i, b x i ≤ d * L * (1 - ∑ i, x.val i) := by
  classical
  set S := ∑ i, x.val i with hS
  have hS1 : S ≤ 1 := x.2.2
  set i0 : Fin d := ⟨0, hd0⟩
  let yv : Fin d → ℝ := fun j => x.val j + if j = i0 then 1 - S else 0
  have hyS : ∑ j, yv j = 1 := by
    simp only [yv, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  let y : WFState d := ⟨yv, fun j => by
      simp only [yv]; split_ifs <;> linarith [x.2.1 j], by rw [hyS]⟩
  have hy : ∑ i, b y i ≤ 0 := htop y hyS
  have hd : dist x y ≤ 1 - S := by
    rw [Subtype.dist_eq]
    refine (dist_pi_le_iff (by linarith)).2 fun j => ?_
    simp only [y, yv, Real.dist_eq]
    split_ifs
    · rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
    · simp; linarith
  have h1 : ∀ i, b x i ≤ b y i + L * (1 - S) := by
    intro i
    have := (dist_le_pi_dist (b x) (b y) i).trans (hL.dist_le_mul x y)
    rw [Real.dist_eq] at this
    have h2 := this.trans (mul_le_mul_of_nonneg_left hd L.2)
    have := le_abs_self (b x i - b y i)
    linarith
  calc ∑ i, b x i ≤ ∑ i, (b y i + L * (1 - S)) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ i, b y i + d * L * (1 - S) := by
        rw [Finset.sum_add_distrib]; simp; ring
    _ ≤ d * L * (1 - S) := by linarith

/-- The simplex as a set. -/
def Ksimp (d : ℕ) : Set (Fin d → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

theorem exists_ext (b : WFState d → Fin d → ℝ) (L : ℝ≥0) (hL : LipschitzWith L b) (i : Fin d) :
    ∃ g : (Fin d → ℝ) → ℝ, LipschitzWith L g ∧ ∀ x : WFState d, g x.val = b x i := by
  classical
  let f : (Fin d → ℝ) → ℝ := fun y => if h : y ∈ Ksimp d then b ⟨y, h⟩ i else 0
  have hf : LipschitzOnWith L f (Ksimp d) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    simp only [f, dif_pos hy, dif_pos hz]
    have := (dist_le_pi_dist (b ⟨y, hy⟩) (b ⟨z, hz⟩) i).trans
      (hL.dist_le_mul ⟨y, hy⟩ ⟨z, hz⟩)
    simpa [Subtype.dist_eq] using this
  obtain ⟨g, hg, heq⟩ := hf.extend_real
  refine ⟨g, hg, fun x => ?_⟩
  have h1 := heq x.2
  have h2 : f x.val = b x i := by
    have hx : x.val ∈ Ksimp d := x.2
    simp only [f, dif_pos hx]
  rw [← h2, h1]


theorem drift_approx (hd0 : 0 < d) (b : WFState d → Fin d → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L b)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0) :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ β : Fin d → P,
      (∀ x : WFState d, ∀ i, |eval x.val (β i) - b x i| ≤ δ) ∧ B1 β ≤ L₁ ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ → MapsK s β := by
  choose g hgL hgeq using fun i => exists_ext b L hL i
  set Dr : ℝ := (d : ℝ) with hDr
  have hDr1 : 1 ≤ Dr := by rw [hDr]; exact_mod_cast hd0
  have hL0 : (0:ℝ) ≤ L := L.2
  refine ⟨Dr ^ 2 * (L + Dr * (Dr + 1)), by positivity, fun δ hδ hδ1 => ?_⟩
  set δ' : ℝ := δ / (1 + Dr ^ 2) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' * (1 + Dr ^ 2) = δ := by rw [hδ']; field_simp
  have hδ'1 : δ' ≤ 1 := by
    have : δ' ≤ δ := by rw [hδ']; exact div_le_self hδ.le (by nlinarith)
    linarith
  set η : ℝ := δ' / (L * Dr + 1) with hη
  have hη0 : 0 < η := by positivity
  set n' : ℕ := ⌈L * Dr / (4 * η * δ')⌉₊ with hn'
  set n : ℕ := n' + 1 with hn
  have hn0 : n ≠ 0 := by omega
  have hnR : L * Dr / (4 * η * δ') ≤ (n : ℝ) := by
    have := Nat.le_ceil (L * Dr / (4 * η * δ'))
    rw [hn]; push_cast; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have herr : (L : ℝ) * (Dr * (η / 2 + 1 / (8 * n * η))) ≤ δ' := by
    have h1 : (L : ℝ) * Dr * η ≤ δ' := by
      rw [hη, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (L : ℝ) * Dr / (8 * n * η) ≤ δ' / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hnR
      nlinarith
    have : (L : ℝ) * (Dr * (η / 2 + 1 / (8 * n * η))) =
        (L * Dr * η) / 2 + (L : ℝ) * Dr / (8 * n * η) := by ring
    rw [this]; linarith
  set β0 : Fin d → MvPolynomial (Fin d) ℝ := fun i => TB n (g i) with hβ0
  set β : Fin d → MvPolynomial (Fin d) ℝ :=
    fun i => β0 i + C (Dr * δ') * (1 - C (Dr + 1) * X i) with hβ
  have evalβ : ∀ x : WFState d, ∀ i, eval x.val (β i) =
      eval x.val (β0 i) + Dr * δ' * (1 - (Dr + 1) * x.val i) := by
    intro x i; simp [hβ]
  have hβ0err : ∀ x : WFState d, ∀ i, |eval x.val (β0 i) - b x i| ≤ δ' := by
    intro x i
    rw [← hgeq i x]
    exact (TB_approx n hn0 (g i) L (hgL i) x.val (cube_of_K x) η hη0).trans herr
  have hcorr : ∀ x : WFState d, ∀ i, |1 - (Dr + 1) * x.val i| ≤ Dr := by
    intro x i
    have h0 := x.2.1 i; have h1 := WFState.coord_le_one x i
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨β, fun x i => ?_, ?_, ?_⟩
  · -- uniform error
    rw [evalβ]
    have e : eval x.val (β0 i) + Dr * δ' * (1 - (Dr + 1) * x.val i) - b x i =
        (eval x.val (β0 i) - b x i) + Dr * δ' * (1 - (Dr + 1) * x.val i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ Dr * δ')]
    have := mul_le_mul_of_nonneg_left (hcorr x i) (by positivity : (0:ℝ) ≤ Dr * δ')
    nlinarith [hβ0err x i]
  · -- derivative bound
    have hk : ∀ i k, nK (pderiv k (β i)) ≤ L + Dr * (Dr + 1) := by
      intro i k
      have e : pderiv k (β i) = pderiv k (β0 i) -
          C (Dr * δ') * (C (Dr + 1) * pderiv k (X i)) := by
        show pderiv k (β0 i + C (Dr * δ') * (1 - C (Dr + 1) * X i)) = _
        rw [map_add, pderiv_C_mul, map_sub, pderiv_one, pderiv_C_mul]
        ring
      rw [e]
      refine (nK_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine nK_le L.2 fun x => ?_
        have := TB_deriv n' (g i) L (hgL i) x.val (cube_of_K x) k
        simpa [hβ0, hn] using this
      · rw [nK_C_mul, nK_C_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          ← mul_assoc]
        have : nK (pderiv k (X i : MvPolynomial (Fin d) ℝ)) ≤ 1 := by
          refine nK_le zero_le_one fun x => ?_
          rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
        have hA : Dr * δ' * (Dr + 1) ≤ Dr * (Dr + 1) := by
          have : 0 ≤ Dr * (Dr + 1) := by positivity
          nlinarith
        calc Dr * δ' * (Dr + 1) * nK (pderiv k (X i)) ≤ Dr * (Dr + 1) * 1 :=
              mul_le_mul hA this (nK_nonneg _) (by positivity)
          _ = Dr * (Dr + 1) := by ring
    unfold B1
    calc ∑ j, ∑ k, nK (pderiv k (β j)) ≤ ∑ _j : Fin d, ∑ _k : Fin d, (L + Dr * (Dr + 1)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hk j k
      _ = Dr ^ 2 * (L + Dr * (Dr + 1)) := by simp [hDr]; ring
  · -- the step maps the simplex into itself
    set C₀ : ℝ := L + Dr * L + Dr * (Dr + 1) with hC₀
    have hC₀0 : 0 ≤ C₀ := by positivity
    refine ⟨1 / (C₀ + 1), by positivity, fun s hs0 hs => ?_⟩
    have hsC : s * C₀ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hs; nlinarith
    intro x
    have hlow : ∀ i, -(C₀ * x.val i) ≤ eval x.val (β i) := by
      intro i
      rw [evalβ]
      have h1 := face_lower b L hL hfaces x i
      have h2 := hβ0err x i
      rw [abs_le] at h2
      have hx := x.2.1 i
      have h3 : Dr * δ' * ((Dr + 1) * x.val i) ≤ Dr * (Dr + 1) * x.val i := by
        have : Dr * δ' * ((Dr + 1) * x.val i) = δ' * (Dr * (Dr + 1) * x.val i) := by ring
        rw [this]; exact mul_le_of_le_one_left (by positivity) hδ'1
      have h4 : (L : ℝ) * x.val i ≤ L * x.val i + Dr * L * x.val i := by
        have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ Dr) hL0) hx; linarith
      have h5 : δ' ≤ Dr * δ' := by nlinarith
      have h6 : 0 ≤ Dr * L * x.val i := by positivity
      have e : Dr * δ' * (1 - (Dr + 1) * x.val i) = Dr * δ' - Dr * δ' * ((Dr + 1) * x.val i) := by
        ring
      have e' : (L + Dr * L + Dr * (Dr + 1)) * x.val i =
          L * x.val i + Dr * L * x.val i + Dr * (Dr + 1) * x.val i := by ring
      rw [hC₀, e, e']
      linarith
    have hS := x.2.2
    have hup : ∑ i, eval x.val (β i) ≤ C₀ * (1 - ∑ i, x.val i) := by
      simp only [evalβ, Finset.sum_add_distrib]
      have h1 := top_upper hd0 b L hL htop x
      have h2 : ∑ i, eval x.val (β0 i) ≤ ∑ i, (b x i + δ') :=
        Finset.sum_le_sum fun i _ => by have := hβ0err x i; rw [abs_le] at this; linarith
      have h3 : ∑ i, (b x i + δ') = ∑ i, b x i + Dr * δ' := by
        rw [Finset.sum_add_distrib]; simp [hDr]
      have h4 : ∑ i, Dr * δ' * (1 - (Dr + 1) * x.val i) =
          Dr * δ' * (Dr - (Dr + 1) * ∑ i, x.val i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hDr]
      rw [h4]
      have h5 : 0 ≤ 1 - ∑ i, x.val i := by linarith
      have h6 : Dr * (Dr + 1) * δ' * (1 - ∑ i, x.val i) ≤ Dr * (Dr + 1) * (1 - ∑ i, x.val i) := by
        have : 0 ≤ Dr * (Dr + 1) * (1 - ∑ i, x.val i) := by positivity
        nlinarith
      have h7 : (d : ℝ) * L * (1 - ∑ i, x.val i) ≤ Dr * L * (1 - ∑ i, x.val i) := by rw [hDr]
      have h8 : 0 ≤ (L : ℝ) * (1 - ∑ i, x.val i) := by positivity
      have e1 : Dr * δ' * (Dr - (Dr + 1) * ∑ i, x.val i) + Dr * δ' =
          Dr * (Dr + 1) * δ' * (1 - ∑ i, x.val i) := by ring
      have e2 : (L + Dr * L + Dr * (Dr + 1)) * (1 - ∑ i, x.val i) =
          L * (1 - ∑ i, x.val i) + Dr * L * (1 - ∑ i, x.val i) +
            Dr * (Dr + 1) * (1 - ∑ i, x.val i) := by ring
      rw [hC₀, e2]
      linarith
    refine ⟨fun i => ?_, ?_⟩
    · have hx := x.2.1 i
      have h1 := mul_le_mul_of_nonneg_left (hlow i) hs0
      have h2 := mul_le_mul_of_nonneg_right hsC hx
      have e : s * -(C₀ * x.val i) = -(s * C₀ * x.val i) := by ring
      rw [e] at h1
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h5 : 0 ≤ 1 - ∑ i, x.val i := by linarith
      have h1 := mul_le_mul_of_nonneg_left hup hs0
      have h2 := mul_le_mul_of_nonneg_right hsC h5
      have e : s * (C₀ * (1 - ∑ i, x.val i)) = s * C₀ * (1 - ∑ i, x.val i) := by ring
      rw [e] at h1
      linarith

end EthierKurtz.SR


open Filter MvPolynomial Set
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SR

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-- The coordinate functions on the simplex. -/
def coordFun (i : Fin d) : C(WFState d, ℝ) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

theorem aeval_coord_apply (p : P) (x : WFState d) :
    (MvPolynomial.aeval (fun i => coordFun i) p : C(WFState d, ℝ)) x =
      MvPolynomial.eval x.val p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X,
      MvPolynomial.eval_X]
    rfl

theorem dense_poly_functions :
    Dense {f : C(WFState d, ℝ) | ∃ p : MvPolynomial (Fin d) ℝ,
      ∀ x : WFState d, f x = MvPolynomial.eval x.val p} := by
  set A : Subalgebra ℝ C(WFState d, ℝ) :=
    (MvPolynomial.aeval (fun i => coordFun i) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] _).range with hA
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    refine ⟨coordFun i, ⟨coordFun i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, ?_⟩
    simpa [coordFun] using hi
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcl : closure (A : Set C(WFState d, ℝ)) = Set.univ := by
    rw [← Subalgebra.topologicalClosure_coe, h]; rfl
  refine (dense_iff_closure_eq.2 hcl).mono ?_
  rintro f ⟨p, rfl⟩
  exact ⟨p, fun x => aeval_coord_apply p x⟩

theorem exists_poly_near (h : BoundedContinuousFunction (WFState d) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : P, ‖polyB q - h‖ < ε := by
  obtain ⟨f, hf, ⟨q, hq⟩⟩ := Metric.dense_iff.1 dense_poly_functions
    (ContinuousMap.mk h h.continuous) ε hε
  refine ⟨q, ?_⟩
  rw [Metric.mem_ball, dist_comm] at hf
  have hle : ‖polyB q - h‖ ≤ dist (ContinuousMap.mk h h.continuous) f := by
    refine (BoundedContinuousFunction.norm_le dist_nonneg).2 fun x => ?_
    have := ContinuousMap.dist_apply_le_dist (f := ContinuousMap.mk h h.continuous) (g := f) x
    rw [Real.dist_eq] at this
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, polyB_apply, ← hq x,
      Real.norm_eq_abs, ContinuousMap.coe_mk] at this ⊢
    rwa [abs_sub_comm]
  exact lt_of_le_of_lt hle hf

end EthierKurtz.SR

open EthierKurtz EthierKurtz.SR MvPolynomial

theorem solution (d : ℕ) (hd : 0 < d)
    (b : WFState d → Fin d → ℝ)
    (hLipschitz : ∃ L : ℝ≥0, LipschitzWith L b)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0) :
    Dense ((fun fg : BoundedContinuousFunction (WFState d) ℝ ×
        BoundedContinuousFunction (WFState d) ℝ => fg.1 - fg.2) ''
      {fg | fg ∈ simplexDiffusionGraph b ∧ ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p}) := by
  obtain ⟨L, hL⟩ := hLipschitz
  have hb : Continuous b := hL.continuous
  obtain ⟨L₁, hL₁, hdrift⟩ := drift_approx hd b L hL hfaces htop
  refine Metric.dense_iff.2 fun h ε hε => ?_
  obtain ⟨q, hq⟩ := exists_poly_near h (ε / 4) (by positivity)
  set T : ℝ := 4 * nK q / ε with hT
  have hT0 : 0 ≤ T := by have := nK_nonneg q; positivity
  have hTq : nK q / (1 + T) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity), hT]
    have := nK_nonneg q
    field_simp
    nlinarith
  set M : ℝ := (T + 1) * Real.exp (L₁ * (T + 1)) * N1 q with hM
  have hM0 : 0 ≤ M := by have := N1_nonneg q; positivity
  set δ : ℝ := min 1 (ε / (4 * (M + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨β, hβerr, hB1, hmaps⟩ := hdrift δ hδ0 hδ1
  obtain ⟨f, hf1, hf2⟩ := approx_resolvent β hmaps q T hT0 (ε / 4) (by positivity)
  have hN1f : N1 f ≤ M := by
    refine hf2.trans ?_
    rw [hM]
    have := N1_nonneg q
    gcongr
  -- the graph element
  let F1 : BoundedContinuousFunction (WFState d) ℝ := polyB f
  let F2 : BoundedContinuousFunction (WFState d) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : WFState d => eval x.val (G0 f) + ∑ i, b x i * eval x.val (pderiv i f),
      (polyB (G0 f)).continuous.add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hb).mul (polyB (pderiv i f)).continuous)⟩
  have hmem : (F1, F2) ∈ {fg : BoundedContinuousFunction (WFState d) ℝ ×
      BoundedContinuousFunction (WFState d) ℝ | fg ∈ simplexDiffusionGraph b ∧
        ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p} :=
    ⟨⟨fun y => eval y f, contDiff_eval 2 f, fun x => rfl, fun x => (op_eval b f x).symm⟩,
      f, fun x => rfl⟩
  refine ⟨F1 - F2, ?_, ⟨(F1, F2), hmem, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hpt : ∀ x : WFState d, |(F1 - F2 - polyB q) x| ≤ ε / 2 + ε / 4 := by
    intro x
    have e : (F1 - F2 - polyB q) x = eval x.val (f - Gp β f - q) +
        ∑ i, (eval x.val (β i) - b x i) * eval x.val (pderiv i f) := by
      have hF1 : F1 x = eval x.val f := rfl
      have hF2 : F2 x = eval x.val (G0 f) + ∑ i, b x i * eval x.val (pderiv i f) := rfl
      rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply, hF1, hF2,
        polyB_apply]
      simp only [Gp, map_sub, map_add, map_sum, map_mul]
      have : ∑ i, (eval x.val (β i) - b x i) * eval x.val (pderiv i f) =
          ∑ i, eval x.val (β i) * eval x.val (pderiv i f) -
            ∑ i, b x i * eval x.val (pderiv i f) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_eval_le_nK _ x).trans (hf1.trans (by linarith))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |(eval x.val (β i) - b x i) * eval x.val (pderiv i f)|
          ≤ ∑ i, δ * nK (pderiv i f) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (hβerr x i) (abs_eval_le_nK _ x) (abs_nonneg _) hδ0.le
        _ = δ * N1 f := by rw [N1, Finset.mul_sum]
        _ ≤ δ * M := mul_le_mul_of_nonneg_left hN1f hδ0.le
        _ ≤ ε / 4 := hδM
  have h1 : ‖F1 - F2 - polyB q‖ ≤ ε / 2 + ε / 4 :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => by
      rw [Real.norm_eq_abs]; exact hpt x
  calc ‖F1 - F2 - h‖ = ‖(F1 - F2 - polyB q) + (polyB q - h)‖ := by congr 1; abel
    _ ≤ ‖F1 - F2 - polyB q‖ + ‖polyB q - h‖ := norm_add_le _ _
    _ < ε / 2 + ε / 4 + ε / 4 := add_lt_add_of_le_of_lt h1 hq
    _ = ε := by ring

