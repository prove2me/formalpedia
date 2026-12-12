-- Prove2me | solution 1 for LIPAlgorithm.corollary_4_7
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:23:01.197817+00:00
-- url     : https://prove2.me/submissions/00e4c533-2069-4485-b5f3-f8434322b452

import Definitions.hex_e7.hex_ab.Def_LIPAlgorithm_heatDelta
import Theorems.hex_25.hex_0c.Thm_LIPAlgorithm_theorem_4_6

open LIPAlgorithm
open RegevLWE.GaussConv (dual rho)
open RegevLWE.Hyperplane (discreteGaussian rhoLattice)
open Filter
open scoped Topology

private theorem resolved_zero {n : ℕ} (L : Submodule ℤ (E n)) (w : E n) : Resolved L 0 w := by
  have hind : indepSets L 0 = {∅} := by
    ext B
    constructor
    · intro h
      exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp h.2.1)
    · intro h
      rcases Set.mem_singleton_iff.mp h with rfl
      simp [indepSets]
  have hpoly : polyP L 0 = {0} := by simp [polyP, hind, pSum]
  refine ⟨0, by simp [hpoly, extremePoints_singleton], ?_⟩
  ext p
  simp only [faceF, hpoly, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨And.left, fun hp => by simp [hp]⟩

/-- An ambiguous rank can rule out its own step and the following step. -/
private theorem residual_le {n : ℕ} (L : Submodule ℤ (E n)) (w : E n) :
    (n : ℝ) - (fixedSteps L w).card ≤ 2 * (ambCount L w : ℝ) := by
  classical
  let I := Finset.Icc 1 n
  let A := I.filter (fun j => Ambiguous L j w)
  let good := fun j : ℕ => Resolved L (j - 1) w ∧ Resolved L j w
  have hbad : I.filter (fun j => ¬ good j) ⊆ A ∪ A.image Nat.succ := by
    intro j hj
    obtain ⟨hjI, hjbad⟩ := Finset.mem_filter.mp hj
    have hjbounds := Finset.mem_Icc.mp hjI
    by_cases hjr : Resolved L j w
    · have ha : Ambiguous L (j - 1) w := fun hprev => hjbad ⟨hprev, hjr⟩
      have hpos : 1 ≤ j - 1 := by
        by_contra! h
        exact ha (by simpa [show j - 1 = 0 by omega] using resolved_zero L w)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 1, ?_, by omega⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, ha⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjI, hjr⟩)
  have hle := (Finset.card_le_card hbad).trans (Finset.card_union_le A (A.image Nat.succ))
  rw [Finset.card_image_of_injective A Nat.succ_injective] at hle
  have hpart := Finset.card_filter_add_card_filter_not (s := I) good
  have hI : I.card = n := by simp [I]
  rw [hI] at hpart
  have hnat : n ≤ (fixedSteps L w).card + 2 * ambCount L w := by
    change n ≤ (I.filter good).card + 2 * A.card
    omega
  have hreal : (n : ℝ) ≤ (fixedSteps L w).card + 2 * (ambCount L w : ℝ) := by exact_mod_cast hnat
  linarith

private theorem discrete_dual {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (dual L) := by
  classical
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  have hB : (innerₗ (E n)).Nondegenerate := by
    constructor <;> intro x hx <;> exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x)
  change DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ (E n)) L)
  rw [← b.ofZLatticeBasis_span ℝ, LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB]
  infer_instance

private theorem summable_rho {n : ℕ} (M : Submodule ℤ (E n)) [DiscreteTopology M]
    {s : ℝ} (hs : s ≠ 0) : Summable (fun x : M => rho s (x : E n)) := by
  let a : ℝ := Real.pi / s ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hEmb : Topology.IsClosedEmbedding (Subtype.val : M → E n) :=
    (show IsClosed (M : Set (E n)) from M.toAddSubgroup.isClosed_of_discrete).isClosedEmbedding_subtypeVal
  have ht : Tendsto (fun x : M => ‖(x : E n)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding hEmb
  let r : ℝ := -(Module.finrank ℤ M : ℝ) - 1
  have hsum := ZLattice.summable_norm_rpow M r (by dsimp [r]; linarith)
  have hgauss : (fun x : ℝ => Real.exp (-a * x ^ 2)) =O[atTop] (fun x : ℝ => x ^ r) := by
    have ho := (cexp_neg_quadratic_isLittleO_rpow_atTop (a := (-(a : ℂ)))
      (by simpa using neg_neg_of_pos ha) 0 r).isBigO.norm_left
    simpa only [Complex.neg_re, Complex.ofReal_re, mul_zero, zero_mul, add_zero, Complex.norm_exp,
      Complex.mul_re, Complex.neg_im, Complex.ofReal_im, ← Complex.ofReal_pow, mul_zero, sub_zero]
      using ho
  have heq (x : M) : rho s (x : E n) = Real.exp (-a * ‖(x : E n)‖ ^ 2) := by
    unfold rho a
    congr 1
    ring
  have hcomp : (fun x : M => rho s (x : E n)) =O[cofinite] (fun x : M => ‖x‖ ^ r) := by
    simpa only [heq, Function.comp_def, Submodule.norm_coe] using hgauss.comp_tendsto ht
  exact summable_of_isBigO hsum hcomp

/-- The normalized Gaussian on the dual lattice has nonnegative mass and total mass one. -/
private theorem gauss_mass {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℝ} (hs : s ≠ 0) :
    let p := discreteGaussian (dual L) s
    (∀ w, 0 ≤ p w) ∧ Summable p ∧ ∑' w, p w = 1 := by
  let := discrete_dual L
  have hf := summable_rho (dual L) hs
  have hpos : 0 < rhoLattice s (dual L) :=
    hf.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨fun _ => div_nonneg (Real.exp_pos _).le hpos.le, hf.div_const _, ?_⟩
  simpa only [discreteGaussian, tsum_div_const, rhoLattice] using div_self hpos.ne'

/-- Markov's inequality for a bounded nonnegative function on a discrete distribution. -/
private theorem probability_of_good {α : Type*} {p f : α → ℝ} {B t ε : ℝ} {S : Set α}
    (hp : ∀ x, 0 ≤ p x) (hsum : Summable p) (hmass : ∑' x, p x = 1)
    (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 < t)
    (hgood : ∀ x, f x ≤ t → x ∈ S) (hexp : ∑' x, p x * f x ≤ t * ε) :
    1 - ε ≤ ∑' x, S.indicator p x := by
  classical
  have hfun : Summable (fun x => p x * f x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hp x) (hf x))
      (fun x => mul_le_mul_of_nonneg_left (hB x) (hp x)) (hsum.mul_right B)
  have hin (T : Set α) : Summable (T.indicator p) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsum
    · intro x
      by_cases hx : x ∈ T <;> simp [hx, hp x]
    · intro x
      by_cases hx : x ∈ T <;> simp [hx, hp x]
  have hpoint (x : α) : t * Sᶜ.indicator p x ≤ p x * f x := by
    by_cases hx : x ∈ S
    · simpa [hx] using mul_nonneg (hp x) (hf x)
    · have hxt : t ≤ f x := le_of_not_ge fun h => hx (hgood x h)
      simpa [hx, mul_comm t] using mul_le_mul_of_nonneg_left hxt (hp x)
  have htail := (Summable.tsum_le_tsum hpoint ((hin Sᶜ).mul_left t) hfun).trans hexp
  rw [tsum_mul_left] at htail
  have htail' := (mul_le_mul_iff_right₀ ht).mp (by simpa only [mul_comm t] using htail)
  have hpart : (∑' x, S.indicator p x) + ∑' x, Sᶜ.indicator p x = 1 := by
    rw [← (hin S).tsum_add (hin Sᶜ), ← hmass]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  linarith

private theorem one_scale {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {C c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hC : 100 * c ≤ C)
    (hL : IsWellRounded L)
    (hmean : gaussExp L (scaleS C L) (fun w => (ambCount L w : ℝ)) ≤
      c * n / (C * Real.logb 2 n)) :
    (99 / 100 : ℝ) ≤ gaussProb L (scaleS C L)
      {w | (n : ℝ) - (fixedSteps L (w : E n)).card ≤ 2 * n / Real.logb 2 n} := by
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hnR
  have hlambda : RegevLWE.SmoothingLB.lambda1 L ≠ 0 := by
    intro hzero
    have hshell : minShell L = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.2.1 (norm_eq_zero.mp (hx.2.2.trans hzero))
    rw [IsWellRounded, hshell, Submodule.span_empty, IsZLattice.span_top] at hL
    have hnt : Nontrivial (E n) := by
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      infer_instance
    exact bot_ne_top hL
  have hs : scaleS C L ≠ 0 := by
    unfold scaleS
    apply div_ne_zero _ hlambda
    positivity
  obtain ⟨hp, hsum, hmass⟩ := gauss_mass L hs
  have ht : 0 < (n : ℝ) / Real.logb 2 n := by positivity
  have hmean' : gaussExp L (scaleS C L) (fun w => (ambCount L w : ℝ)) ≤
      ((n : ℝ) / Real.logb 2 n) * (1 / 100) := by
    apply hmean.trans
    have hc' : c / C ≤ (1 / 100 : ℝ) := by
      apply (div_le_iff₀ hCpos).mpr
      linarith
    rw [show c * (n : ℝ) / (C * Real.logb 2 n) = ((n : ℝ) / Real.logb 2 n) * (c / C) by ring]
    gcongr
  have hpGood := probability_of_good hp hsum hmass (B := (n : ℝ))
    (f := fun w : dual L => (ambCount L (w : E n) : ℝ))
    (S := {w : dual L | (n : ℝ) - (fixedSteps L (w : E n)).card ≤ 2 * n / Real.logb 2 n})
    (fun _ => by positivity) (fun w => by
      classical
      have hb : ambCount L (w : E n) ≤ n := by
        unfold ambCount
        exact (Finset.card_filter_le (s := Finset.Icc 1 n) _).trans (by simp)
      exact_mod_cast hb) ht
    (fun w hw => by
      apply (residual_le L w).trans
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hw (by norm_num)) hmean'
  norm_num only [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num] at hpGood
  exact hpGood

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ n₀ : ℕ,
      ∀ (n : ℕ) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L],
        n₀ ≤ n → IsWellRounded L →
          (99 / 100 : ℝ) ≤ gaussProb L (scaleS C L)
              {w | (n : ℝ) - (fixedSteps L (w : E n)).card ≤ 2 * n / Real.logb 2 n} ∧
          (99 / 100 : ℝ) ≤ gaussProb L (scaleS C L / Real.sqrt 2)
              {w | (n : ℝ) - (fixedSteps L (w : E n)).card ≤ 2 * n / Real.logb 2 n} := by
  obtain ⟨c, hc, h⟩ := theorem_4_6
  have hroot : 0 < Real.sqrt 2 := by positivity
  have hroot' : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith
  refine ⟨100 * c * Real.sqrt 2, by positivity, ?_⟩
  intro C hC
  have hlarge : 100 * c ≤ C := by nlinarith
  have hsmall : 100 * c ≤ C / Real.sqrt 2 := (le_div_iff₀ hroot).mpr hC
  obtain ⟨N, hN⟩ := h C (lt_of_lt_of_le (by positivity) hlarge)
  obtain ⟨M, hM⟩ := h (C / Real.sqrt 2) (lt_of_lt_of_le (by positivity) hsmall)
  refine ⟨max 2 (max N M), ?_⟩
  intro n L instD instL hn hL
  have h2 : 2 ≤ n := (le_max_left ..).trans hn
  have hnN : N ≤ n := (le_max_left N M).trans ((le_max_right ..).trans hn)
  have hnM : M ≤ n := (le_max_right N M).trans ((le_max_right ..).trans hn)
  refine ⟨one_scale L h2 hc hlarge hL (hN n L hnN hL).2, ?_⟩
  have hscale : scaleS (C / Real.sqrt 2) L = scaleS C L / Real.sqrt 2 := by
    unfold scaleS
    ring
  rw [← hscale]
  exact one_scale L h2 hc hsmall hL (hM n L hnM hL).2
