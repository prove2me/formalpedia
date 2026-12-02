-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:07:15.242159+00:00
-- url     : https://prove2.me/submissions/86183114-fdc9-47e6-bd28-fc5875ff456c

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_48.hex_ce.Thm_GIGnBounds_Tail_eqCount_mgf_short

open MeasureTheory ProbabilityTheory Real

namespace GIGnBounds.Tail
namespace L6Aux

lemma pow_le_exp (u lam r : ℝ) (hu : 0 ≤ u) (hl : 0 < lam) (hr : 0 < r) :
    u ^ r ≤ (r / (exp 1 * lam)) ^ r * exp (lam * u) := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ exp (v - 1) := fun v _ => by
    have := add_one_le_exp (v - 1); linarith
  have h1 : lam * u / r ≤ exp (lam * u / r - 1) := key _ (by positivity)
  have h2 : (lam * u / r) ^ r ≤ exp (lam * u / r - 1) ^ r :=
    rpow_le_rpow (by positivity) h1 hr.le
  rw [← exp_mul, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h2
  rw [div_rpow (by positivity) hr.le, mul_rpow hl.le hu] at h2
  have e1 : exp (lam * u - r) = exp (lam * u) * exp (-r) := by rw [← exp_add]; ring_nf
  rw [e1] at h2
  have hlr : 0 < lam ^ r := rpow_pos_of_pos hl r
  have hrr : 0 < r ^ r := rpow_pos_of_pos hr r
  rw [div_rpow hr.le (by positivity), mul_rpow (exp_pos 1).le hl.le, exp_one_rpow]
  rw [div_le_iff₀ hrr] at h2
  have e2 : exp (-r) = (exp r)⁻¹ := exp_neg r
  rw [e2] at h2
  have : u ^ r = lam ^ r * u ^ r / lam ^ r := by field_simp
  rw [this, div_le_iff₀ hlr]
  have hexp : 0 < exp r := exp_pos r
  calc lam ^ r * u ^ r ≤ exp (lam * u) * (exp r)⁻¹ * r ^ r := h2
    _ = r ^ r / (exp r * lam ^ r) * exp (lam * u) * lam ^ r := by field_simp

lemma abs_pow_le (y lam r : ℝ) (hl : 0 < lam) (hr : 0 < r) :
    |y| ^ r ≤ (r / (exp 1 * lam)) ^ r * (exp (lam * y) + exp (-(lam * y))) := by
  have h1 := pow_le_exp |y| lam r (abs_nonneg y) hl hr
  have h2 : exp (lam * |y|) ≤ exp (lam * y) + exp (-(lam * y)) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-(lam * y))]
    · rw [abs_of_nonpos h, show lam * -y = -(lam * y) by ring]; linarith [exp_pos (lam * y)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

lemma const_bound (r m2 x : ℝ) (hr : 2 ≤ r) (hm : 0 ≤ m2) (hx : 0 ≤ x) :
    2 * exp 1 * ((40 * r * m2 / exp 1) ^ r * x) ≤
      52 / 10 * (35 * (1 + m2)) ^ r * r ^ ((5 : ℝ) / 2 * r) * x := by
  have hr0 : 0 ≤ r := by linarith
  have he : (27 : ℝ) / 10 ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have he' : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
  have h1 : (40 * r * m2 / exp 1) ^ r = (40 / exp 1) ^ r * r ^ r * m2 ^ r := by
    rw [show 40 * r * m2 / exp 1 = 40 / exp 1 * r * m2 by ring,
      mul_rpow (by positivity) hm, mul_rpow (by positivity) hr0]
  have h2 : (40 / exp 1) ^ r ≤ 15 ^ r := by
    apply rpow_le_rpow (by positivity) _ hr0
    rw [div_le_iff₀ (exp_pos 1)]; linarith
  have h3 : r ^ r ≤ r ^ ((5 : ℝ) / 2 * r) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have h4 : m2 ^ r ≤ (1 + m2) ^ r := rpow_le_rpow hm (by linarith) hr0
  have h5 : 2 * exp 1 * 15 ^ r ≤ 52 / 10 * 35 ^ r := by
    have : (35 : ℝ) ^ r = 15 ^ r * (7 / 3) ^ r := by
      rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h6 : (7 / 3 : ℝ) ^ (2 : ℝ) ≤ (7 / 3) ^ r :=
      rpow_le_rpow_of_exponent_le (by norm_num) hr
    have h7 : (7 / 3 : ℝ) ^ (2 : ℝ) = 49 / 9 := by norm_num
    rw [this]
    have h15 : 0 < (15 : ℝ) ^ r := by positivity
    nlinarith
  rw [h1, mul_rpow (by norm_num) (by linarith)]
  have hA : 0 ≤ (15 : ℝ) ^ r := by positivity
  calc 2 * exp 1 * ((40 / exp 1) ^ r * r ^ r * m2 ^ r * x)
      ≤ 2 * exp 1 * (15 ^ r * r ^ ((5 : ℝ) / 2 * r) * (1 + m2) ^ r * x) := by gcongr
    _ = (2 * exp 1 * 15 ^ r) * ((1 + m2) ^ r * r ^ ((5 : ℝ) / 2 * r) * x) := by ring
    _ ≤ (52 / 10 * 35 ^ r) * ((1 + m2) ^ r * r ^ ((5 : ℝ) / 2 * r) * x) := by gcongr
    _ = _ := by ring

lemma measurable_natCard' {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount' {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => eqCount (R ω) (fun j => X j ω) t) := by
  unfold eqCount
  apply measurable_natCard' (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const


variable {μS : Measure ℝ} [IsProbabilityMeasure μS]

lemma integrable_sq (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) :
    Integrable (fun x : ℝ => x ^ 2) μS := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg x)]
  exact hS2

lemma m2_ge_one (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) : 1 ≤ ∫ x, x ^ 2 ∂μS := by
  have hi2 := integrable_sq hS2
  have hi1 := hS.integrable
  have h : 0 ≤ ∫ x, (x ^ 2 - 2 * x + 1) ∂μS := by
    apply integral_nonneg; intro x
    show (0:ℝ) ≤ x ^ 2 - 2 * x + 1
    nlinarith [sq_nonneg (x - 1)]
  rw [integral_add (f := fun x => x ^ 2 - 2 * x) (g := fun _ => (1:ℝ))
    (hi2.sub (hi1.const_mul 2)) (integrable_const _),
    integral_sub (f := fun x => x ^ 2) (g := fun x => 2 * x) hi2 (hi1.const_mul 2),
    integral_const_mul] at h
  unfold mean at hS1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [hS1] at h; linarith


end L6Aux
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.L6Aux in
theorem solution (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤)
    (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 2 ≤ r) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (t : ℝ) (ht₁ : 2 / (n : ℝ) ≤ t) (ht₂ : t ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r) ∂P ≤ ENNReal.ofReal (52 / 10 * (35 * (1 + ∫ x, x ^ 2 ∂μS)) ^ r * r ^ ((5 : ℝ) / 2 * r) * ((n : ℝ) * t) ^ (r / 2)) := by
  classical
  set m2 := ∫ x, x ^ 2 ∂μS with hm2def
  have hm2pos : 0 < m2 := lt_of_lt_of_le one_pos (m2_ge_one hS hS1 hS2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht₁
  have hnt : 2 ≤ (n : ℝ) * t := by
    have := (div_le_iff₀' hn0).mp ht₁; linarith
  set L := 1 / (40 * m2 * sqrt ((n : ℝ) * t)) with hLdef
  have hsq : 1 ≤ sqrt ((n : ℝ) * t) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt (by linarith)
  have hL0 : 0 < L := by positivity
  have hLle : L ≤ 1 / (16 * m2) := by
    rw [hLdef]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hL2 : L ^ 2 * ((n : ℝ) * t) = 1 / (1600 * m2 ^ 2) := by
    rw [hLdef, div_pow, mul_pow, mul_pow, sq_sqrt (by linarith)]; field_simp; ring
  -- server-level independence
  have hind : ∀ i, iIndepFun (fun o => F.srv i o) P := fun i =>
    F.indep_srv.precomp (g := fun o : Option ℕ => (i, o)) (fun x y hxy => by simpa using hxy)
  set W : Ω → (Fin n → Option ℕ → ℝ) := fun ω i o => F.srv i o ω with hW
  have hWm : Measurable W := by
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro o; exact F.measurable_srv i o
  have hprob : ∀ i o, IsProbabilityMeasure (P.map (F.srv i o)) :=
    fun i o => Measure.isProbabilityMeasure_map (F.measurable_srv i o).aemeasurable
  have hlawW : P.map W = Measure.infinitePi (fun i => Measure.infinitePi (fun o => P.map (F.srv i o))) := by
    have h1 := F.indep_srv.map_fun_eq_infinitePi_map (fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2)
    have hW' : W = (MeasurableEquiv.curry (Fin n) (Option ℕ) ℝ) ∘
        (fun ω (p : Fin n × Option ℕ) => F.srv p.1 p.2 ω) := by
      funext ω; rfl
    rw [hW', ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_pi_iff.mpr fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2), h1]
    exact Measure.infinitePi_map_curry (fun i o => P.map (F.srv i o))
  have hblock : iIndepFun (fun i ω => W ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω => W ω i)
      (fun i => (measurable_pi_apply i).comp hWm)]
    have : (fun ω i => W ω i) = W := rfl
    rw [this, hlawW]
    congr 1; funext i
    rw [(hind i).map_fun_eq_infinitePi_map (F.measurable_srv i)]
  -- mgf of the pooled centred count
  have hmgf : ∀ c : ℝ, |c| ≤ 1 / (16 * m2) →
      ∫⁻ ω, ENNReal.ofReal (exp (c * (∑ i, (F.Ne i ω t : ℝ) - n * t))) ∂P ≤
        ENNReal.ofReal (exp (1600 * m2 ^ 2 * c ^ 2 * t)) ^ n := by
    intro c hc
    let g : Fin n → (Option ℕ → ℝ) → ENNReal := fun _ w =>
      ENNReal.ofReal (exp (c * ((eqCount (w none) (fun j => w (some j)) t : ℝ) - t)))
    have hgm : ∀ i, Measurable (g i) := by
      intro i
      have := measurable_eqCount' (fun w : Option ℕ → ℝ => w none) (fun j w => w (some j))
        (measurable_pi_apply none) (fun j => measurable_pi_apply (some j)) t
      exact ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul
        ((measurable_from_nat.comp this).sub measurable_const)))
    have hX : iIndepFun (fun i ω => g i (W ω i)) P := hblock.comp g hgm
    have hXm : ∀ i, Measurable (fun ω => g i (W ω i)) :=
      fun i => (hgm i).comp ((measurable_pi_apply i).comp hWm)
    have hpt : ∀ ω, ENNReal.ofReal (exp (c * (∑ i, (F.Ne i ω t : ℝ) - n * t))) =
        ∏ i, g i (W ω i) := by
      intro ω
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le), ← exp_sum]
      congr 2
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [ServiceFamily.Ne, hW]
    simp_rw [hpt]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hX hXm]
    calc ∏ i, ∫⁻ ω, g i (W ω i) ∂P ≤ ∏ _i : Fin n, ENNReal.ofReal (exp (1600 * m2 ^ 2 * c ^ 2 * t)) := by
          apply Finset.prod_le_prod'; intro i _
          exact eqCount_mgf_short μS hS hS1 hS2 Ω P (fun o => F.srv i o) (F.measurable_srv i) (hind i)
            (F.law_srv_none i) (F.law_srv_some i) t ht0 ht₂ c hc
      _ = _ := by simp
  have hZm : Measurable (fun ω => ∑ i, (F.Ne i ω t : ℝ) - n * t) := by
    refine (Finset.measurable_sum _ fun i _ => ?_).sub measurable_const
    exact measurable_from_nat.comp (measurable_eqCount' (F.srv i none)
      (fun j => F.srv i (some j)) (F.measurable_srv i none) (fun j => F.measurable_srv i (some j)) t)
  set Z : Ω → ℝ := fun ω => ∑ i, (F.Ne i ω t : ℝ) - n * t with hZdef
  set K := (r / (exp 1 * L)) ^ r with hKdef
  have hexp1 : ∀ c : ℝ, |c| = L →
      ∫⁻ ω, ENNReal.ofReal (exp (c * Z ω)) ∂P ≤ ENNReal.ofReal (exp 1) := by
    intro c hc
    refine (hmgf c (hc ▸ hLle)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    congr 2
    have : c ^ 2 = L ^ 2 := by rw [← sq_abs, hc]
    rw [this]
    calc (n : ℝ) * (1600 * m2 ^ 2 * L ^ 2 * t) = 1600 * m2 ^ 2 * (L ^ 2 * ((n : ℝ) * t)) := by ring
      _ = 1 := by rw [hL2]; field_simp
  have hr0 : 0 < r := by linarith
  calc ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal K * (ENNReal.ofReal (exp (L * Z ω)) +
          ENNReal.ofReal (exp (-L * Z ω))) ∂P := by
        apply lintegral_mono; intro ω
        dsimp only
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := abs_pow_le (Z ω) L r hL0 hr0
        rw [neg_mul]; exact this
    _ = ENNReal.ofReal K * (∫⁻ ω, ENNReal.ofReal (exp (L * Z ω)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (exp (-L * Z ω)) ∂P) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (exp 1) + ENNReal.ofReal (exp 1)) := by
        gcongr
        · exact hexp1 L (abs_of_pos hL0)
        · exact hexp1 (-L) (by rw [abs_neg, abs_of_pos hL0])
    _ = ENNReal.ofReal (2 * exp 1 * ((40 * r * m2 / exp 1) ^ r * ((n : ℝ) * t) ^ (r / 2))) := by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hK : K = (40 * r * m2 / exp 1) ^ r * ((n : ℝ) * t) ^ (r / 2) := by
          rw [hKdef, hLdef]
          have : r / (exp 1 * (1 / (40 * m2 * sqrt ((n : ℝ) * t)))) =
              40 * r * m2 / exp 1 * sqrt ((n : ℝ) * t) := by field_simp
          rw [this, mul_rpow (by positivity) (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul (by linarith)]
          ring_nf
        rw [hK]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (const_bound r m2 _ hr hm2pos.le (by positivity))

