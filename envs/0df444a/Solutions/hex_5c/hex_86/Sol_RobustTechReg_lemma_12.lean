-- Prove2me | solution 1 for RobustTechReg.lemma_12
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:51:03.62561+00:00
-- url     : https://prove2.me/submissions/99b9c5ad-bdf3-45f5-8d5c-9d85c5f3ae7f

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace L12Counter

open RobustTechReg

/-! ### Technology space `[0, 2]`, payoff `v(1,l) = l²`, `v(0,l) = -l`, `g = id` -/

def L2 : TechSpace where
  carrier := Set.Icc 0 2
  isCompact := isCompact_Icc
  nonempty := ⟨0, by norm_num⟩
  nonneg := fun _ hy => hy.1
  discrete_or_continuous := Or.inr ⟨0, 2, by norm_num, rfl⟩

lemma L2_top : L2.top = 2 := by
  show sSup (Set.Icc (0:ℝ) 2) = 2
  exact csSup_Icc (by norm_num)

def v : StatePayoff where
  good := fun l => l ^ 2
  bad := fun l => -l

lemma hv : IsPrincipalPayoff v where
  good_strictMono := by
    intro x hx y hy hxy
    simp only [v]
    have hx' : (0:ℝ) ≤ x := hx
    nlinarith
  bad_strictAnti := by
    intro x _ y _ hxy
    simp only [v]; linarith
  good_C1 := by simp only [v]; exact contDiffOn_id.pow 2
  bad_C1 := by simp only [v]; exact contDiffOn_id.neg
  good_zero := by simp [v]
  bad_zero := by simp [v]

lemma U_ind (μ l : ℝ) : (v.comp id).ind μ l = μ * l ^ 2 - (1 - μ) * l := by
  simp only [StatePayoff.ind, StatePayoff.comp, v, Function.comp, id]; ring

/-- For `μ < 1/3` the unique static optimum on `[0,2]` is `0`. -/
lemma staticOpt_low (μ : ℝ) (h0 : 0 ≤ μ) (h : μ < 1/3) : staticOpt (v.comp id) L2 μ = 0 := by
  unfold staticOpt
  have e : {l | l ∈ L2.carrier ∧ ∀ l' ∈ L2.carrier, (v.comp id).ind μ l' ≤ (v.comp id).ind μ l} =
      {0} := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, U_ind]
    constructor
    · rintro ⟨hl, hmax⟩
      have hl' : l ∈ Set.Icc (0:ℝ) 2 := hl
      have h1 := hmax 0 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num)
      by_contra hne
      have hpos : 0 < l := lt_of_le_of_ne hl'.1 (Ne.symm hne)
      have : μ * l - (1 - μ) < 0 := by nlinarith [hl'.2]
      nlinarith
    · rintro rfl
      refine ⟨show (0:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num, fun l' hl' => ?_⟩
      have hl'' : l' ∈ Set.Icc (0:ℝ) 2 := hl'
      have : μ * l' - (1 - μ) ≤ 0 := by nlinarith [hl''.2]
      nlinarith [hl''.1]
  rw [e, csSup_singleton]

/-- For `μ ≥ 1/3` the largest static optimum on `[0,2]` is `2`. -/
lemma staticOpt_high (μ : ℝ) (h : 1/3 ≤ μ) : staticOpt (v.comp id) L2 μ = 2 := by
  unfold staticOpt
  refine IsGreatest.csSup_eq ⟨⟨show (2:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num, fun l' hl' => ?_⟩,
    fun l hl => (show l ∈ Set.Icc (0:ℝ) 2 from hl.1).2⟩
  have hl'' : l' ∈ Set.Icc (0:ℝ) 2 := hl'
  rw [U_ind, U_ind]
  have : 0 ≤ (2 - l') * (μ * (2 + l') - (1 - μ)) := by
    apply mul_nonneg (by linarith [hl''.2]); nlinarith [hl''.1]
  nlinarith

lemma bt_mid (s : ℝ) (hs0 : 0 < s) (hs : s < 2) : beliefThreshold (v.comp id) L2 s = 1/3 := by
  unfold beliefThreshold
  rw [L2_top, if_neg (ne_of_lt hs)]
  have e : {μ | μ ∈ Set.Icc (0:ℝ) 1 ∧ s ≤ staticOpt (v.comp id) L2 μ} = Set.Icc (1/3) 1 := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hle⟩
      refine ⟨?_, h1⟩
      by_contra hlt
      push Not at hlt
      rw [staticOpt_low μ h0 hlt] at hle
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by linarith, h1⟩, ?_⟩
      rw [staticOpt_high μ h0]; linarith
  rw [e, csInf_Icc (by norm_num)]

/-! ### The distribution `f̂_{1} = (1/3) δ_{(1,2)} + (2/3) δ_{(0,2)}` -/

noncomputable def fh : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1/3) • Measure.dirac ((1:ℝ), (2:ℝ)) +
    ENNReal.ofReal (2/3) • Measure.dirac ((0:ℝ), (2:ℝ))

lemma fh_apply (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    fh A = ENNReal.ofReal (1/3) * A.indicator 1 ((1:ℝ), (2:ℝ)) +
      ENNReal.ofReal (2/3) * A.indicator 1 ((0:ℝ), (2:ℝ)) := by
  simp only [fh, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]

lemma pts_ne : ((1:ℝ), (2:ℝ)) ≠ ((0:ℝ), (2:ℝ)) := by
  intro h; have := congrArg Prod.fst h; norm_num at this

lemma fh_prob : IsProbabilityMeasure fh := by
  constructor
  rw [fh_apply _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma fh_supp : ∀ p ∈ msupp fh, p = ((1:ℝ), (2:ℝ)) ∨ p = ((0:ℝ), (2:ℝ)) := by
  intro p hp
  by_contra hne
  push Not at hne
  set T : Set (ℝ × ℝ) := {((1:ℝ), (2:ℝ)), ((0:ℝ), (2:ℝ))}
  have hT : IsClosed T := (Set.toFinite T).isClosed
  have hpT : p ∈ Tᶜ := by
    simp only [T, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact hne
  have h := hp Tᶜ (hT.isOpen_compl.mem_nhds hpT)
  rw [fh_apply _ hT.isOpen_compl.measurableSet] at h
  have h1 : ((1:ℝ), (2:ℝ)) ∉ Tᶜ := by simp [T]
  have h2 : ((0:ℝ), (2:ℝ)) ∉ Tᶜ := by simp [T]
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2] at h
  simp at h

lemma isFhat : IsFhat L2 (v.comp id) 1 fh := by
  refine ⟨fh_prob, fun p hp => ?_, ?_, fun s hs h1s hs2 => ?_⟩
  · rw [L2_top]
    rcases fh_supp p hp with rfl | rfl
    · right; rfl
    · left; exact ⟨rfl, by norm_num⟩
  · rw [L2_top, bt_mid 1 (by norm_num) (by norm_num),
      fh_apply _ (measurableSet_singleton _)]
    rw [Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (fun h => pts_ne (Set.mem_singleton_iff.1 h).symm)]
    simp
  · rw [L2_top] at hs2 ⊢
    rw [bt_mid 1 (by norm_num) (by norm_num), bt_mid s (by linarith) hs2,
      fh_apply _ ((measurableSet_singleton _).prod measurableSet_Icc)]
    have m1 : ((1:ℝ), (2:ℝ)) ∉ ({(0:ℝ)} ×ˢ Set.Icc s 2 : Set (ℝ × ℝ)) := by
      simp [Set.mem_prod]
    have m2 : ((0:ℝ), (2:ℝ)) ∈ ({(0:ℝ)} ×ˢ Set.Icc s 2 : Set (ℝ × ℝ)) := by
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc, true_and]
      exact ⟨by linarith, le_refl _⟩
    rw [Set.indicator_of_notMem m1, Set.indicator_of_mem m2]
    norm_num

/-! ### The two sides of Lemma 12 at `s = 1` -/

lemma restrict_fh : fh.restrict {p : ℝ × ℝ | (1:ℝ) < p.2} = fh := by
  have hm : MeasurableSet {p : ℝ × ℝ | (1:ℝ) < p.2} := measurableSet_lt measurable_const measurable_snd
  classical
  simp only [fh, Measure.restrict_add, Measure.restrict_smul]
  rw [restrict_dirac' hm, restrict_dirac' hm]
  norm_num

lemma int_fh (F : ℝ × ℝ → ℝ) :
    ∫ p, F p ∂fh = (1/3) * F ((1:ℝ), (2:ℝ)) + (2/3) * F ((0:ℝ), (2:ℝ)) := by
  rw [fh, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem not_lemma_12 : ¬ (∀ (L : TechSpace) (a b : ℝ) (hL : L.carrier = Set.Icc a b) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (l₀ : ℝ) (hl₀ : l₀ ∈ Set.Ioo a b) (f : Measure (ℝ × ℝ)) (hf : IsFhat L (v.comp g) l₀ f)
    (s : ℝ) (hs : s ∈ L.carrier) (hls : l₀ ≤ s),
    ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 p.2 ∂f =
      ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 s ∂f) := by
  intro h
  have e := h L2 0 2 rfl v hv id strictMono_id (convexOn_id convex_univ) 1 (by norm_num) fh isFhat
    1 (show (1:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num) le_rfl
  rw [restrict_fh, int_fh, int_fh] at e
  simp only [U_ind] at e
  norm_num at e

end L12Counter

open RobustTechReg in
theorem solution : ¬ (∀ (L : TechSpace) (a b : ℝ) (hL : L.carrier = Set.Icc a b) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (l₀ : ℝ) (hl₀ : l₀ ∈ Set.Ioo a b) (f : Measure (ℝ × ℝ)) (hf : IsFhat L (v.comp g) l₀ f)
    (s : ℝ) (hs : s ∈ L.carrier) (hls : l₀ ≤ s),
    ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 p.2 ∂f =
      ∫ p in {p : ℝ × ℝ | s < p.2}, (v.comp g).ind p.1 s ∂f) :=
  L12Counter.not_lemma_12
