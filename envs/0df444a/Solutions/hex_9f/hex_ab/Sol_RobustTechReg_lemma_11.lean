-- Prove2me | solution 1 for RobustTechReg.lemma_11
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:55:41.791789+00:00
-- url     : https://prove2.me/submissions/da793289-2885-4365-89f6-619626edf72b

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

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace L12Counter

open RobustTechReg

/-! ### Lemma 11 fails: with prior `1/2` no obedient bad news process solves (N*) -/

lemma bt_top : beliefThreshold (v.comp id) L2 2 = 1 := by
  unfold beliefThreshold; rw [L2_top, if_pos rfl]

lemma bt_one : beliefThreshold (v.comp id) L2 1 = 1/3 := bt_mid 1 (by norm_num) (by norm_num)

lemma V_ind (μ l : ℝ) : v.ind μ l = μ * l ^ 2 - (1 - μ) * l := by
  simp only [StatePayoff.ind, v]; ring

lemma wo_lt (l : L2.Lvl) (h : (l : ℝ) < 2) : woPath (v.comp id) L2 (1/2) l = 1/2 := by
  unfold woPath; rw [staticOpt_high _ (by norm_num), if_pos h]

lemma wo_two (l : L2.Lvl) (h : (l : ℝ) = 2) : woPath (v.comp id) L2 (1/2) l = 1 := by
  unfold woPath; rw [staticOpt_high _ (by norm_num), if_neg (by rw [h]; exact lt_irrefl _), h, bt_top]

lemma lvl_le_two (l : L2.Lvl) : (l : ℝ) ≤ 2 := (show (l : ℝ) ∈ Set.Icc (0:ℝ) 2 from l.2).2

lemma wo_mono : Monotone (woPath (v.comp id) L2 (1/2)) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := hab
  rcases lt_or_eq_of_le (lvl_le_two b) with hb | hb
  · rw [wo_lt a (lt_of_le_of_lt hab' hb), wo_lt b hb]
  · rw [wo_two b hb]
    rcases lt_or_eq_of_le (lvl_le_two a) with ha | ha
    · rw [wo_lt a ha]; norm_num
    · rw [wo_two a ha]

lemma wo_rc (l : L2.Lvl) : ContinuousWithinAt (woPath (v.comp id) L2 (1/2)) (Set.Ici l) l := by
  rcases lt_or_eq_of_le (lvl_le_two l) with hl | hl
  · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : L2.Lvl => (1/2:ℝ)) _ _).congr_of_eventuallyEq ?_ (wo_lt l hl)
    have ho : IsOpen {y : L2.Lvl | (y : ℝ) < 2} := isOpen_lt continuous_subtype_val continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hl)] with y hy
    exact wo_lt y hy
  · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : L2.Lvl => (1:ℝ)) _ _).congr (fun y hy => wo_two y ?_) (wo_two l hl)
    have : (l : ℝ) ≤ y := hy
    linarith [lvl_le_two y]

/-- the cheaper feasible distribution `(3/4) δ_{(1/3,1)} + (1/4) δ_{(1,2)}` -/
noncomputable def fq : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (3/4) • Measure.dirac ((1/3:ℝ), (1:ℝ)) +
    ENNReal.ofReal (1/4) • Measure.dirac ((1:ℝ), (2:ℝ))

lemma fq_apply (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    fq A = ENNReal.ofReal (3/4) * A.indicator 1 ((1/3:ℝ), (1:ℝ)) +
      ENNReal.ofReal (1/4) * A.indicator 1 ((1:ℝ), (2:ℝ)) := by
  simp only [fq, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]

lemma fq_prob : IsProbabilityMeasure fq := by
  constructor
  rw [fq_apply _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma fq_supp : ∀ p ∈ msupp fq, p = ((1/3:ℝ), (1:ℝ)) ∨ p = ((1:ℝ), (2:ℝ)) := by
  intro p hp
  by_contra hne
  push Not at hne
  set T : Set (ℝ × ℝ) := {((1/3:ℝ), (1:ℝ)), ((1:ℝ), (2:ℝ))}
  have hT : IsClosed T := (Set.toFinite T).isClosed
  have hpT : p ∈ Tᶜ := by
    simp only [T, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact hne
  have h := hp Tᶜ (hT.isOpen_compl.mem_nhds hpT)
  rw [fq_apply _ hT.isOpen_compl.measurableSet] at h
  have h1 : ((1/3:ℝ), (1:ℝ)) ∉ Tᶜ := by simp [T]
  have h2 : ((1:ℝ), (2:ℝ)) ∉ Tᶜ := by simp [T]
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2] at h
  simp at h

lemma setInt_fq (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (F : ℝ × ℝ → ℝ) :
    ∫ p in S, F p ∂fq = (3/4) * S.indicator F ((1/3:ℝ), (1:ℝ)) +
      (1/4) * S.indicator F ((1:ℝ), (2:ℝ)) := by
  classical
  simp only [fq, Measure.restrict_add, Measure.restrict_smul]
  rw [restrict_dirac' hS, restrict_dirac' hS]
  have hi : ∀ (a : ℝ × ℝ) (c : ℝ), 0 ≤ c → ∫ p, F p ∂(ENNReal.ofReal c • (if a ∈ S then Measure.dirac a else 0)) =
      c * S.indicator F a := by
    intro a c hc
    split_ifs with ha
    · rw [integral_smul_measure, integral_dirac, Set.indicator_of_mem ha, ENNReal.toReal_ofReal hc,
        smul_eq_mul]
    · rw [smul_zero, integral_zero_measure, Set.indicator_of_notMem ha, mul_zero]
  have hint : ∀ (a : ℝ × ℝ) (c : ℝ), Integrable F (ENNReal.ofReal c • (if a ∈ S then Measure.dirac a else 0)) := by
    intro a c
    split_ifs
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · rw [smul_zero]; exact integrable_zero_measure
  rw [integral_add_measure (hint _ _) (hint _ _), hi _ _ (by norm_num), hi _ _ (by norm_num)]

lemma int_fq (F : ℝ × ℝ → ℝ) :
    ∫ p, F p ∂fq = (3/4) * F ((1/3:ℝ), (1:ℝ)) + (1/4) * F ((1:ℝ), (2:ℝ)) := by
  have := setInt_fq Set.univ MeasurableSet.univ F
  rw [Measure.restrict_univ] at this
  simpa using this

lemma fq_feasible : NStarFeasible L2 (1/2) (v.comp id) fq := by
  refine ⟨⟨fq_prob, ?_⟩, ?_, ?_, ?_⟩
  · have hm : MeasurableSet (Set.Icc (0:ℝ) 1 ×ˢ L2.carrier)ᶜ :=
      (measurableSet_Icc.prod (show MeasurableSet (Set.Icc (0:ℝ) 2) from measurableSet_Icc)).compl
    rw [fq_apply _ hm]
    have h1 : ((1/3:ℝ), (1:ℝ)) ∉ (Set.Icc (0:ℝ) 1 ×ˢ L2.carrier)ᶜ := by
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod]
      exact ⟨⟨by norm_num, by norm_num⟩, show (1:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num⟩
    have h2 : ((1:ℝ), (2:ℝ)) ∉ (Set.Icc (0:ℝ) 1 ×ˢ L2.carrier)ᶜ := by
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod]
      exact ⟨⟨by norm_num, by norm_num⟩, show (2:ℝ) ∈ Set.Icc (0:ℝ) 2 by norm_num⟩
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
  · rw [int_fq]; norm_num
  · intro s hs
    have hs' : s ∈ Set.Icc (0:ℝ) 2 := hs
    have hm : MeasurableSet {p : ℝ × ℝ | s < p.2} := measurableSet_lt measurable_const measurable_snd
    rw [setInt_fq _ hm, setInt_fq _ hm]
    by_cases h1 : s < 1
    · have m1 : ((1/3:ℝ), (1:ℝ)) ∈ {p : ℝ × ℝ | s < p.2} := h1
      have m2 : ((1:ℝ), (2:ℝ)) ∈ {p : ℝ × ℝ | s < p.2} := show s < 2 by linarith
      rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2, Set.indicator_of_mem m1,
        Set.indicator_of_mem m2]
      simp only [U_ind]
      nlinarith [hs'.1]
    · have m1 : ((1/3:ℝ), (1:ℝ)) ∉ {p : ℝ × ℝ | s < p.2} := h1
      rw [Set.indicator_of_notMem m1, Set.indicator_of_notMem m1]
      by_cases h2 : s < 2
      · have m2 : ((1:ℝ), (2:ℝ)) ∈ {p : ℝ × ℝ | s < p.2} := h2
        rw [Set.indicator_of_mem m2, Set.indicator_of_mem m2]
        simp only [U_ind]
        nlinarith [hs'.1]
      · have m2 : ((1:ℝ), (2:ℝ)) ∉ {p : ℝ × ℝ | s < p.2} := h2
        rw [Set.indicator_of_notMem m2, Set.indicator_of_notMem m2]
  · intro p hp
    rcases fq_supp p hp with rfl | rfl
    · rw [bt_one]
    · rw [bt_top]

lemma fq_val : ∫ p, v.ind p.1 p.2 ∂fq = 3/4 := by
  rw [int_fq]; simp only [V_ind]; norm_num

/-- Every feasible obedient bad news process has principal value at least `1`. -/
lemma obedient_ge (f : Measure (ℝ × ℝ)) (hob : IsObedientBadNews L2 f)
    (hfe : NStarFeasible L2 (1/2) (v.comp id) f) : 1 ≤ ∫ p, v.ind p.1 p.2 ∂f := by
  obtain ⟨⟨hprob, hbox⟩, hmart, -, -⟩ := hfe
  have hsupp : msupp f = f.support := by
    ext p; exact (Measure.mem_support_iff_forall p).symm
  have hae1 : ∀ᵐ p ∂f, p ∈ msupp f := by rw [hsupp]; exact Measure.support_mem_ae
  have hae2 : ∀ᵐ p ∂f, p ∈ Set.Icc (0:ℝ) 1 ×ˢ L2.carrier := by
    rw [ae_iff]; simpa [Set.compl_def] using hbox
  have hcont : Continuous (fun p : ℝ × ℝ => v.ind p.1 p.2) := by
    simp only [V_ind]; fun_prop
  have hiV : Integrable (fun p : ℝ × ℝ => v.ind p.1 p.2) f := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 6 ?_
    filter_upwards [hae2] with p hp
    obtain ⟨⟨h0, h1⟩, hl⟩ := hp
    have hl' : p.2 ∈ Set.Icc (0:ℝ) 2 := hl
    rw [V_ind, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hl'.1, hl'.2, mul_nonneg h0 (sq_nonneg p.2)]
  have hi1 : Integrable (fun p : ℝ × ℝ => p.1) f := by
    refine Integrable.of_bound continuous_fst.aestronglyMeasurable 1 ?_
    filter_upwards [hae2] with p hp
    obtain ⟨⟨h0, h1⟩, _⟩ := hp
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hlow : ∀ᵐ p ∂f, 6 * p.1 - 2 ≤ v.ind p.1 p.2 := by
    filter_upwards [hae1] with p hp
    rcases hob p hp with ⟨h0, hl⟩ | ⟨h1, h2⟩
    · rw [V_ind, h0]; rw [L2_top] at hl; nlinarith [hl.2]
    · rw [V_ind, h1, h2, L2_top]; norm_num
  have hint2 : Integrable (fun p : ℝ × ℝ => 6 * p.1 - 2) f := (hi1.const_mul 6).sub (integrable_const 2)
  have hm := integral_mono_ae hint2 hiV hlow
  have e : ∫ p, (6 * p.1 - 2) ∂f = 6 * (1/2) - 2 := by
    rw [integral_sub (hi1.const_mul 6) (integrable_const 2), integral_const_mul, hmart]; simp
  linarith

theorem not_lemma_11 : ¬ (∀ (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l),
    ∃ f : Measure (ℝ × ℝ), IsObedientBadNews L f ∧ SolvesNStar L μ₀ v (v.comp g) f) := by
  intro h
  obtain ⟨f, hob, hsol⟩ := h L2 (1/2) (by norm_num) v hv id strictMono_id (convexOn_id convex_univ)
    wo_mono wo_rc
  have h1 := obedient_ge f hob hsol.1
  have h2 := hsol.2 fq fq_feasible
  rw [fq_val] at h2
  linarith

end L12Counter

open RobustTechReg in
theorem solution : ¬ (∀ (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l),
    ∃ f : Measure (ℝ × ℝ), IsObedientBadNews L f ∧ SolvesNStar L μ₀ v (v.comp g) f) :=
  L12Counter.not_lemma_11
