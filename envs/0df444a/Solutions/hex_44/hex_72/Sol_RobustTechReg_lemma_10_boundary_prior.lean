-- Prove2me | solution 1 for RobustTechReg.lemma_10_boundary_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:37:48.244311+00:00
-- url     : https://prove2.me/submissions/9da70b4e-50da-4eb0-b3ec-b6953f3f1d01

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace L10

lemma topMem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma le_top' (L : TechSpace) {l : ℝ} (hl : l ∈ L.carrier) : l ≤ L.top :=
  le_csSup L.isCompact.bddAbove hl

lemma bot_le' (L : TechSpace) {l : ℝ} (hl : l ∈ L.carrier) : ((L.bot : L.Lvl) : ℝ) ≤ l :=
  csInf_le L.isCompact.bddBelow hl

lemma bt_nonneg (U : StatePayoff) (L : TechSpace) (l : ℝ) : 0 ≤ beliefThreshold U L l := by
  unfold beliefThreshold
  split_ifs
  · norm_num
  · exact Real.sInf_nonneg fun μ hμ => hμ.1.1

lemma bt_le_one (U : StatePayoff) (L : TechSpace) (l : ℝ) : beliefThreshold U L l ≤ 1 := by
  unfold beliefThreshold
  split_ifs
  · exact le_rfl
  · by_cases hne : {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ l ≤ staticOpt U L μ}.Nonempty
    · obtain ⟨μ, hμ⟩ := hne
      exact (csInf_le ⟨0, fun x hx => hx.1.1⟩ hμ).trans hμ.1.2
    · rw [not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]; norm_num

lemma bt_top (U : StatePayoff) (L : TechSpace) : beliefThreshold U L L.top = 1 := by
  unfold beliefThreshold; rw [if_pos rfl]

/-! ### The support of a measure -/

lemma measure_compl_msupp (f : Measure (ℝ × ℝ)) : f (msupp f)ᶜ = 0 := by
  have hsub : (msupp f)ᶜ ⊆ ⋃ b ∈ {b ∈ TopologicalSpace.countableBasis (ℝ × ℝ) | f b = 0}, b := by
    intro p hp
    simp only [msupp, mem_compl_iff, mem_setOf_eq] at hp
    push_neg at hp
    obtain ⟨U, hU, h0⟩ := hp
    obtain ⟨b, hb, hpb, hbU⟩ :=
      (TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)).mem_nhds_iff.1 hU
    exact mem_biUnion ⟨hb, measure_mono_null hbU (nonpos_iff_eq_zero.1 h0)⟩ hpb
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff ((TopologicalSpace.countable_countableBasis _).mono
    fun b hb => hb.1)).2 fun b hb => hb.2

lemma ae_msupp (f : Measure (ℝ × ℝ)) : ∀ᵐ p ∂f, p ∈ msupp f :=
  ae_iff.2 (measure_compl_msupp f)

lemma msupp_subset {f : Measure (ℝ × ℝ)} {A : Set (ℝ × ℝ)} (hA : IsClosed A) (h : f Aᶜ = 0) :
    msupp f ⊆ A := by
  intro p hp
  by_contra hpA
  have := hp Aᶜ (hA.isOpen_compl.mem_nhds hpA)
  rw [h] at this
  exact lt_irrefl _ this

section Fin

variable {L : TechSpace} [Fintype L.Lvl]

open Classical in
/-- `∑_{l ∈ T} (x_l h(0,l) + y_l h(µ*(l),l))`: the integral of `h` over `{l ∈ T}` against the
direct and extremal distribution with weights `x` at `(0,l)` and `y` at `(µ*(l),l)`. -/
noncomputable def lin (U : StatePayoff) (T : Set ℝ) (h : ℝ × ℝ → ℝ) (x y : L.Lvl → ℝ) : ℝ :=
  ∑ l : L.Lvl, if (l : ℝ) ∈ T then
    (x l * h ((0 : ℝ), (l : ℝ)) + y l * h (beliefThreshold U L l, (l : ℝ))) else 0

lemma continuous_lin (U : StatePayoff) (T : Set ℝ) (h : ℝ × ℝ → ℝ) :
    Continuous fun xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) => lin U T h xy.1 xy.2 := by
  classical
  unfold lin
  refine continuous_finset_sum _ fun l _ => ?_
  by_cases hc : (l : ℝ) ∈ T
  · simp only [hc, if_true]; fun_prop
  · simp only [hc, if_false]; exact continuous_const

/-- The direct and extremal distribution with weights `x` at `(0,l)` and `y` at `(µ*(l),l)`. -/
noncomputable def dsum (U : StatePayoff) (x y : L.Lvl → ℝ) : Measure (ℝ × ℝ) :=
  ∑ l : L.Lvl, (ENNReal.ofReal (x l) • Measure.dirac ((0 : ℝ), (l : ℝ)) +
    ENNReal.ofReal (y l) • Measure.dirac (beliefThreshold U L l, (l : ℝ)))

lemma integral_dsum (U : StatePayoff) {x y : L.Lvl → ℝ} (hx : ∀ l, 0 ≤ x l)
    (hy : ∀ l, 0 ≤ y l) (h : ℝ × ℝ → ℝ) :
    ∫ p, h p ∂(dsum U x y) = ∑ l : L.Lvl, (x l * h ((0 : ℝ), (l : ℝ)) +
      y l * h (beliefThreshold U L l, (l : ℝ))) := by
  unfold dsum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal (hx l), ENNReal.toReal_ofReal (hy l), smul_eq_mul,
      smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro l _
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma setIntegral_dsum (U : StatePayoff) {x y : L.Lvl → ℝ} (hx : ∀ l, 0 ≤ x l)
    (hy : ∀ l, 0 ≤ y l) {T : Set ℝ} (hT : MeasurableSet T) (h : ℝ × ℝ → ℝ) :
    ∫ p in {p : ℝ × ℝ | p.2 ∈ T}, h p ∂(dsum U x y) = lin U T h x y := by
  classical
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ T} := measurable_snd hT
  rw [← integral_indicator hS, integral_dsum U hx hy]
  unfold lin
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hc : (l : ℝ) ∈ T
  · rw [if_pos hc, indicator_of_mem (show ((0 : ℝ), (l : ℝ)) ∈ {p : ℝ × ℝ | p.2 ∈ T} from hc),
      indicator_of_mem (show (beliefThreshold U L l, (l : ℝ)) ∈ {p : ℝ × ℝ | p.2 ∈ T} from hc)]
  · rw [if_neg hc, indicator_of_notMem (show ((0 : ℝ), (l : ℝ)) ∉ {p : ℝ × ℝ | p.2 ∈ T} from hc),
      indicator_of_notMem (show (beliefThreshold U L l, (l : ℝ)) ∉ {p : ℝ × ℝ | p.2 ∈ T} from hc)]
    ring

lemma dsum_apply_null (U : StatePayoff) (x y : L.Lvl → ℝ) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (h0 : ∀ l : L.Lvl, ((0 : ℝ), (l : ℝ)) ∉ A)
    (h1 : ∀ l : L.Lvl, (beliefThreshold U L l, (l : ℝ)) ∉ A) : dsum U x y A = 0 := by
  unfold dsum
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA, indicator_of_notMem (h0 l), indicator_of_notMem (h1 l)]
  simp

lemma dsum_univ (U : StatePayoff) {x y : L.Lvl → ℝ} (hx : ∀ l, 0 ≤ x l) (hy : ∀ l, 0 ≤ y l)
    (hs : ∑ l : L.Lvl, (x l + y l) = 1) : dsum U x y univ = 1 := by
  unfold dsum
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [show (∑ l : L.Lvl, (ENNReal.ofReal (x l) + ENNReal.ofReal (y l))) =
      ∑ l : L.Lvl, ENNReal.ofReal (x l + y l) from
    Finset.sum_congr rfl fun l _ => (ENNReal.ofReal_add (hx l) (hy l)).symm,
    ← ENNReal.ofReal_sum_of_nonneg (fun l _ => add_nonneg (hx l) (hy l)), hs, ENNReal.ofReal_one]

/-! ### From a feasible distribution to weights on direct and extremal points -/

/-- Every distribution concentrated on `[0,1] × L` that satisfies [OC-S] has, on every set
`{l ∈ T}`, the same integrals of belief-affine functions as a direct and extremal distribution. -/
lemma transfer (U : StatePayoff) {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f)
    (hS : ∀ p ∈ msupp f, p.1 ≤ beliefThreshold U L p.2) :
    ∃ x y : L.Lvl → ℝ, (∀ l, 0 ≤ x l) ∧ (∀ l, 0 ≤ y l) ∧
      ∀ (T : Set ℝ), MeasurableSet T → ∀ (h : ℝ × ℝ → ℝ) (A B : ℝ → ℝ),
        (∀ μ l, h (μ, l) = A l * μ + B l) →
        ∫ p in {p : ℝ × ℝ | p.2 ∈ T}, h p ∂f = lin U T h x y := by
  classical
  haveI := hf.1
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ L.carrier with hKdef
  have hK0 : f Kᶜ = 0 := hf.2
  have hKae : ∀ᵐ p ∂f, p ∈ K :=
    (measure_eq_zero_iff_ae_notMem.1 hK0).mono fun p hp => by simpa using hp
  set sl : L.Lvl → Set (ℝ × ℝ) := fun l => Icc (0 : ℝ) 1 ×ˢ {(l : ℝ)} with hsldef
  have hslm : ∀ l, MeasurableSet (sl l) := fun l => measurableSet_Icc.prod (measurableSet_singleton _)
  have hslc : ∀ l, IsCompact (sl l) := fun l => isCompact_Icc.prod isCompact_singleton
  set μs : L.Lvl → ℝ := fun l => beliefThreshold U L l with hμsdef
  set m : L.Lvl → ℝ := fun l => f.real (sl l) with hmdef
  set b : L.Lvl → ℝ := fun l => ∫ p in sl l, p.1 ∂f with hbdef
  have hI1 : ∀ l, IntegrableOn (fun p : ℝ × ℝ => p.1) (sl l) f := fun l =>
    continuous_fst.continuousOn.integrableOn_compact (hslc l)
  have hb0 : ∀ l, 0 ≤ b l := fun l =>
    setIntegral_nonneg (hslm l) fun p hp => hp.1.1
  have hbm : ∀ l, b l ≤ μs l * m l := by
    intro l
    have hc : ∫ p in sl l, μs l ∂f = μs l * m l := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hc]
    refine setIntegral_mono_ae_restrict (hI1 l) (integrableOn_const ?_) ?_
    · exact measure_ne_top _ _
    · have h1 : ∀ᵐ p ∂(f.restrict (sl l)), p ∈ msupp f := ae_restrict_of_ae (ae_msupp f)
      have h2 : ∀ᵐ p ∂(f.restrict (sl l)), p ∈ sl l := ae_restrict_mem (hslm l)
      filter_upwards [h1, h2] with p hp1 hp2
      have := hS p hp1
      have hp2' : p.2 = (l : ℝ) := hp2.2
      rw [hp2'] at this
      exact this
  have hm0 : ∀ l, 0 ≤ m l := fun l => measureReal_nonneg
  set y : L.Lvl → ℝ := fun l => if 0 < μs l then b l / μs l else 0 with hydef
  set x : L.Lvl → ℝ := fun l => m l - y l with hxdef
  have hy0 : ∀ l, 0 ≤ y l := fun l => by
    simp only [hydef]; split_ifs with hp
    · exact div_nonneg (hb0 l) hp.le
    · exact le_rfl
  have hx0 : ∀ l, 0 ≤ x l := fun l => by
    simp only [hxdef, hydef]; split_ifs with hp
    · rw [sub_nonneg, div_le_iff₀ hp, mul_comm]; exact hbm l
    · rw [sub_zero]; exact hm0 l
  have hyb : ∀ l, μs l * y l = b l := fun l => by
    simp only [hydef]; split_ifs with hp
    · field_simp
    · have hμ0 : μs l = 0 := le_antisymm (not_lt.1 hp) (bt_nonneg U L l)
      have := hbm l
      rw [hμ0, zero_mul] at this ⊢
      linarith [hb0 l]
  refine ⟨x, y, hx0, hy0, fun T hT h A B hAB => ?_⟩
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ T} with hSdef
  have hSm : MeasurableSet S := measurable_snd hT
  have hSK : (S ∩ K : Set (ℝ × ℝ)) =ᵐ[f] S := by
    filter_upwards [hKae] with p hp
    exact propext ⟨fun h' => h'.1, fun h' => ⟨h', hp⟩⟩
  have hunion : S ∩ K = ⋃ l ∈ (Finset.univ.filter fun l : L.Lvl => (l : ℝ) ∈ T), sl l := by
    ext p
    simp only [hSdef, hKdef, hsldef, mem_inter_iff, mem_setOf_eq, mem_prod, mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨hT', h1, h2⟩
      exact ⟨⟨p.2, h2⟩, hT', h1, rfl⟩
    · rintro ⟨l, hT', h1, h2⟩
      rw [h2]
      exact ⟨hT', h1, l.2⟩
  have hdisj : Set.Pairwise (↑(Finset.univ.filter fun l : L.Lvl => (l : ℝ) ∈ T))
      (Function.onFun Disjoint sl) := by
    intro l _ l' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨-, hp⟩ ⟨-, hp'⟩
    exact hne (Subtype.ext ((mem_singleton_iff.1 hp).symm.trans (mem_singleton_iff.1 hp')))
  have hslice : ∀ l, ∫ p in sl l, h p ∂f = A l * b l + B l * m l := by
    intro l
    have heq : EqOn h (fun p : ℝ × ℝ => A l * p.1 + B l) (sl l) := by
      rintro ⟨μ, l'⟩ hp
      have hp2 : l' = (l : ℝ) := hp.2
      subst hp2
      exact hAB μ _
    rw [setIntegral_congr_fun (hslm l) heq, integral_add ((hI1 l).const_mul (A l))
      (integrableOn_const (C := B l) (measure_ne_top _ _)), integral_const_mul, setIntegral_const,
      smul_eq_mul, mul_comm (f.real (sl l))]
  have hIh : ∀ l ∈ (Finset.univ.filter fun l : L.Lvl => (l : ℝ) ∈ T), IntegrableOn h (sl l) f := by
    intro l _
    have heq : EqOn (fun p : ℝ × ℝ => A l * p.1 + B l) h (sl l) := by
      rintro ⟨μ, l'⟩ hp
      have hp2 : l' = (l : ℝ) := hp.2
      subst hp2
      exact (hAB μ _).symm
    have hI : IntegrableOn (fun p : ℝ × ℝ => A l * p.1 + B l) (sl l) f :=
      ((hI1 l).const_mul (A l)).add (integrableOn_const (C := B l) (measure_ne_top _ _))
    exact IntegrableOn.congr_fun hI heq (hslm l)
  rw [← setIntegral_congr_set hSK, hunion, integral_biUnion_finset _ (fun l _ => hslm l) hdisj hIh,
    Finset.sum_filter]
  unfold lin
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hc
  · rw [hslice l, hAB, hAB, mul_zero, zero_add, ← hyb l]
    simp only [hxdef]
    ring
  · rfl

/-! ### The finite-dimensional problem -/

/-- The constraints of (N*) on weights of direct and extremal points. -/
def Feas (U : StatePayoff) (μ₀ : ℝ) : Set ((L.Lvl → ℝ) × (L.Lvl → ℝ)) :=
  {xy | (∀ l, 0 ≤ xy.1 l) ∧ (∀ l, 0 ≤ xy.2 l) ∧ lin U univ (fun _ => 1) xy.1 xy.2 = 1 ∧
    lin U univ (fun p => p.1) xy.1 xy.2 = μ₀ ∧
    ∀ s ∈ L.carrier, lin U (Ioi s) (fun p => U.ind p.1 s) xy.1 xy.2 ≤
      lin U (Ioi s) (fun p => U.ind p.1 p.2) xy.1 xy.2}

lemma lin_univ (U : StatePayoff) (h : ℝ × ℝ → ℝ) (x y : L.Lvl → ℝ) :
    lin U univ h x y = ∑ l : L.Lvl, (x l * h ((0 : ℝ), (l : ℝ)) +
      y l * h (beliefThreshold U L l, (l : ℝ))) := by
  classical
  unfold lin
  simp only [mem_univ, if_true]

lemma isClosed_feas (U : StatePayoff) (μ₀ : ℝ) : IsClosed (Feas (L := L) U μ₀) := by
  have h1 : IsClosed {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) | ∀ l, 0 ≤ xy.1 l} :=
    isClosed_le (f := fun _ => (0 : L.Lvl → ℝ)) continuous_const continuous_fst
  have h2 : IsClosed {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) | ∀ l, 0 ≤ xy.2 l} :=
    isClosed_le (f := fun _ => (0 : L.Lvl → ℝ)) continuous_const continuous_snd
  have h3 : IsClosed {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) | lin U univ (fun _ => 1) xy.1 xy.2 = 1} :=
    isClosed_eq (continuous_lin U _ _) continuous_const
  have h4 : IsClosed {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) |
      lin U univ (fun p => p.1) xy.1 xy.2 = μ₀} :=
    isClosed_eq (continuous_lin U _ _) continuous_const
  have h5 : IsClosed {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) | ∀ s ∈ L.carrier,
      lin U (Ioi s) (fun p => U.ind p.1 s) xy.1 xy.2 ≤
        lin U (Ioi s) (fun p => U.ind p.1 p.2) xy.1 xy.2} := by
    have e : {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) | ∀ s ∈ L.carrier,
        lin U (Ioi s) (fun p => U.ind p.1 s) xy.1 xy.2 ≤
          lin U (Ioi s) (fun p => U.ind p.1 p.2) xy.1 xy.2} =
        ⋂ s ∈ L.carrier, {xy : (L.Lvl → ℝ) × (L.Lvl → ℝ) |
          lin U (Ioi s) (fun p => U.ind p.1 s) xy.1 xy.2 ≤
            lin U (Ioi s) (fun p => U.ind p.1 p.2) xy.1 xy.2} := by
      ext xy; simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact isClosed_biInter fun s _ => isClosed_le (continuous_lin U _ _) (continuous_lin U _ _)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

lemma isCompact_feas (U : StatePayoff) (μ₀ : ℝ) : IsCompact (Feas (L := L) U μ₀) := by
  refine (isCompact_univ_pi (fun _ : L.Lvl => isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod
    (isCompact_univ_pi (fun _ : L.Lvl => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.of_isClosed_subset (isClosed_feas U μ₀) ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hs, -⟩
  rw [lin_univ] at hs
  simp only [mul_one] at hs
  have hle : ∀ l, x l + y l ≤ 1 := fun l => by
    rw [← hs]
    exact Finset.single_le_sum (f := fun l => x l + y l)
      (fun l _ => add_nonneg (hx l) (hy l)) (Finset.mem_univ l)
  refine ⟨fun l _ => ⟨hx l, ?_⟩, fun l _ => ⟨hy l, ?_⟩⟩
  · linarith [hle l, hy l]
  · linarith [hle l, hx l]

/-! ### Lemma 10 on a finite technology space -/

theorem lemma_10_fin (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by
  classical
  set U := v.comp g with hUdef
  set topL : L.Lvl := ⟨L.top, topMem L⟩ with htopL
  set botL : L.Lvl := L.bot with hbotL
  -- a feasible point: full information
  set x0 : L.Lvl → ℝ := fun l => if l = botL then 1 - μ₀ else 0 with hx0def
  set y0 : L.Lvl → ℝ := fun l => if l = topL then μ₀ else 0 with hy0def
  have hne : (x0, y0) ∈ Feas (L := L) U μ₀ := by
    refine ⟨fun l => ?_, fun l => ?_, ?_, ?_, fun s hs => ?_⟩
    · simp only [hx0def]; split_ifs
      · linarith [hμ₀.2]
      · exact le_rfl
    · simp only [hy0def]; split_ifs
      · exact hμ₀.1
      · exact le_rfl
    · rw [lin_univ]
      simp only [hx0def, hy0def, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · rw [lin_univ]
      simp only [hx0def, hy0def, mul_zero, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [show ((topL : L.Lvl) : ℝ) = L.top from rfl, bt_top, mul_one]
    · unfold lin
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hc : (l : ℝ) ∈ Ioi s
      · rw [if_pos hc, if_pos hc]
        have hlb : l ≠ botL := by
          intro h'
          have : ((botL : L.Lvl) : ℝ) ≤ s := bot_le' L hs
          rw [← h'] at this
          exact absurd hc (not_lt.2 this)
        simp only [hx0def, hy0def, if_neg hlb, zero_mul, zero_add]
        split_ifs with ht
        · rw [ht, show ((topL : L.Lvl) : ℝ) = L.top from rfl, bt_top]
          simp only [StatePayoff.ind, StatePayoff.comp, Function.comp, one_mul, sub_self, zero_mul,
            add_zero]
          refine mul_le_mul_of_nonneg_left ?_ hμ₀.1
          exact hg.monotone (hv.good_strictMono.monotoneOn (L.nonneg hs) (L.nonneg (topMem L))
            (le_top' L hs))
        · simp
      · rw [if_neg hc, if_neg hc]
  obtain ⟨xy, hxy, hmin⟩ := (isCompact_feas (L := L) U μ₀).exists_isMinOn ⟨_, hne⟩
    (continuous_lin U univ (fun p => v.ind p.1 p.2)).continuousOn
  obtain ⟨hx, hy, hsum, hmart, hocc⟩ := hxy
  set f := dsum U xy.1 xy.2 with hfdef
  -- the atoms
  set Atoms : Set (ℝ × ℝ) := (⋃ l : L.Lvl, {((0 : ℝ), (l : ℝ))}) ∪
    ⋃ l : L.Lvl, {(beliefThreshold U L l, (l : ℝ))} with hAdef
  have hAc : IsClosed Atoms :=
    ((finite_iUnion fun l => finite_singleton _).union
      (finite_iUnion fun l => finite_singleton _)).isClosed
  have hAnull : f Atomsᶜ = 0 :=
    dsum_apply_null U _ _ hAc.measurableSet.compl
      (fun l h' => h' (Or.inl (mem_iUnion.2 ⟨l, rfl⟩)))
      (fun l h' => h' (Or.inr (mem_iUnion.2 ⟨l, rfl⟩)))
  have hsupp : msupp f ⊆ Atoms := msupp_subset hAc hAnull
  have hprob : IsProbabilityMeasure f := by
    constructor
    refine dsum_univ U hx hy ?_
    rw [lin_univ] at hsum; simpa only [mul_one] using hsum
  have hdist : IsBeliefLevelDist L f := by
    refine ⟨hprob, dsum_apply_null U _ _ ((measurableSet_Icc.prod
      L.isCompact.isClosed.measurableSet).compl) (fun l h' => h' ⟨⟨le_rfl, zero_le_one⟩, l.2⟩)
      (fun l h' => h' ⟨⟨bt_nonneg U L l, bt_le_one U L l⟩, l.2⟩)⟩
  have hint : ∀ h : ℝ × ℝ → ℝ, ∫ p, h p ∂f = lin U univ h xy.1 xy.2 := fun h => by
    have := setIntegral_dsum U hx hy MeasurableSet.univ h
    simp only [mem_univ, setOf_true, Measure.restrict_univ] at this
    exact this
  have hOCS : ∀ p ∈ msupp f, p.1 ≤ beliefThreshold U L p.2 := by
    intro p hp
    rcases hsupp hp with h' | h'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      rw [mem_singleton_iff.1 hl]; exact bt_nonneg U L l
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      rw [mem_singleton_iff.1 hl]
  have hfeas : NStarFeasible L μ₀ U f := by
    refine ⟨hdist, (hint _).trans hmart, fun s hs => ?_, hOCS⟩
    have e1 := setIntegral_dsum U hx hy (measurableSet_Ioi (a := s)) (fun p => U.ind p.1 s)
    have e2 := setIntegral_dsum U hx hy (measurableSet_Ioi (a := s)) (fun p => U.ind p.1 p.2)
    simp only [mem_Ioi] at e1 e2
    rw [e1, e2]
    exact hocc s hs
  refine ⟨f, fun p hp => ?_, hfeas, fun f' hf' => ?_⟩
  · rcases hsupp hp with h' | h'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      rw [mem_singleton_iff.1 hl]
      rcases (le_top' L l.2).lt_or_eq with hlt | heq
      · exact Or.inl ⟨hlt, Or.inl rfl⟩
      · exact Or.inr ⟨heq, Or.inl rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      rw [mem_singleton_iff.1 hl]
      rcases (le_top' L l.2).lt_or_eq with hlt | heq
      · exact Or.inl ⟨hlt, Or.inr rfl⟩
      · refine Or.inr ⟨heq, Or.inr ?_⟩
        simp only; rw [heq, bt_top]
  · obtain ⟨hd', hm', hc', hs'⟩ := hf'
    obtain ⟨x', y', hx', hy', htr⟩ := transfer U hd' hs'
    have hwhole : ∀ (h : ℝ × ℝ → ℝ) (A B : ℝ → ℝ), (∀ μ l, h (μ, l) = A l * μ + B l) →
        ∫ p, h p ∂f' = lin U univ h x' y' := fun h A B hAB => by
      have := htr univ MeasurableSet.univ h A B hAB
      simp only [mem_univ, setOf_true, Measure.restrict_univ] at this
      exact this
    have hmem : (x', y') ∈ Feas (L := L) U μ₀ := by
      refine ⟨hx', hy', ?_, ?_, fun s hs => ?_⟩
      · have := hwhole (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun μ l => by ring)
        rw [← this, integral_const, smul_eq_mul, mul_one]
        haveI := hd'.1
        simp
      · rw [← hwhole (fun p => p.1) (fun _ => 1) (fun _ => 0) (fun μ l => by ring)]
        exact hm'
      · have e1 := htr (Ioi s) measurableSet_Ioi (fun p => U.ind p.1 s)
          (fun _ => U.good s - U.bad s) (fun _ => U.bad s)
          (fun μ l => by simp only [StatePayoff.ind]; ring)
        have e2 := htr (Ioi s) measurableSet_Ioi (fun p => U.ind p.1 p.2)
          (fun l => U.good l - U.bad l) (fun l => U.bad l)
          (fun μ l => by simp only [StatePayoff.ind]; ring)
        simp only [mem_Ioi] at e1 e2
        rw [← e1, ← e2]
        exact hc' s hs
    have h1 := hmin hmem
    simp only at h1
    rw [hint, hwhole (fun p => v.ind p.1 p.2) (fun l => v.good l - v.bad l) (fun l => v.bad l)
      (fun μ l => by simp only [StatePayoff.ind]; ring)]
    exact h1

end Fin

end L10

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace L10

/-! ### Boundary priors `µ₀ ∈ {0, 1}` -/

lemma msupp_dirac (q : ℝ × ℝ) : msupp (Measure.dirac q) = {q} := by
  ext p
  simp only [msupp, mem_setOf_eq, mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have := h {q}ᶜ (isOpen_compl_singleton.mem_nhds hne)
    rw [Measure.dirac_apply' _ (measurableSet_singleton q).compl] at this
    simp at this
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos

/-- The compact carrier `[0,1] × L`. -/
def K (L : TechSpace) : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ L.carrier

lemma isCompact_K (L : TechSpace) : IsCompact (K L) := isCompact_Icc.prod L.isCompact

lemma measurableSet_K (L : TechSpace) : MeasurableSet (K L) :=
  (isCompact_K L).isClosed.measurableSet

lemma ae_K {L : TechSpace} {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f) :
    ∀ᵐ p ∂f, p ∈ K L :=
  (measure_eq_zero_iff_ae_notMem.1 hf.2).mono fun p hp => not_not.1 hp

lemma integrable_of_contOn {L : TechSpace} {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f)
    {h : ℝ × ℝ → ℝ} (hc : ContinuousOn h (K L)) : Integrable h f := by
  haveI := hf.1
  obtain ⟨C, hC⟩ := (isCompact_K L).exists_bound_of_continuousOn hc
  have hrest : f.restrict (K L) = f := Measure.restrict_eq_self_of_ae_mem (ae_K hf)
  have hae : AEStronglyMeasurable h f := by
    rw [← hrest]; exact hc.aestronglyMeasurable (measurableSet_K L)
  exact Integrable.of_bound hae C ((ae_K hf).mono fun p hp => hC p hp)

lemma comp_good_contOn (v : StatePayoff) (hv : IsPrincipalPayoff v) (g : ℝ → ℝ)
    (hgc : ConvexOn ℝ Set.univ g) (L : TechSpace) : ContinuousOn (v.comp g).good L.carrier := by
  have hg : Continuous g := continuousOn_univ.1 (hgc.continuousOn isOpen_univ)
  exact hg.comp_continuousOn (hv.good_C1.continuousOn.mono L.nonneg)

lemma comp_bad_contOn (v : StatePayoff) (hv : IsPrincipalPayoff v) (g : ℝ → ℝ)
    (hgc : ConvexOn ℝ Set.univ g) (L : TechSpace) : ContinuousOn (v.comp g).bad L.carrier := by
  have hg : Continuous g := continuousOn_univ.1 (hgc.continuousOn isOpen_univ)
  exact hg.comp_continuousOn (hv.bad_C1.continuousOn.mono L.nonneg)

lemma ind_contOn {w : StatePayoff} {L : TechSpace} (hgd : ContinuousOn w.good L.carrier)
    (hbd : ContinuousOn w.bad L.carrier) : ContinuousOn (fun p : ℝ × ℝ => w.ind p.1 p.2) (K L) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => w.good p.2) (K L) :=
    hgd.comp continuous_snd.continuousOn fun p hp => hp.2
  have h2 : ContinuousOn (fun p : ℝ × ℝ => w.bad p.2) (K L) :=
    hbd.comp continuous_snd.continuousOn fun p hp => hp.2
  unfold StatePayoff.ind
  exact (continuous_fst.continuousOn.mul h1).add
    ((continuous_const.sub continuous_fst).continuousOn.mul h2)

lemma ind_contOn_const {w : StatePayoff} {L : TechSpace} (s : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => w.ind p.1 s) (K L) := by
  unfold StatePayoff.ind
  exact (continuous_fst.mul continuous_const).add
    ((continuous_const.sub continuous_fst).mul continuous_const) |>.continuousOn

lemma integrable_fst {L : TechSpace} {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f) :
    Integrable (fun p : ℝ × ℝ => p.1) f :=
  integrable_of_contOn hf continuous_fst.continuousOn

/-- For a feasible `f` with prior `0`, beliefs vanish almost surely. -/
lemma fst_ae_zero {L : TechSpace} {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f)
    (hm : ∫ p, p.1 ∂f = 0) : ∀ᵐ p ∂f, p.1 = 0 := by
  have hnn : 0 ≤ᵐ[f] fun p : ℝ × ℝ => p.1 := (ae_K hf).mono fun p hp => hp.1.1
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn (integrable_fst hf)).1 hm).mono fun p hp => hp

/-- For a feasible `f` with prior `1`, beliefs equal `1` almost surely. -/
lemma fst_ae_one {L : TechSpace} {f : Measure (ℝ × ℝ)} (hf : IsBeliefLevelDist L f)
    (hm : ∫ p, p.1 ∂f = 1) : ∀ᵐ p ∂f, p.1 = 1 := by
  haveI := hf.1
  have hnn : 0 ≤ᵐ[f] fun p : ℝ × ℝ => 1 - p.1 :=
    (ae_K hf).mono fun p hp => by simp only [Pi.zero_apply]; linarith [hp.1.2]
  have hi : Integrable (fun p : ℝ × ℝ => 1 - p.1) f := (integrable_const _).sub (integrable_fst hf)
  have h0 : ∫ p, (1 - p.1) ∂f = 0 := by
    rw [integral_sub (integrable_const _) (integrable_fst hf), hm, integral_const]; simp
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h0).mono fun p hp => by
    simp only [Pi.zero_apply] at hp; linarith

/-- If a nonnegative integrand is strictly positive a.e. on `S` and its integral over `S` is
nonpositive, then `S` is null. -/
lemma null_of_setIntegral_nonpos {f : Measure (ℝ × ℝ)} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {h : ℝ × ℝ → ℝ} (hi : Integrable h f) (hpos : ∀ᵐ p ∂f, p ∈ S → 0 < h p)
    (hle : ∫ p in S, h p ∂f ≤ 0) : f S = 0 := by
  have hpos' : ∀ᵐ p ∂f.restrict S, 0 < h p := (ae_restrict_iff' hS).2 hpos
  have hnn : 0 ≤ᵐ[f.restrict S] h := hpos'.mono fun p hp => hp.le
  have h0 : h =ᵐ[f.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hi.integrableOn).1
      (le_antisymm hle (integral_nonneg_of_ae hnn))
  have hF : ∀ᵐ p ∂f.restrict S, False :=
    (h0.and hpos').mono fun p ⟨a, b⟩ => by simp only [Pi.zero_apply] at a; linarith
  have : f.restrict S = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF)
  rw [← Measure.restrict_apply_self, this, Measure.coe_zero, Pi.zero_apply]

lemma bot_mem (L : TechSpace) : ((L.bot : L.Lvl) : ℝ) ∈ L.carrier := (L.bot).2

/-- Thresholds below the top are `< 1`: near `µ = 1` every static optimum exceeds `l`. -/
lemma bt_lt_one (v : StatePayoff) (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g)
    (hgc : ConvexOn ℝ Set.univ g) (L : TechSpace) {l : ℝ} (hl : l ∈ L.carrier)
    (hlt : l < L.top) : beliefThreshold (v.comp g) L l < 1 := by
  set U := v.comp g
  set A := U.good
  set B := U.bad
  have hA : StrictMonoOn A (Ici 0) := fun x hx y hy hxy => hg (hv.good_strictMono hx hy hxy)
  have hB : StrictAntiOn B (Ici 0) := fun x hx y hy hxy => hg (hv.bad_strictAnti hx hy hxy)
  have htop := topMem L
  have hbot := bot_mem L
  set b0 : ℝ := ((L.bot : L.Lvl) : ℝ)
  set δ := A L.top - A l
  have hδ : 0 < δ := sub_pos.2 (hA (L.nonneg hl) (L.nonneg htop) hlt)
  set C := B b0 - B L.top
  have hC : 0 ≤ C := sub_nonneg.2 (hB.antitoneOn (L.nonneg hbot) (L.nonneg htop) (le_top' L hbot))
  set μ := (C + δ / 2) / (C + δ)
  have hCd : 0 < C + δ := by linarith
  have hμ1 : μ < 1 := (div_lt_one hCd).2 (by linarith)
  have hμ0 : 0 < μ := div_pos (by linarith) hCd
  have hkey : (1 - μ) * C < μ * δ := by
    have hμe : μ * (C + δ) = C + δ / 2 := div_mul_cancel₀ _ hCd.ne'
    have : μ * C + μ * δ = C + δ / 2 := by rw [← mul_add]; exact hμe
    nlinarith
  -- a maximizer of `U(µ, ·)` on `L`
  have hcont : ContinuousOn (fun l' => U.ind μ l') L.carrier := by
    unfold StatePayoff.ind
    exact (continuousOn_const.mul (comp_good_contOn v hv g hgc L)).add
      (continuousOn_const.mul (comp_bad_contOn v hv g hgc L))
  obtain ⟨l', hl'L, hmax⟩ := L.isCompact.exists_isMaxOn L.nonempty hcont
  have hl'gt : l < l' := by
    by_contra hle
    push_neg at hle
    have h1 : U.ind μ L.top ≤ U.ind μ l' := hmax htop
    have hAl : A l' ≤ A l := hA.monotoneOn (L.nonneg hl'L) (L.nonneg hl) hle
    have hBl : B l' ≤ B b0 := hB.antitoneOn (L.nonneg hbot) (L.nonneg hl'L) (bot_le' L hl'L)
    simp only [StatePayoff.ind] at h1
    have : μ * δ ≤ (1 - μ) * C := by
      have e : μ * (A L.top - A l') ≤ (1 - μ) * (B l' - B L.top) := by nlinarith
      calc μ * δ ≤ μ * (A L.top - A l') := by
            apply mul_le_mul_of_nonneg_left _ hμ0.le; simp only [δ]; linarith
        _ ≤ (1 - μ) * (B l' - B L.top) := e
        _ ≤ (1 - μ) * C := by
            apply mul_le_mul_of_nonneg_left _ (by linarith); simp only [C]; linarith
    linarith
  have hso : l ≤ staticOpt U L μ := by
    unfold staticOpt
    exact hl'gt.le.trans (le_csSup (s := {l | l ∈ L.carrier ∧ ∀ l' ∈ L.carrier, U.ind μ l' ≤ U.ind μ l})
      ⟨L.top, fun x hx => le_top' L hx.1⟩ ⟨hl'L, fun l'' hl'' => hmax hl''⟩)
  unfold beliefThreshold
  rw [if_neg hlt.ne]
  have hmem : μ ∈ {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ l ≤ staticOpt U L μ} := ⟨⟨hμ0.le, hμ1.le⟩, hso⟩
  have hbdd : BddBelow {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ l ≤ staticOpt U L μ} :=
    ⟨0, fun x hx => hx.1.1⟩
  exact (csInf_le hbdd hmem).trans_lt hμ1

/-- **Lemma 10 at a boundary prior.** For `µ₀ ∈ {0,1}` problem (N*) has a direct and extremal
solution: `δ_{(0, min L)}` for `µ₀ = 0` and `δ_{(1, L)}` for `µ₀ = 1`; each is the unique feasible
distribution. -/
theorem lemma_10_boundary (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ = 0 ∨ μ₀ = 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by
  set U := v.comp g
  have htop := topMem L
  have hbot := bot_mem L
  set b0 : ℝ := ((L.bot : L.Lvl) : ℝ)
  have hUg := comp_good_contOn v hv g hgc L
  have hUb := comp_bad_contOn v hv g hgc L
  have hvg : ContinuousOn v.good L.carrier := hv.good_C1.continuousOn.mono L.nonneg
  have hvb : ContinuousOn v.bad L.carrier := hv.bad_C1.continuousOn.mono L.nonneg
  have hdist : ∀ q : ℝ × ℝ, q ∈ K L → IsBeliefLevelDist L (Measure.dirac q) := by
    intro q hq
    refine ⟨inferInstance, ?_⟩
    have hm : MeasurableSet ((Icc (0:ℝ) 1 ×ˢ L.carrier)ᶜ) := (measurableSet_K L).compl
    rw [Measure.dirac_apply' _ hm, indicator_of_notMem (not_not.2 hq)]
  rcases hμ₀ with rfl | rfl
  · -- prior 0: `δ_{(0, min L)}`
    have hq : ((0 : ℝ), b0) ∈ K L := ⟨⟨le_rfl, zero_le_one⟩, hbot⟩
    refine ⟨Measure.dirac ((0 : ℝ), b0), ?_, ⟨hdist _ hq, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rw [msupp_dirac, mem_singleton_iff] at hp
      subst hp
      rcases (le_top' L hbot).lt_or_eq with h | h
      · exact Or.inl ⟨h, Or.inl rfl⟩
      · exact Or.inr ⟨h, Or.inl rfl⟩
    · rw [integral_dirac]
    · intro s hs
      classical
      rw [setIntegral_dirac, setIntegral_dirac, if_neg, if_neg] <;>
        simp only [mem_setOf_eq, not_lt] <;> exact bot_le' L hs
    · intro p hp
      rw [msupp_dirac, mem_singleton_iff] at hp
      subst hp; exact bt_nonneg _ _ _
    · intro f' hf'
      obtain ⟨hd, hm, hoc, -⟩ := hf'
      haveI := hd.1
      have h0 := fst_ae_zero hd hm
      set S : Set (ℝ × ℝ) := {p | b0 < p.2}
      have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
      have hoc0 := hoc b0 hbot
      -- rewrite both sides with `µ = 0`
      have e1 : ∫ p in S, U.ind p.1 b0 ∂f' = ∫ p in S, U.bad b0 ∂f' :=
        setIntegral_congr_ae hS (h0.mono fun p hp _ => by simp [StatePayoff.ind, hp])
      have e2 : ∫ p in S, U.ind p.1 p.2 ∂f' = ∫ p in S, U.bad p.2 ∂f' :=
        setIntegral_congr_ae hS (h0.mono fun p hp _ => by simp [StatePayoff.ind, hp])
      rw [e1, e2] at hoc0
      have hib : Integrable (fun p : ℝ × ℝ => U.bad p.2) f' :=
        integrable_of_contOn hd (hUb.comp continuous_snd.continuousOn fun p hp => hp.2)
      have hS0 : f' S = 0 := by
        refine null_of_setIntegral_nonpos (h := fun p => U.bad b0 - U.bad p.2) hS
          ((integrable_const (U.bad b0)).sub hib) ?_ ?_
        · refine (ae_K hd).mono fun p hp hpS => ?_
          have hBs : StrictAntiOn U.bad (Ici 0) :=
            fun x hx y hy hxy => hg (hv.bad_strictAnti hx hy hxy)
          exact sub_pos.2 (hBs (L.nonneg hbot) (L.nonneg hp.2) hpS)
        · rw [integral_sub (integrable_const _).integrableOn hib.integrableOn]; linarith
      have hae : ∀ᵐ p ∂f', p = ((0 : ℝ), b0) := by
        filter_upwards [h0, ae_K hd, measure_eq_zero_iff_ae_notMem.1 hS0] with p hp1 hpK hpS
        simp only [S, mem_setOf_eq, not_lt] at hpS
        exact Prod.ext hp1 (le_antisymm hpS (bot_le' L hpK.2))
      rw [integral_dirac, integral_congr_ae (g := fun _ => v.ind 0 b0) (hae.mono fun p hp => by rw [hp]),
        integral_const]
      simp
  · -- prior 1: `δ_{(1, L)}`
    have hq : ((1 : ℝ), L.top) ∈ K L := ⟨⟨zero_le_one, le_rfl⟩, htop⟩
    refine ⟨Measure.dirac ((1 : ℝ), L.top), ?_, ⟨hdist _ hq, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rw [msupp_dirac, mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    · rw [integral_dirac]
    · intro s hs
      classical
      rw [setIntegral_dirac, setIntegral_dirac]
      split_ifs with h
      · simp only [StatePayoff.ind, one_mul, sub_self, zero_mul, add_zero]
        have hAs : StrictMonoOn U.good (Ici 0) :=
          fun x hx y hy hxy => hg (hv.good_strictMono hx hy hxy)
        exact hAs.monotoneOn (L.nonneg hs) (L.nonneg htop) (le_top' L hs)
      · exact le_rfl
    · intro p hp
      rw [msupp_dirac, mem_singleton_iff] at hp
      subst hp; simp [bt_top]
    · intro f' hf'
      obtain ⟨hd, hm, -, hos⟩ := hf'
      haveI := hd.1
      have h1 := fst_ae_one hd hm
      have hsub1 : msupp f' ⊆ {p | p.1 = 1} :=
        msupp_subset (isClosed_eq continuous_fst continuous_const)
          (measure_eq_zero_iff_ae_notMem.2 (h1.mono fun p hp => by simpa using hp))
      have hsubK : msupp f' ⊆ K L :=
        msupp_subset (isCompact_K L).isClosed hd.2
      have hae : ∀ᵐ p ∂f', p = ((1 : ℝ), L.top) := by
        filter_upwards [ae_msupp f'] with p hp
        have hp1 : p.1 = 1 := hsub1 hp
        have hpL : p.2 ∈ L.carrier := (hsubK hp).2
        have hle := hos p hp
        rw [hp1] at hle
        refine Prod.ext hp1 ?_
        by_contra hne
        have hlt : p.2 < L.top := lt_of_le_of_ne (le_top' L hpL) hne
        exact absurd hle (not_le.2 (bt_lt_one v hv g hg hgc L hpL hlt))
      rw [integral_dirac, integral_congr_ae (g := fun _ => v.ind 1 L.top) (hae.mono fun p hp => by rw [hp]),
        integral_const]
      simp

end L10

end RobustTechReg

open RobustTechReg in
theorem solution (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ = 0 ∨ μ₀ = 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f :=
  L10.lemma_10_boundary L μ₀ hμ₀ v hv g hg hgc
