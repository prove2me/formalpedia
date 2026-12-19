-- Prove2me | solution 1 for RobustTechReg.theorem3_stop_case_reach_interval_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:49:53.637099+00:00
-- url     : https://prove2.me/submissions/b579a089-27f0-4829-8e7e-cbab96d3ffff

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_a0.hex_ea.Thm_RobustTechReg_debut_ae_measurableSet
import Theorems.hex_58.hex_1c.Thm_RobustTechReg_isRightContinuous_mathlib
import Theorems.hex_fa.hex_33.Thm_RobustTechReg_stopLevel_ae_modification
import Theorems.hex_ce.hex_81.Thm_RobustTechReg_reveal_rightCont
import Theorems.hex_f1.hex_f9.Thm_RobustTechReg_reveal_stop_decomp
import Theorems.hex_ee.hex_92.Thm_RobustTechReg_lt_mem_stopSigma
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Theorems.hex_bc.hex_e8.Thm_RobustTechReg_stopLevel_filter_modification

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}

lemma lvl_le_iff (a b : L.Lvl) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Iff.rfl
lemma lvl_lt_iff (a b : L.Lvl) : a < b ↔ (a : ℝ) < (b : ℝ) := Iff.rfl

lemma bddBelow_carrier (L : TechSpace) : BddBelow L.carrier := L.isCompact.bddBelow
lemma bddAbove_carrier (L : TechSpace) : BddAbove L.carrier := L.isCompact.bddAbove

lemma bot_le' (l : L.Lvl) : L.bot ≤ l := by
  rw [lvl_le_iff]; exact csInf_le (bddBelow_carrier L) l.2

lemma le_top' (l : L.Lvl) : (l : ℝ) ≤ L.top := le_csSup (bddAbove_carrier L) l.2

lemma top_mem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma exists_floor (L : TechSpace) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ ∀ l : L.Lvl, (l : ℝ) ≤ r → l ≤ i) ∨ (∀ l : L.Lvl, r < l) := by
  by_cases h : (L.carrier ∩ Set.Iic r).Nonempty
  · left
    have hc : IsCompact (L.carrier ∩ Set.Iic r) := L.isCompact.inter_right isClosed_Iic
    have hm := hc.sSup_mem h
    refine ⟨⟨_, hm.1⟩, hm.2, fun l hl => ?_⟩
    exact le_csSup hc.bddAbove ⟨l.2, hl⟩
  · right
    intro l
    by_contra hl
    exact h ⟨l, l.2, le_of_not_gt hl⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

lemma stop_real_le (ℓ : Ω → L.Lvl) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓ ω ≤ i}) ∨
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = ∅ := by
  rcases exists_floor L r with ⟨i, hi, hmax⟩ | hnone
  · left
    refine ⟨i, hi, ?_⟩
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hi⟩
  · right
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hnone _

lemma isStopLevel_iff {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} :
    IsStopLevel F ℓ ↔ ∀ i : L.Lvl, MeasurableSet[F i] {ω | ℓ ω ≤ i} := by
  unfold IsStopLevel IsStoppingTime
  simp only [WithTop.coe_le_coe]

lemma measurableSet_stop_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : MeasurableSet[F i] {ω | ℓ ω ≤ i} := isStopLevel_iff.1 hℓ i

lemma measurableSet_stop_real_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) (j : L.Lvl) (hrj : r ≤ j) : MeasurableSet[F j] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]
    exact F.mono (show i ≤ j from (lvl_le_iff _ _).2 (le_trans hi hrj)) _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact @MeasurableSet.empty _ (F j)

lemma measurableSet_stop_real_le' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) : MeasurableSet[m0] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]; exact F.le i _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact MeasurableSet.empty

lemma measurable_val_of_le {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : ∀ r : ℝ, MeasurableSet[m] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r}) :
    Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  letI : MeasurableSpace Ω := m
  exact measurable_of_Iic h

lemma measurable_of_val {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ))) : Measurable[m] ℓ :=
  @Measurable.subtype_mk Ω ℝ m _ _ _ h (fun ω => (ℓ ω).2)

lemma measurable_stop {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable ℓ :=
  measurable_of_val (measurable_val_of_le (measurableSet_stop_real_le' hℓ))

lemma isStopLevel_const (F : Filtration L.Lvl m0) (i : L.Lvl) : IsStopLevel F (fun _ : Ω => i) :=
  isStoppingTime_const F i

lemma isStopLevel_max {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => max (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | max (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∩ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).inter (h₂ i)

lemma isStopLevel_min {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => min (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | min (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∪ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).union (h₂ i)

lemma stopSigma_le (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact (iSup_le F.le) s hs.1

lemma measurableSet_stopSigma_iff_aux {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (hℓ : IsStopLevel F ℓ) (hA : MeasurableSet[stopSigma F ℓ] A) :
    MeasurableSet[⨆ t, F t] A ∧ ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := by
  unfold stopSigma at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact ht
  | empty => exact ⟨@MeasurableSet.empty _ (⨆ t, F t), fun i => by
      simp only [Set.empty_inter]; exact @MeasurableSet.empty _ (F i)⟩
  | compl t _ ih =>
    refine ⟨ih.1.compl, fun i => ?_⟩
    have : tᶜ ∩ {ω | ℓ ω ≤ i} = {ω | ℓ ω ≤ i} \ (t ∩ {ω | ℓ ω ≤ i}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]
    exact (measurableSet_stop_le hℓ i).diff (ih.2 i)
  | iUnion s _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, fun i => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n => (ih n).2 i

lemma measurableSet_stopSigma_of {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (h1 : MeasurableSet[⨆ t, F t] A) (h2 : ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i})) :
    MeasurableSet[stopSigma F ℓ] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩

lemma measurableSet_stopSigma_inter {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A) (i : L.Lvl) :
    MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := (measurableSet_stopSigma_iff_aux hℓ hA).2 i

lemma le_iSup_F (F : Filtration L.Lvl m0) (i : L.Lvl) {A : Set Ω} (hA : MeasurableSet[F i] A) :
    MeasurableSet[⨆ t, F t] A := le_iSup (fun t => F t) i A hA

lemma measurable_stopSigma_val {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  refine measurable_val_of_le fun r => measurableSet_stopSigma_of ?_ fun i => ?_
  · rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
    · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hℓ j)
    · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} ∩ {ω | ℓ ω ≤ i} = {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, lvl_le_iff]
    rw [this]
    exact measurableSet_stop_real_le hℓ _ i (min_le_right _ _)

lemma measurable_stopSigma {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] ℓ := measurable_of_val (measurable_stopSigma_val hℓ)

lemma compactSpace (L : TechSpace) : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact

lemma exists_bound (f : L.Lvl → ℝ) (hf : Continuous f) : ∃ C, ∀ l, |f l| ≤ C := by
  haveI := compactSpace L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun l => by simpa [Real.norm_eq_abs] using hC l (Set.mem_univ l)⟩

def ContW (L : TechSpace) (w : StatePayoff) : Prop :=
  Continuous (fun l : L.Lvl => w.good l) ∧ Continuous (fun l : L.Lvl => w.bad l)

lemma contW_of_principal (L : TechSpace) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ContW L v := by
  constructor
  · have h := hv.good_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)
  · have h := hv.bad_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)

lemma contW_comp (L : TechSpace) {v : StatePayoff} (hv : ContW L v) {g : ℝ → ℝ}
    (hg : Continuous g) : ContW L (v.comp g) :=
  ⟨hg.comp hv.1, hg.comp hv.2⟩

lemma continuous_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have := hg.continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma contW_of_prefs (L : TechSpace) {v u : StatePayoff} (hv : IsPrincipalPayoff v)
    (hu : u ∈ AgentPrefs v) : ContW L u := by
  obtain ⟨g, _, hgc, rfl⟩ := hu
  exact contW_comp L (contW_of_principal L hv) (continuous_of_convex hgc)

noncomputable def rv (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => w.ind (M.θ ω) (ℓ ω)

noncomputable def J (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : ℝ := ∫ ω, rv M w ℓ ω ∂M.P

lemma θ_abs_le (M : Model Ω) (ω : Ω) : |M.θ ω| ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_nonneg (M : Model Ω) (ω : Ω) : 0 ≤ M.θ ω := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_le_one (M : Model Ω) (ω : Ω) : M.θ ω ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma ind_eq (w : StatePayoff) (μ l : ℝ) : w.ind μ l = w.bad l + μ * (w.good l - w.bad l) := by
  unfold StatePayoff.ind; ring

lemma measurable_comp_lvl {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl} (hℓ : Measurable[m] ℓ)
    {f : L.Lvl → ℝ} (hf : Continuous f) : Measurable[m] (fun ω => f (ℓ ω)) :=
  hf.measurable.comp hℓ

lemma abs_ind_le (w : StatePayoff) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (l : ℝ) {Ca Cb : ℝ}
    (ha : |w.good l| ≤ Ca) (hb : |w.bad l| ≤ Cb) : |w.ind μ l| ≤ Ca + Cb := by
  unfold StatePayoff.ind
  have e1 : |μ * w.good l| ≤ |w.good l| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have e2 : |(1 - μ) * w.bad l| ≤ |w.bad l| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - μ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith [abs_add_le (μ * w.good l) ((1 - μ) * w.bad l)]

lemma measurable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Measurable (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  exact (M.θ_meas.mul ha).add ((measurable_const.sub M.θ_meas).mul hb)

lemma rv_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ (ℓ : Ω → L.Lvl) ω, |rv M w ℓ ω| ≤ C := by
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  exact ⟨Ca + Cb, fun ℓ ω => abs_ind_le w (θ_nonneg M ω) (θ_le_one M ω) _ (hCa _) (hCb _)⟩

lemma integrable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Integrable (rv M w ℓ) M.P := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  exact Integrable.of_bound (measurable_rv M hw hℓ).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ℓ ω)

lemma payVal_eq (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {w : StatePayoff} (hw : ContW L w) : payVal M F w ℓ = J M w ℓ := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h.symm)
  have e1 : payVal M F w ℓ = ∫ ω, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold payVal belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdc, integral_add hb hdθ, key]

lemma eExp_congr_ae (P : Measure Ω) {X Y : Ω → EReal} (h : X =ᵐ[P] Y) : eExp P X = eExp P Y := by
  unfold eExp
  have h1 : ∫⁻ ω, (-X ω).toENNReal ∂P = ∫⁻ ω, (-Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (X ω).toENNReal ∂P = ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [h1, h2]

lemma eExp_coe (P : Measure Ω) {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => ((f ω : ℝ) : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  unfold eExp
  have hneg : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hpos : ∀ ω, (((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (f ω) := fun ω =>
    EReal.real_coe_toENNReal _
  simp_rw [hneg, hpos]
  have h1 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := hf.lintegral_lt_top.ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

lemma eExp_eq_bot (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ ω ∈ B, X ω = ⊥) : eExp P X = ⊥ := by
  unfold eExp
  have : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * P B := (ENNReal.top_mul hpos).symm
      _ = ∫⁻ ω, B.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P := (lintegral_indicator_const hB _).symm
      _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, hX ω hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  rw [if_pos this]

variable {M : Model Ω}

lemma integrable_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) :
    Integrable (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := (measurable_stopSigma hℓ).mono hm le_rfl
  have ham : Measurable (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    hbm.aestronglyMeasurable Cb (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω) M.P :=
    integrable_condExp.bdd_mul (ham.sub hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _)))
  have : (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) =
      fun ω => w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω := by
    ext ω; rw [ind_eq]; ring
  rw [this]; exact hb.add hdc

lemma sandbox_apply (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) :
    sandbox ℓbar s ω = if s ≤ ℓbar ω then 0 else ⊤ := rfl

open Classical in

lemma agentObj_sandbox {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {ℓbar : Ω → L.Lvl} (hℓbar : Measurable ℓbar) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    agentObj S F u (sandbox ℓbar) ℓ =
      if ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω then ((J M u ℓ : ℝ) : EReal) else ⊥ := by
  unfold agentObj
  split_ifs with h
  · rw [eExp_congr_ae M.P (Y := fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal))]
    · rw [eExp_coe M.P (integrable_ind_belief M hℓ hu), ← payVal, payVal_eq M hℓ hu]
    · filter_upwards [h] with ω hω
      rw [sandbox_apply, if_pos hω, sub_zero]
  · have hB : MeasurableSet {ω | ℓbar ω < ℓ ω} :=
      measurableSet_lt hℓbar (measurable_stop hℓ)
    refine eExp_eq_bot M.P hB ?_ fun ω hω => ?_
    · intro h0
      apply h
      have : ∀ᵐ ω ∂M.P, ω ∉ {ω | ℓbar ω < ℓ ω} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with ω hω
      simpa [not_lt] using hω
    · rw [sandbox_apply, if_neg (not_le.mpr hω)]
      simp

lemma bddAbove_range_lvl (f : ℕ → L.Lvl) : BddAbove (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddAbove_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma bddBelow_range_lvl (f : ℕ → L.Lvl) : BddBelow (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddBelow_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma iSup_mem_L (f : ℕ → L.Lvl) : (⨆ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csSup_mem_closure (Set.range_nonempty _) (bddAbove_range_lvl f))

lemma iInf_mem_L (f : ℕ → L.Lvl) : (⨅ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csInf_mem_closure (Set.range_nonempty _) (bddBelow_range_lvl f))

noncomputable def lsup (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨆ n, ((ℓs n ω : L.Lvl) : ℝ), iSup_mem_L (fun n => ℓs n ω)⟩

noncomputable def linf (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨅ n, ((ℓs n ω : L.Lvl) : ℝ), iInf_mem_L (fun n => ℓs n ω)⟩

lemma lsup_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((lsup ℓs ω : L.Lvl) : ℝ) = ⨆ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma linf_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((linf ℓs ω : L.Lvl) : ℝ) = ⨅ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma le_lsup (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : ℓs n ω ≤ lsup ℓs ω := by
  rw [lvl_le_iff, lsup_val]
  exact le_ciSup (bddAbove_range_lvl (fun n => ℓs n ω)) n

lemma linf_le (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : linf ℓs ω ≤ ℓs n ω := by
  rw [lvl_le_iff, linf_val]
  exact ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n

lemma isStopLevel_lsup {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (lsup ℓs) := by
  rw [isStopLevel_iff]
  intro i
  have : {ω | lsup ℓs ω ≤ i} = ⋂ n, {ω | ℓs n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, lvl_le_iff, lsup_val]
    exact ciSup_le_iff (bddAbove_range_lvl (fun n => ℓs n ω))
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_stop_le (h n) i

lemma isStopLevel_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (linf ℓs) := by
  rw [isStopLevel_iff]
  intro t
  refine hrc t _ ?_
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hset : {ω | linf ℓs ω ≤ t} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, lvl_le_iff, linf_val]
    constructor
    · intro hω k
      have hpos : (0 : ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt hω (lt_add_of_pos_right _ hpos))
      exact ⟨n, hn.le⟩
    · intro hω
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨n, hn⟩ := hω k
      have h1 : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      have h2 := ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_
  set r : ℝ := (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ) with hr
  have htr : (t : ℝ) ≤ r := by
    have : (0:ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
    linarith
  have hrε : r < (t : ℝ) + ε := by
    rw [hr]
    have : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith
  rcases exists_floor L r with ⟨i, hir, hmax⟩ | hnone
  · have heq : {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓs n ω ≤ i} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hir⟩
    rw [heq]
    have hti : t ≤ i := hmax t htr
    exact le_iSup₂ (f := fun l' (_ : t ≤ l' ∧ (l' : ℝ) < (t : ℝ) + ε) => F l') i
      ⟨hti, lt_of_le_of_lt hir hrε⟩ _ (measurableSet_stop_le (h n) i)
  · exact absurd (hnone t) (not_lt.mpr htr)

lemma J_tendsto (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓs : ℕ → Ω → L.Lvl}
    {ℓ : Ω → L.Lvl} (hmeas : ∀ n, Measurable (ℓs n))
    (hlim : ∀ ω, Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (ℓ ω : ℝ))) :
    Tendsto (fun n => J M w (ℓs n)) atTop (𝓝 (J M w ℓ)) := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  unfold J
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_rv M hw (hmeas n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ ω) (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun n => ℓs n ω) atTop (𝓝 (ℓ ω)) := tendsto_subtype_rng.mpr (hlim ω)
  unfold rv StatePayoff.ind
  have ha := (hw.1.tendsto (ℓ ω)).comp h1
  have hb := (hw.2.tendsto (ℓ ω)).comp h1
  exact (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)

lemma tendsto_lsup_of_monotone {ℓs : ℕ → Ω → L.Lvl} (hmono : ∀ ω, Monotone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (lsup ℓs ω : ℝ)) := by
  rw [lsup_val]
  exact tendsto_atTop_ciSup (fun a b hab => (hmono ω hab)) (bddAbove_range_lvl _)

lemma tendsto_linf_of_antitone {ℓs : ℕ → Ω → L.Lvl} (hanti : ∀ ω, Antitone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (linf ℓs ω : ℝ)) := by
  rw [linf_val]
  exact tendsto_atTop_ciInf (fun a b hab => (hanti ω hab)) (bddBelow_range_lvl _)

def Feas (M : Model Ω) (F : Filtration L.Lvl m0) (τ ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F ℓ ∧ ∀ᵐ ω ∂M.P, ℓ ω ≤ τ ω

lemma feas_max {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => max (a ω) (b ω)) :=
  ⟨isStopLevel_max ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact max_le h1 h2⟩

lemma feas_min {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => min (a ω) (b ω)) :=
  ⟨isStopLevel_min ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact le_trans (min_le_left _ _) h1⟩

lemma feas_lsup {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (lsup ℓs) := by
  refine ⟨isStopLevel_lsup fun n => (h n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, ℓs n ω ≤ τ ω := ae_all_iff.mpr fun n => (h n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, lsup_val]
  exact ciSup_le fun n => hω n

lemma feas_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (linf ℓs) := by
  refine ⟨isStopLevel_linf hrc fun n => (h n).1, ?_⟩
  filter_upwards [(h 0).2] with ω hω
  exact le_trans (linf_le ℓs 0 ω) hω

lemma rv_max_min (M : Model Ω) (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  unfold rv
  rcases le_total (a ω) (b ω) with h | h
  · simp only [max_eq_right h, min_eq_left h]; ring
  · simp only [max_eq_left h, min_eq_right h]

lemma J_max_min (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {a b : Ω → L.Lvl}
    (ha : Measurable a) (hb : Measurable b) :
    J M w (fun ω => max (a ω) (b ω)) + J M w (fun ω => min (a ω) (b ω)) = J M w a + J M w b := by
  unfold J
  rw [← integral_add (integrable_rv M hw (ha.max hb)) (integrable_rv M hw (ha.min hb)),
    ← integral_add (integrable_rv M hw ha) (integrable_rv M hw hb)]
  congr 1; ext ω; exact rv_max_min M w a b ω

lemma J_le_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ ℓ : Ω → L.Lvl, Measurable ℓ → J M w ℓ ≤ C := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  refine ⟨C, fun ℓ hℓ => ?_⟩
  unfold J
  calc ∫ ω, rv M w ℓ ω ∂M.P ≤ ∫ _ω, C ∂M.P :=
        integral_mono (integrable_rv M hw hℓ) (integrable_const C) fun ω => (abs_le.mp (hC ℓ ω)).2
    _ = C := by simp

noncomputable def rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmax_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmax ℓs m (n + 1) ω = max (rmax ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmax_mono (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Monotone fun n => rmax ℓs m n ω :=
  monotone_nat_of_le_succ fun n => by rw [rmax_succ]; exact le_max_left _ _

lemma le_rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → ℓs (m + k) ω ≤ rmax ℓs m n ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmax_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (ih k (Nat.lt_succ_iff.mp h)) (le_max_left _ _)
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact le_max_right _ _

lemma rmax_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → ℓs (m + k) ω ≤ x) → rmax ℓs m n ω ≤ x := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmax_succ]
    exact max_le (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmax_feas {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) (m : ℕ) : ∀ n, Feas M F τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact feas_max ih (h _)

theorem exists_opt (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ℓ, Feas M F τ ℓ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, Feas M F τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : Feas M F τ (fun _ => L.bot) :=
    ⟨isStopLevel_const F L.bot, ae_of_all _ fun ω => bot_le' _⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, Feas M F τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, Feas M F τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  have hmax : ∀ a b, Feas M F τ a → Feas M F τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feas_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feas hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, Feas M F τ (σ m) := fun m => feas_lsup (rmax_feas hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feas hℓsF m n))
      (tendsto_lsup_of_monotone (rmax_mono ℓs m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax ℓs (m+1)) ω ≤ lsup (rmax ℓs m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le ℓs (m+1) ω (lsup (rmax ℓs m) ω) n fun k _ => ?_)
    have h1 := le_rmax ℓs m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  refine ⟨linf σ, feas_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ

lemma integrable_val (M : Model Ω) {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    Integrable (fun ω => ((ℓ ω : L.Lvl) : ℝ)) M.P := by
  haveI := M.isProb
  refine Integrable.of_bound (measurable_subtype_coe.comp hℓ).aestronglyMeasurable
    (|L.top| + |((L.bot : L.Lvl) : ℝ)|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := bot_le' (ℓ ω)
  have h2 := le_top' (ℓ ω)
  rw [lvl_le_iff] at h1
  constructor
  · linarith [neg_abs_le ((L.bot : L.Lvl) : ℝ), abs_nonneg L.top]
  · linarith [le_abs_self L.top, abs_nonneg ((L.bot : L.Lvl) : ℝ)]

theorem exists_largest (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ρ, (Feas M F τ ρ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (Feas M F τ ℓ' ∧ ∀ ℓ'', Feas M F τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_opt M hrc (τ := τ) hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => Feas M F τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feas_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feas_min ha.1 hb.1)
    linarith [ha.2, hb.2]
  let E : (Ω → L.Lvl) → ℝ := fun ℓ => ∫ ω, ((ℓ ω : L.Lvl) : ℝ) ∂M.P
  have hEle : ∀ ℓ : Ω → L.Lvl, Measurable ℓ → E ℓ ≤ L.top := by
    intro ℓ hℓ
    calc E ℓ ≤ ∫ _ω, L.top ∂M.P :=
          integral_mono (integrable_val M hℓ) (integrable_const _) fun ω => le_top' (ℓ ω)
      _ = L.top := by simp
  have hEmono : ∀ a b : Ω → L.Lvl, Measurable a → Measurable b → (∀ ω, a ω ≤ b ω) → E a ≤ E b :=
    fun a b ha hb hab => integral_mono (integrable_val M ha) (integrable_val M hb) fun ω => hab ω
  set Es : Set ℝ := {x | ∃ ℓ, Opt ℓ ∧ E ℓ = x} with hEs
  have hEne : Es.Nonempty := ⟨_, ℓ0, ⟨hℓ0F, le_rfl⟩, rfl⟩
  have hEbdd : BddAbove Es := ⟨L.top, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hEle ℓ (hmeas hℓ.1)⟩
  set s := sSup Es with hs
  have happ : ∀ n : ℕ, ∃ ℓ, Opt ℓ ∧ s - 1 / ((n : ℝ) + 1) < E ℓ := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hEne (show s - 1 / ((n:ℝ) + 1) < s by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ρs hρsO hρsE using happ
  have hRO : ∀ n, Opt (rmax ρs 0 n) := by
    intro n
    induction n with
    | zero => exact hρsO 0
    | succ n ih => exact hOptmax _ _ ih (hρsO _)
  have hρF : Feas M F τ (lsup (rmax ρs 0)) := feas_lsup fun n => (hRO n).1
  have hρJ : V ≤ J M w (lsup (rmax ρs 0)) :=
    ge_of_tendsto (J_tendsto M hw (fun n => hmeas (hRO n).1) (tendsto_lsup_of_monotone (rmax_mono ρs 0)))
      (Eventually.of_forall fun n => (hRO n).2)
  have hρE : s ≤ E (lsup (rmax ρs 0)) := by
    have hlim : Tendsto (fun n : ℕ => E (lsup (rmax ρs 0)) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (E (lsup (rmax ρs 0)))) := by
      have := (tendsto_const_nhds (x := E (lsup (rmax ρs 0)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 : E (ρs n) ≤ E (rmax ρs 0 n) := hEmono _ _ (hmeas (hρsO n).1) (hmeas (hRO n).1)
      fun ω => by have := le_rmax ρs 0 ω n n le_rfl; rwa [Nat.zero_add] at this
    have h2 : E (rmax ρs 0 n) ≤ E (lsup (rmax ρs 0)) := hEmono _ _ (hmeas (hRO n).1)
      (hmeas hρF) fun ω => le_lsup _ n ω
    have h3 := hρsE n
    linarith
  refine ⟨lsup (rmax ρs 0), ⟨hρF, fun ℓ' hℓ' => le_trans (hℓ0 ℓ' hℓ') hρJ⟩, ?_⟩
  rintro ℓ' ⟨hF', hopt'⟩
  set ρ := lsup (rmax ρs 0) with hρ
  have hO' : Opt ℓ' := ⟨hF', hopt' ℓ0 hℓ0F⟩
  have hOm : Opt (fun ω => max (ℓ' ω) (ρ ω)) := hOptmax _ _ hO' ⟨hρF, hρJ⟩
  have hEm : E (fun ω => max (ℓ' ω) (ρ ω)) ≤ E ρ := le_trans (le_csSup hEbdd ⟨_, hOm, rfl⟩) hρE
  have hmm : Measurable (fun ω => max (ℓ' ω) (ρ ω)) := (hmeas hF').max (hmeas hρF)
  have hnn : 0 ≤ᵐ[M.P] fun ω => ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ) :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((lvl_le_iff _ _).1 (le_max_right _ _))
  have hint := (integrable_val M hmm).sub (integrable_val M (hmeas hρF))
  have hzero : ∫ ω, (((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ)) ∂M.P = 0 := by
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))]
    have := integral_nonneg_of_ae hnn
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))] at this
    exact le_antisymm (by linarith) this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω
  have : ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) = ((ρ ω : L.Lvl) : ℝ) := by
    simpa [sub_eq_zero] using hω
  have h2 : max (ℓ' ω) (ρ ω) = ρ ω := Subtype.ext this
  rw [← h2]; exact le_max_left _ _

lemma ereal_coe_le_bot {x : ℝ} : ¬ ((x : EReal) ≤ ⊥) := by
  intro h; exact EReal.coe_ne_bot x (le_bot_iff.mp h)

lemma measurableSet_lt_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | ℓ ω < l} := by
  have : {ω | ℓ ω < l} = ⋃ n : ℕ, {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ (l : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lvl_lt_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_stop_real_le hℓ _ l (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

lemma measurableSet_ge_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | l ≤ ℓ ω} := by
  have : {ω | l ≤ ℓ ω} = {ω | ℓ ω < l}ᶜ := by ext ω; simp [not_lt]
  rw [this]; exact (measurableSet_lt_lvl hℓ l).compl

lemma sandbox_adapted {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel F ℓbar)
    (l : L.Lvl) : Measurable[F l] (sandbox ℓbar l) := by
  classical
  unfold sandbox
  exact Measurable.ite (measurableSet_ge_lvl hℓbar l) measurable_const measurable_const

lemma sandbox_lsc (ℓbar : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => sandbox ℓbar l ω) := by
  intro x y hy
  show ∀ᶠ x' in 𝓝 x, y < sandbox ℓbar x' ω
  change y < sandbox ℓbar x ω at hy
  by_cases hx : x ≤ ℓbar ω
  · rw [sandbox_apply, if_pos hx] at hy
    refine Eventually.of_forall fun x' => ?_
    by_cases h : x' ≤ ℓbar ω
    · simp only [sandbox_apply, if_pos h]; exact hy
    · simp only [sandbox_apply, if_neg h]; exact lt_of_lt_of_le hy le_top
  · rw [sandbox_apply, if_neg hx] at hy
    have : ∀ᶠ x' in 𝓝 x, ℓbar ω < x' := eventually_gt_nhds (not_le.mp hx)
    filter_upwards [this] with x' hx'
    simp only [sandbox_apply, if_neg (not_le.mpr hx')]; exact hy

lemma sandbox_toReal (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) : (sandbox ℓbar s ω).toReal = 0 := by
  rw [sandbox_apply]; split_ifs <;> simp

lemma sandbox_progressive {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel F ℓbar) : IsStronglyProgressive F (sandbox ℓbar) := by
  classical
  intro i

  have hpre : ∀ r : ℝ, MeasurableSet[F i]
      ((fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) := by
    intro r
    by_cases hr : (i : ℝ) ≤ r
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (min_le_right _ _) hr
      rw [this]; exact @MeasurableSet.univ _ (F i)
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
          {ω | ((ℓbar ω : L.Lvl) : ℝ) ≤ r} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, min_le_iff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h hr
        · exact Or.inl
      rw [this]
      exact measurableSet_stop_real_le hℓbar r i (le_of_lt (not_le.mp hr))
  have hmin : Measurable[F i] (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) := by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic hpre
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => ((p.1 : L.Lvl) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).comp (@measurable_fst _ _ _ (F i))
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)) :=
    hmin.comp (@measurable_snd _ _ Subtype.instMeasurableSpace (F i))
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (F i)]
      {p : Set.Iic i × Ω | ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)} :=
    @measurableSet_le _ _ _ _ _ (Subtype.instMeasurableSpace.prod (F i)) _ _ _ _ _ hfst hsnd
  have heq : (fun p : Set.Iic i × Ω => sandbox ℓbar p.1 p.2) = fun p =>
      if ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ) then (0 : EReal) else ⊤ := by
    ext p
    rw [sandbox_apply]
    have hp : ((p.1 : L.Lvl) : ℝ) ≤ (i : ℝ) := p.1.2
    congr 1
    simp only [lvl_le_iff, le_min_iff, hp, and_true]
  rw [heq]
  exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable

lemma sandbox_wellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    WellPosed S (sandbox ℓbar) := by
  intro F u hu
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largest M F.rc (τ := ℓbar) huW
  refine ⟨ρ, ⟨hρF.1, fun ℓ' h' => ?_⟩, fun ℓ' h' => ?_⟩
  · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2]
    split_ifs with hc
    · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨h', hc⟩)
    · exact bot_le
  · obtain ⟨hs, hopt⟩ := h'
    have h1 := hopt ρ hρF.1
    rw [agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2, agentObj_sandbox F huW hτm hs] at h1
    split_ifs at h1 with hc
    · exact hρlarg ℓ' ⟨⟨hs, hc⟩, fun ℓ'' h'' =>
        le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
    · exact absurd h1 ereal_coe_le_bot

theorem sandbox_inPhi_v2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    InPhi_v2 S (sandbox ℓbar) := by
  refine ⟨⟨sandbox_adapted hℓbar, sandbox_lsc ℓbar, ?_⟩, sandbox_progressive hℓbar,
    sandbox_wellPosed hℓbar⟩
  have : (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (sandbox ℓbar (ℓ.1 ω) ω).toReal)
      = fun _ => fun _ => (0 : ℝ) := by
    funext ℓ ω; exact sandbox_toReal _ _ _
  rw [this]
  haveI := M.isProb
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const 0)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

instance : TopologicalSpace.PseudoMetrizableSpace EReal :=
  haveI := TopologicalSpace.metrizableSpace_of_t3_secondCountable EReal
  inferInstance

lemma phi_stop_measurable {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) (F : Learning S) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F.F ℓ) : Measurable (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[m0, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ (measurable_id'' (S.G.le topL))
    exact (measurable_stop hℓ).subtype_mk
  exact h.comp hg

lemma eExp_eq_coe_of_ae (P : Measure Ω) {X : Ω → EReal} {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) : eExp P X = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [eExp_congr_ae P h]; exact eExp_coe P hf

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in
lemma isStopLevel_piece {F : Filtration L.Lvl m0} {ℓ s : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (hs : IsStopLevel F s) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A)
    (hAs : ∀ ω ∈ A, ℓ ω ≤ s ω) :
    IsStopLevel F (fun ω => if ω ∈ A then s ω else ℓ ω) := by
  classical
  rw [isStopLevel_iff]
  intro i
  have hAi := measurableSet_stopSigma_inter hℓ hA i
  have e : {ω | (if ω ∈ A then s ω else ℓ ω) ≤ i} =
      ((A ∩ {ω | ℓ ω ≤ i}) ∩ {ω | s ω ≤ i}) ∪ ({ω | ℓ ω ≤ i} \ (A ∩ {ω | ℓ ω ≤ i})) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp only [hω, if_true, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
        true_and, not_and]
      constructor
      · intro h; exact Or.inl ⟨le_trans (hAs ω hω) h, h⟩
      · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
        · exact h
        · exact absurd h1 h2
    · simp [hω]
  rw [e]
  exact (hAi.inter (measurableSet_stop_le hs i)).union ((measurableSet_stop_le hℓ i).diff hAi)

lemma pos_good {S : Setting M L} (hprior : 0 < M.prior) {A : Set Ω}
    (hA : MeasurableSet[Filtration.top' S.G] A) (hpos : M.P A ≠ 0) :
    M.P (A ∩ {ω | M.θ ω = 1}) ≠ 0 := by
  haveI := M.isProb
  have hAm : MeasurableSet A := Filtration.top'_le S.G A hA
  have h1m : MeasurableSet {ω | M.θ ω = 1} := M.θ_meas (measurableSet_singleton 1)
  have h0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hsplit : A ⊆ (A ∩ {ω | M.θ ω = 1}) ∪ (A ∩ {ω | M.θ ω = 0}) := by
    intro ω hω
    rcases M.θ_binary ω with h | h
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl ⟨hω, h⟩
  intro h1
  apply hpos
  refine le_antisymm (le_trans (measure_mono hsplit) (le_trans (measure_union_le _ _) ?_)) bot_le
  rw [h1, zero_add]

  by_cases hp1 : M.prior < 1
  · obtain ⟨h01, _⟩ := S.absCont hprior hp1
    have hz1 : (M.stateLaw 1).trim (Filtration.top'_le S.G) A = 0 := by
      rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 1))]
      have : M.θ ⁻¹' {1} ∩ A = A ∩ {ω | M.θ ω = 1} := by
        ext ω; simp [and_comm]
      rw [this, h1, mul_zero]
    have hz0 := h01 hz1
    rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 0))]
      at hz0
    have hne : (M.P (M.θ ⁻¹' {0}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    have : M.θ ⁻¹' {0} ∩ A = A ∩ {ω | M.θ ω = 0} := by
      ext ω; simp [and_comm]
    rw [this] at hz0
    exact le_of_eq ((mul_eq_zero.1 hz0).resolve_left hne)
  · 
    have hp : M.prior = 1 := le_antisymm
      (by
        unfold Model.prior
        calc ∫ ω, M.θ ω ∂M.P ≤ ∫ _ω, (1:ℝ) ∂M.P :=
              integral_mono_of_nonneg (ae_of_all _ fun ω => θ_nonneg M ω) (integrable_const _)
                (ae_of_all _ fun ω => θ_le_one M ω)
          _ = 1 := by simp)
      (not_lt.1 hp1)
    have hint : Integrable M.θ M.P :=
      Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
    have h0 : ∫ ω, (1 - M.θ ω) ∂M.P = 0 := by
      rw [integral_sub (integrable_const _) hint]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      unfold Model.prior at hp; rw [hp]; ring
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun ω => 1 - M.θ ω) (fun ω => by
      have := θ_le_one M ω; simp only [Pi.zero_apply]; linarith)
      ((integrable_const _).sub hint)).1 h0
    have : M.P {ω | M.θ ω = 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω h
      change 1 - M.θ ω = 0 at hω
      change M.θ ω = 0 at h
      rw [h] at hω; norm_num at hω
    exact le_trans (measure_mono Set.inter_subset_right) this.le

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma measurable_stop_G {S : Setting M L} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  by_cases hr : r ≤ L.top
  · exact measurableSet_stop_real_le hℓ r ⟨L.top, top_mem L⟩ hr
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = Set.univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact (le_top' _).trans (le_of_not_ge hr)
    rw [this]; exact @MeasurableSet.univ _ (S.G ⟨L.top, top_mem L⟩)

lemma phi_stop_meas_G {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[S.G topL, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ (@measurable_id Ω (S.G topL))
    exact (measurable_stop_G hℓ).subtype_mk
  exact h.comp hg

lemma pos_bad {S : Setting M L} (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {A : Set Ω}
    (hA : MeasurableSet[Filtration.top' S.G] A) (hpos : M.P A ≠ 0) :
    M.P (A ∩ {ω | M.θ ω = 0}) ≠ 0 := by
  haveI := M.isProb
  have hsplit : A ⊆ (A ∩ {ω | M.θ ω = 1}) ∪ (A ∩ {ω | M.θ ω = 0}) := by
    intro ω hω
    rcases M.θ_binary ω with h | h
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl ⟨hω, h⟩
  intro h0
  apply hpos
  obtain ⟨_, h10⟩ := S.absCont hp0 hp1
  have hz0 : (M.stateLaw 0).trim (Filtration.top'_le S.G) A = 0 := by
    rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 0))]
    have : M.θ ⁻¹' {0} ∩ A = A ∩ {ω | M.θ ω = 0} := by ext ω; simp [and_comm]
    rw [this, h0, mul_zero]
  have hz1 := h10 hz0
  rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 1))]
    at hz1
  have hne : (M.P (M.θ ⁻¹' {1}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have : M.θ ⁻¹' {1} ∩ A = A ∩ {ω | M.θ ω = 1} := by ext ω; simp [and_comm]
  rw [this] at hz1
  have h1 := (mul_eq_zero.1 hz1).resolve_left hne
  refine le_antisymm (le_trans (measure_mono hsplit) (le_trans (measure_union_le _ _) ?_)) bot_le
  rw [h1, h0, add_zero]

lemma bad_le {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a ≤ b) :
    v.bad b ≤ v.bad a := hv.bad_strictAnti.antitoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma bad_lt {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a < b) :
    v.bad b < v.bad a := hv.bad_strictAnti (L.nonneg a.2) (L.nonneg b.2) h

lemma rv_zero (w : StatePayoff) {ℓ : Ω → L.Lvl} {ω : Ω} (h : M.θ ω = 0) :
    rv M w ℓ ω = w.bad (ℓ ω) := by
  simp [rv, StatePayoff.ind, h]

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma sub_ne_bot' (b : ℝ≥0∞) (y : ℝ) : (b : EReal) - (y : EReal) ≠ ⊥ := by
  induction b using ENNReal.recTopCoe with
  | top => rw [EReal.coe_ennreal_top, EReal.top_sub_coe]; exact top_ne_bot
  | coe b => rw [show ((b : ℝ≥0∞) : EReal) = ((b : ℝ) : EReal) from rfl, ← EReal.coe_sub]
             exact EReal.coe_ne_bot _

lemma ofReal_le_add' {a b c : ℝ} (h : a ≤ b + c) : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c :=
  (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

lemma pt_bounds (u : ℝ) (x : EReal) :
    (-x).toENNReal ≤ (-((u : EReal) + x)).toENNReal + ENNReal.ofReal |u| ∧
    (-((u : EReal) + x)).toENNReal ≤ (-x).toENNReal + ENNReal.ofReal |u| ∧
    x.toENNReal ≤ ((u : EReal) + x).toENNReal + ENNReal.ofReal |u| ∧
    ((u : EReal) + x).toENNReal ≤ x.toENNReal + ENNReal.ofReal |u| := by
  induction x using EReal.rec with
  | bot => simp [EReal.add_bot]
  | top => simp [EReal.coe_add_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    refine ⟨ofReal_le_add' ?_, ofReal_le_add' ?_, ofReal_le_add' ?_, ofReal_le_add' ?_⟩ <;>
      cases abs_cases u <;> linarith

lemma eExp_add_real (P : Measure Ω) {U : Ω → ℝ} (hU : Integrable U P) {X : Ω → EReal}
    (hX : Measurable X) :
    eExp P (fun ω => (U ω : EReal) + X ω) = ((∫ ω, U ω ∂P : ℝ) : EReal) + eExp P X := by
  have hUf : ∫⁻ ω, ENNReal.ofReal |U ω| ∂P ≠ ⊤ := by
    have := hU.abs.lintegral_lt_top; exact this.ne
  have hUm : AEMeasurable (fun ω => ENNReal.ofReal |U ω|) P := hU.aemeasurable.abs.ennreal_ofReal
  have hN1 : ∫⁻ ω, (-X ω).toENNReal ∂P ≤
      ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).1).trans (lintegral_add_right' _ hUm).le
  have hN2 : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P ≤
      ∫⁻ ω, (-X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.1).trans (lintegral_add_right' _ hUm).le
  have hP1 : ∫⁻ ω, (X ω).toENNReal ∂P ≤
      ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.2.1).trans (lintegral_add_right' _ hUm).le
  have hP2 : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P ≤
      ∫⁻ ω, (X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.2.2).trans (lintegral_add_right' _ hUm).le
  unfold eExp
  by_cases hN : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤
  · have : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P = ⊤ := by
      by_contra hc
      have := hN1.trans_lt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hc, lt_top_iff_ne_top.2 hUf⟩)
      rw [hN] at this; exact lt_irrefl _ this
    rw [if_pos this, if_pos hN, EReal.add_bot]
  have hN' : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hN, hUf⟩) hN2
  rw [if_neg hN, if_neg hN']
  by_cases hP : ∫⁻ ω, (X ω).toENNReal ∂P = ⊤
  · have hPU : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P = ⊤ := by
      by_contra hc
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc, hUf⟩) hP1 hP
    rw [hPU, hP, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hN']
    simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_ennreal_top,
      EReal.top_sub_coe]
    exact (EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)).symm
  have hP' : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hP, hUf⟩) hP2

  have hm1 : AEMeasurable (fun ω => (X ω).toENNReal) P := (measurable_ereal_toENNReal.comp hX).aemeasurable
  have hm2 : AEMeasurable (fun ω => (-X ω).toENNReal) P :=
    (measurable_ereal_toENNReal.comp hX.neg).aemeasurable
  have hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤ ∧ X ω ≠ ⊥ := by
    filter_upwards [ae_lt_top' hm1 hP, ae_lt_top' hm2 hN] with ω h1 h2
    refine ⟨fun h => by simp [h] at h1, fun h => by simp [h] at h2⟩
  have hXi : Integrable (fun ω => (X ω).toReal) P := by
    refine ⟨(measurable_ereal_toReal.comp hX).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : ∫⁻ ω, ‖(X ω).toReal‖ₑ ∂P ≤ ∫⁻ ω, ((X ω).toENNReal + (-X ω).toENNReal) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs]
      induction X ω using EReal.rec with
      | bot => simp
      | top => simp
      | coe x =>
        rw [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; exact le_self_add
        · rw [abs_of_nonpos h]; exact le_add_self
    exact lt_of_le_of_lt (hle.trans (lintegral_add_left' hm1 _).le)
      (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hP, lt_top_iff_ne_top.2 hN⟩)
  have e1 := eExp_eq_coe_of_ae P hXi (by filter_upwards [hfin] with ω h using (EReal.coe_toReal h.1 h.2).symm)
  have e2 := eExp_eq_coe_of_ae P (f := fun ω => U ω + (X ω).toReal) (hU.add hXi)
    (X := fun ω => (U ω : EReal) + X ω)
    (by filter_upwards [hfin] with ω h; rw [EReal.coe_add, EReal.coe_toReal h.1 h.2])
  unfold eExp at e1 e2
  rw [if_neg hN] at e1; rw [if_neg hN'] at e2
  rw [e1, e2, integral_add hU hXi, EReal.coe_add]

lemma agentObj_eq {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ)
    (hφm : Measurable (fun ω => φ (ℓ ω) ω)) :
    agentObj S F u φ ℓ = ((J M u ℓ : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ ω) ω) := by
  unfold agentObj
  have e : (fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω) =
      fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) + -φ (ℓ ω) ω := by
    funext ω; exact sub_eq_add_neg _ _
  rw [e, eExp_add_real M.P (integrable_ind_belief M hℓ hu) (X := fun ω => -φ (ℓ ω) ω)
    (continuous_neg.measurable.comp hφm)]
  congr 2
  exact payVal_eq M hℓ hu

def RevealSet (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) (B : Set Ω) : Prop :=
  ∃ B1 B2 : Set Ω, MeasurableSet[S.G l] B1 ∧ MeasurableSet[S.G l] B2 ∧
    ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2))

set_option warn.classDefReducibility false in
def revealSigma (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) : MeasurableSpace Ω where
  MeasurableSet' := RevealSet S τ C l
  measurableSet_empty := ⟨∅, ∅, @MeasurableSet.empty _ (S.G l), @MeasurableSet.empty _ (S.G l), fun ω => by simp⟩
  measurableSet_compl B := fun ⟨B1, B2, h1, h2, e⟩ =>
    ⟨B1ᶜ, B2ᶜ, h1.compl, h2.compl, fun ω => by
      have := e ω; simp only [mem_compl_iff] at this ⊢; tauto⟩
  measurableSet_iUnion f hf := by
    choose B1 B2 h1 h2 e using hf
    refine ⟨⋃ i, B1 i, ⋃ i, B2 i, MeasurableSet.iUnion h1, MeasurableSet.iUnion h2, fun ω => ?_⟩
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (e i ω).1 hi with h | h
      · exact Or.inl ⟨h.1, i, h.2⟩
      · exact Or.inr ⟨h.1, i, h.2⟩
    · rintro (⟨hE, i, hi⟩ | ⟨hE, i, hi⟩)
      · exact ⟨i, (e i ω).2 (Or.inl ⟨hE, hi⟩)⟩
      · exact ⟨i, (e i ω).2 (Or.inr ⟨hE, hi⟩)⟩

lemma G_le_reveal (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) :
    S.G l ≤ revealSigma S τ C l := fun B hB => ⟨B, B, hB, hB, fun ω => by tauto⟩

lemma reveal_C (S : Setting M L) {τ : Ω → L.Lvl} (C : Set Ω) (l : L.Lvl) :
    MeasurableSet[revealSigma S τ C l] (C ∩ {ω | τ ω ≤ l}) :=
  ⟨univ, ∅, @MeasurableSet.univ _ (S.G l), @MeasurableSet.empty _ (S.G l), fun ω => by
    simp only [mem_inter_iff, mem_setOf_eq, mem_univ, and_true, mem_empty_iff_false]; tauto⟩

def revealF (S : Setting M L) {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) {C : Set Ω}
    (hC : MeasurableSet C) : Filtration L.Lvl m0 where
  seq := revealSigma S τ C
  mono' l l' hll' B := by
    rintro ⟨B1, B2, h1, h2, e⟩
    refine ⟨(B1 ∩ {ω | τ ω ≤ l}) ∪ (B2 ∩ {ω | τ ω ≤ l}ᶜ), B2, ?_, S.G.mono hll' _ h2, fun ω => ?_⟩
    · have hτl := measurableSet_stop_le hτ l
      exact ((S.G.mono hll' _ h1).inter (S.G.mono hll' _ hτl)).union
        ((S.G.mono hll' _ h2).inter (S.G.mono hll' _ hτl).compl)
    · rw [e ω]
      simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
      by_cases hc : ω ∈ C
      · by_cases h1 : τ ω ≤ l
        · have h2 : τ ω ≤ l' := h1.trans hll'
          tauto
        · by_cases h2 : τ ω ≤ l'
          · tauto
          · tauto
      · tauto
  le' l B := by
    rintro ⟨B1, B2, h1, h2, e⟩
    have hE : MeasurableSet (C ∩ {ω | τ ω ≤ l}) := hC.inter (S.G.le l _ (measurableSet_stop_le hτ l))
    have : B = (B1 ∩ (C ∩ {ω | τ ω ≤ l})) ∪ (B2 \ (C ∩ {ω | τ ω ≤ l})) := by
      ext ω; rw [e ω]; simp only [mem_union, mem_inter_iff, mem_diff, mem_setOf_eq]; tauto
    rw [this]
    exact ((S.G.le l _ h1).inter hE).union ((S.G.le l _ h2).diff hE)

lemma xi_lt (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P {ω | ξ ω < c} = ENNReal.ofReal c := by
  have : M.P {ω | ξ ω < c} = M.P.map ξ (Set.Iio c) := by
    rw [Measure.map_apply hξ measurableSet_Iio]; rfl
  rw [this, hmap, Measure.restrict_apply measurableSet_Iio]
  have e : Set.Iio c ∩ Set.Icc 0 1 = Set.Ico 0 c := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [e, Real.volume_Ico, sub_zero]

lemma xi_ge (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P {ω | c ≤ ξ ω} = ENNReal.ofReal (1 - c) := by
  haveI := M.isProb
  have hc : {ω | c ≤ ξ ω} = {ω | ξ ω < c}ᶜ := by ext ω; simp [not_lt]
  rw [hc, prob_compl_eq_one_sub (μ := M.P) (s := {ω | ξ ω < c}) (hξ measurableSet_Iio), xi_lt M hξ hmap hc0 hc1,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hc0]

lemma integral_mul_xi (S : Setting M L) {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {h : Ω → ℝ} (hh : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h)
    (c : ℝ) :
    ∫ ω, h ω * {ω | ξ ω < c}.indicator 1 ω ∂M.P =
      (∫ ω, h ω ∂M.P) * M.P.real {ω | ξ ω < c} := by
  set g : Ω → ℝ := {ω | ξ ω < c}.indicator 1
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hgm : Measurable[MeasurableSpace.comap ξ inferInstance] g := by
    have : g = (Set.Iio c).indicator (1 : ℝ → ℝ) ∘ ξ := by
      funext ω; simp only [g, Function.comp, Set.indicator, mem_setOf_eq, mem_Iio, Pi.one_apply]
    rw [this]
    exact (measurable_one.indicator measurableSet_Iio).comp (Measurable.of_comap_le le_rfl)
  have hind' : IndepFun h g M.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hh.comap_le) hgm.comap_le
  have := hind'.integral_mul_eq_mul_integral (hh.mono hMg le_rfl).aestronglyMeasurable
    (hgm.mono (Measurable.comap_le hξ) le_rfl).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this]
  congr 1
  show ∫ x, {ω | ξ ω < c}.indicator 1 x ∂M.P = _
  rw [integral_indicator_one (s := {ω | ξ ω < c}) (hξ measurableSet_Iio)]

lemma lintegral_mul_xi (S : Setting M L) {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f)
    (c : ℝ) :
    ∫⁻ ω, f ω * {ω | c ≤ ξ ω}.indicator 1 ω ∂M.P =
      (∫⁻ ω, f ω ∂M.P) * M.P {ω | c ≤ ξ ω} := by
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hgm : Measurable[MeasurableSpace.comap ξ inferInstance]
      ({ω | c ≤ ξ ω}.indicator (1 : Ω → ℝ≥0∞)) := by
    have : {ω | c ≤ ξ ω}.indicator (1 : Ω → ℝ≥0∞) = (Set.Ici c).indicator 1 ∘ ξ := by
      funext ω; simp only [Function.comp, Set.indicator, mem_setOf_eq, mem_Ici, Pi.one_apply]
    rw [this]
    exact (measurable_one.indicator measurableSet_Ici).comp (Measurable.of_comap_le le_rfl)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMg
    (Measurable.comap_le hξ) hind.symm hf hgm,
    lintegral_indicator_one (s := {ω | c ≤ ξ ω}) (hξ measurableSet_Ici)]

lemma Gtop_le_top' (S : Setting M L) : S.G ⟨L.top, top_mem L⟩ ≤ Filtration.top' S.G := by
  unfold Filtration.top'; exact le_iSup (fun l => S.G l) _

lemma θ_meas_Mg (S : Setting M L) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] M.θ :=
  (comap_measurable M.θ).mono le_sup_left le_rfl

lemma set_Mg (S : Setting M L) {A : Set Ω} (hA : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A) :
    MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] A :=
  ((Gtop_le_top' S).trans le_sup_right) A hA

lemma realMeas_xi (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P.real {ω | ξ ω < c} = c := by
  rw [measureReal_def, xi_lt M hξ hmap hc0 hc1, ENNReal.toReal_ofReal hc0]

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma J_diff_C (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ1 ℓ2 ℓ1' ℓ2' : Ω → L.Lvl}
    (h1 : Measurable ℓ1) (h2 : Measurable ℓ2) {C : Set Ω}
    (hoff : ∀ᵐ ω ∂M.P, ω ∉ C → ℓ1 ω = ℓ2 ω) (hon1 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓ1 ω = ℓ1' ω)
    (hon2 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓ2 ω = ℓ2' ω) :
    J M w ℓ1 - J M w ℓ2 = ∫ ω, C.indicator (fun ω => rv M w ℓ1' ω - rv M w ℓ2' ω) ω ∂M.P := by
  unfold J
  rw [← integral_sub (integrable_rv M hw h1) (integrable_rv M hw h2)]
  refine integral_congr_ae ?_
  filter_upwards [hoff, hon1, hon2] with ω a b c
  by_cases hω : ω ∈ C
  · simp only [Pi.sub_apply, indicator_of_mem hω, rv, b hω, c hω]
  · simp only [Pi.sub_apply, indicator_of_notMem hω, rv, a hω, sub_self]

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma measurable_min_val' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : Measurable[F i] (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) := by
  suffices H : ∀ r : ℝ, MeasurableSet[F i] ((fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic H
  intro r
  have e : (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} ∪ {_ω | (i : ℝ) ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, min_le_iff,
      le_min_iff]
    constructor
    · rintro (h | h)
      · by_cases hi : (i : ℝ) ≤ r
        · exact Or.inr hi
        · push Not at hi; exact Or.inl ⟨h, le_trans h hi.le⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
  rw [e]
  exact (measurableSet_stop_real_le hℓ _ i (min_le_right _ _)).union (MeasurableSet.const _)

lemma measurableSet_stopSigma_inter_le' {F : Filtration L.Lvl m0} {m p : Ω → L.Lvl}
    (hm : IsStopLevel F m) (hp : IsStopLevel F p) {A : Set Ω}
    (hA : MeasurableSet[stopSigma F m] A) :
    MeasurableSet[stopSigma F p] (A ∩ {ω | m ω ≤ p ω}) := by
  refine measurableSet_stopSigma_of ?_ fun i => ?_
  · have h1 := (measurableSet_stopSigma_iff_aux hm hA).1
    have hmT : Measurable[⨆ t, F t] (fun ω => ((m ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le m r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hm j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hpT : Measurable[⨆ t, F t] (fun ω => ((p ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le p r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hp j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hle' : MeasurableSet[⨆ t, F t] {ω | ((m ω : L.Lvl) : ℝ) ≤ ((p ω : L.Lvl) : ℝ)} := by
      letI : MeasurableSpace Ω := ⨆ t, F t
      exact measurableSet_le hmT hpT
    exact h1.inter hle'
  · have e : A ∩ {ω | m ω ≤ p ω} ∩ {ω | p ω ≤ i} =
        (A ∩ {ω | m ω ≤ i}) ∩ {ω | p ω ≤ i} ∩
          {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hA, hmp⟩, hpi⟩
        have hmi : m ω ≤ i := le_trans hmp hpi
        refine ⟨⟨⟨hA, hmi⟩, hpi⟩, ?_⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)]
        exact (lvl_le_iff _ _).1 hmp
      · rintro ⟨⟨⟨hA, hmi⟩, hpi⟩, h⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)] at h
        exact ⟨⟨hA, (lvl_le_iff _ _).2 h⟩, hpi⟩
    rw [e]
    have hle' : MeasurableSet[F i]
        {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      have h1 := measurable_min_val' hm i
      have h2 := measurable_min_val' hp i
      letI : MeasurableSpace Ω := F i
      exact measurableSet_le h1 h2
    exact ((measurableSet_stopSigma_inter hm hA i).inter (measurableSet_stop_le hp i)).inter hle'

lemma setIntegral_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) {B : Set Ω}
    (hB : MeasurableSet[stopSigma F ℓ] B) :
    ∫ ω in B, w.ind (belief M F ℓ ω) (ℓ ω) ∂M.P = ∫ ω in B, rv M w ℓ ω ∂M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω in B, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω in B, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← setIntegral_condExp hm hdθ hB]
    exact setIntegral_congr_ae (hm _ hB) (h1.mono fun ω h _ => h.symm)
  have e1 : ∫ ω in B, w.ind (belief M F ℓ ω) (ℓ ω) ∂M.P = ∫ ω in B, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω in B, rv M w ℓ ω ∂M.P =
      ∫ ω in B, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb.integrableOn hdc.integrableOn,
    integral_add hb.integrableOn hdθ.integrableOn, key]

lemma isStopLevel_piece2 {F : Filtration L.Lvl m0} {ℓ s : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (hs : IsStopLevel F s) {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[stopSigma F ℓ] A) (hAs : ∀ ω ∈ A, ℓ ω ≤ s ω) :
    IsStopLevel F (fun ω => if ω ∈ A then s ω else ℓ ω) := by
  convert isStopLevel_piece hℓ hs hA hAs using 3

lemma stopSigma_le_of_le {G F : Filtration L.Lvl m0} (hGF : ∀ i, G i ≤ F i) (ℓ : Ω → L.Lvl) :
    stopSigma G ℓ ≤ stopSigma F ℓ := by
  refine MeasurableSpace.generateFrom_mono fun s hs => ⟨?_, fun i => hGF i _ (hs.2 i)⟩
  exact (iSup_mono hGF : (⨆ t, G t) ≤ ⨆ t, F t) s hs.1

lemma isLStar_lstar {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) : IsLStar S F u φ (lstar S F u φ) := by
  classical
  unfold lstar; rw [dif_pos h]; exact h.choose_spec

lemma isContLStar_contLStar {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl} (hh : ∃ ℓ, IsContLStar S F u φ h ℓ) :
    IsContLStar S F u φ h (contLStar S F u φ h) := by
  classical
  unfold contLStar; rw [dif_pos hh]; exact hh.choose_spec

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma stopSigma_of_eq_on {F : Filtration L.Lvl m0} {σ τ : Ω → L.Lvl} (hσ : IsStopLevel F σ)
    {B : Set Ω} (hB : MeasurableSet[stopSigma F σ] B) (heq : ∀ ω ∈ B, τ ω = σ ω) :
    MeasurableSet[stopSigma F τ] B := by
  refine measurableSet_stopSigma_of (measurableSet_stopSigma_iff_aux hσ hB).1 fun i => ?_
  have e : B ∩ {ω | τ ω ≤ i} = B ∩ {ω | σ ω ≤ i} := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, heq ω h.1 ▸ h.2⟩, fun h => ⟨h.1, (heq ω h.1).symm ▸ h.2⟩⟩
  rw [e]; exact measurableSet_stopSigma_inter hσ hB i

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma isStopLevel_ite_ge {F : Filtration L.Lvl m0} {h σ1 σ2 : Ω → L.Lvl} (hh : IsStopLevel F h)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {R : Set Ω} [DecidablePred (· ∈ R)]
    (hR : MeasurableSet[stopSigma F h] R) (hle1 : ∀ ω ∈ R, h ω ≤ σ1 ω)
    (hle2 : ∀ ω ∉ R, h ω ≤ σ2 ω) :
    IsStopLevel F (fun ω => if ω ∈ R then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have e : {ω | (if ω ∈ R then σ1 ω else σ2 ω) ≤ i} =
      (R ∩ {ω | h ω ≤ i}) ∩ {ω | σ1 ω ≤ i} ∪ (Rᶜ ∩ {ω | h ω ≤ i}) ∩ {ω | σ2 ω ≤ i} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hω : ω ∈ R
    · simp only [hω, if_true, not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun h' => ⟨(hle1 ω hω).trans h', h'⟩, fun h' => h'.2⟩
    · simp only [hω, if_false, false_and, false_or, not_false_eq_true, true_and]
      exact ⟨fun h' => ⟨(hle2 ω hω).trans h', h'⟩, fun h' => h'.2⟩
  rw [e]
  exact ((measurableSet_stopSigma_inter hh hR i).inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stopSigma_inter hh hR.compl i).inter (measurableSet_stop_le h2 i))

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma sb_le {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) (F : Learning S)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, lstar S F u (sandbox ℓbar) ω ≤ ℓbar ω := by
  classical
  have huW := contW_of_prefs L M.hv hu
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hLF := isLStar_lstar ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have h1 := hLF.1.2 ℓbar hτF
  rw [agentObj_sandbox F huW hτm hτF, if_pos (ae_of_all _ fun _ => le_rfl),
    agentObj_sandbox F huW hτm hLF.1.1] at h1
  by_contra hc
  rw [if_neg hc] at h1
  exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))

lemma isStopLevel_ite_mixed {F : Filtration L.Lvl m0} {h σ1 σ2 : Ω → L.Lvl} (hh : IsStopLevel F h)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {W : Set Ω} [DecidablePred (· ∈ W)]
    (hWh : MeasurableSet[stopSigma F h] W) (hW2 : MeasurableSet[stopSigma F σ2] W)
    (hle1 : ∀ ω ∈ W, h ω ≤ σ1 ω) :
    IsStopLevel F (fun ω => if ω ∈ W then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have e : {ω | (if ω ∈ W then σ1 ω else σ2 ω) ≤ i} =
      (W ∩ {ω | h ω ≤ i}) ∩ {ω | σ1 ω ≤ i} ∪ ({ω | σ2 ω ≤ i} \ (W ∩ {ω | σ2 ω ≤ i})) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_diff]
    by_cases hω : ω ∈ W
    · simp only [hω, if_true, true_and, not_true_eq_false, and_false, or_false]
      constructor
      · intro h'; exact Or.inl ⟨(hle1 ω hω).trans h', h'⟩
      · rintro (h' | ⟨h1, h2⟩)
        · exact h'.2
        · exact absurd h1 h2
    · simp only [hω, if_false, false_and, false_or, not_false_eq_true, and_true]
  rw [e]
  exact ((measurableSet_stopSigma_inter hh hWh i).inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stop_le h2 i).diff (measurableSet_stopSigma_inter h2 hW2 i))

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

section full
variable {S : Setting M L} {hfin : L.carrier.Finite} {h : Ω → L.Lvl} {hh : IsStopLevel S.G h}
  {C : Set Ω} {hC : MeasurableSet C}

end full

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma null_of_pos_setIntegral_nonpos {P : Measure Ω} {Y : Set Ω} (hY : MeasurableSet Y)
    {f : Ω → ℝ} (hf : IntegrableOn f Y P) (hpos : ∀ᵐ ω ∂P, ω ∈ Y → 0 < f ω)
    (hle : ∫ ω in Y, f ω ∂P ≤ 0) : P Y = 0 := by
  by_contra hne
  have hnn : 0 ≤ᵐ[P.restrict Y] f := by
    rw [EventuallyLE, ae_restrict_iff' hY]
    filter_upwards [hpos] with ω h1 h2; exact (h1 h2).le
  have := (setIntegral_pos_iff_support_of_nonneg_ae hnn hf).2 (by
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono_ae ?_)
    filter_upwards [hpos] with ω h1 h2
    exact ⟨(h1 h2).ne', h2⟩)
  linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma ae_ne_top_of_obj {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (F : Learning S) (u : StatePayoff) {c : Ω → L.Lvl} (hc : IsStopLevel F.F c)
    (h : agentObj S F u φ c ≠ ⊥) : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤ := by
  by_contra hne
  apply h
  unfold agentObj
  refine eExp_eq_bot M.P (B := {ω | φ (c ω) ω = ⊤})
    (phi_stop_measurable hφ.2.1 F hc (measurableSet_singleton _)) ?_ ?_
  · rw [ae_iff] at hne; simpa only [not_not] using hne
  · intro ω hω; simp only [mem_setOf_eq] at hω; rw [hω]; exact EReal.sub_top _

def cellSig (m : MeasurableSpace Ω) (K : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ G, MeasurableSet[m] G ∧ A ∩ K = G ∩ K
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, by simp⟩
  measurableSet_compl A := by
    rintro ⟨G, hG, e⟩
    refine ⟨Gᶜ, hG.compl, ?_⟩
    ext ω
    have := congrArg (fun X => ω ∈ X) e
    simp only [mem_inter_iff, eq_iff_iff] at this
    simp only [mem_inter_iff, mem_compl_iff]
    tauto
  measurableSet_iUnion f hf := by
    choose G hG e using hf
    refine ⟨⋃ i, G i, MeasurableSet.iUnion hG, ?_⟩
    rw [iUnion_inter, iUnion_inter]
    exact iUnion_congr e

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma realMeas_inter_xi (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] B)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P.real (B ∩ {ω | ξ ω < c}) = M.P.real B * c := by
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have h := integral_mul_xi S hξ hind (h := B.indicator 1)
    (Measurable.indicator (m := MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G)
      (measurable_const (a := (1 : ℝ))) hB) c
  rw [realMeas_xi M hξ hmap hc0 hc1, integral_indicator_one (hMg _ hB)] at h
  rw [← h, ← integral_indicator_one (s := B ∩ {ω | ξ ω < c})
    ((hMg _ hB).inter (hξ measurableSet_Iio))]
  congr 1
  funext ω
  rw [inter_indicator_one]; rfl

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

abbrev MgS (S : Setting M L) : MeasurableSpace Ω :=
  MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G

lemma MgS_le (S : Setting M L) : MgS S ≤ m0 := sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)

lemma meas_MgS_of_stop {S : Setting M L} {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) :
    Measurable[MgS S] τ :=
  (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

lemma measurable_rv_MgS (S : Setting M L) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[MgS S] ℓ) : Measurable[MgS S] (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  have hθ := θ_meas_Mg S
  exact (hθ.mul ha).add ((measurable_const.sub hθ).mul hb)

lemma integral_xi_ind (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ} (hf : Measurable[MgS S] f) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ ω, {ω | ξ ω < c}.indicator f ω ∂M.P = c * ∫ ω, f ω ∂M.P := by
  have h := integral_mul_xi S hξ hind hf c
  rw [realMeas_xi M hξ hmap hc0 hc1] at h
  rw [mul_comm, ← h]
  congr 1; funext ω
  by_cases hω : ξ ω < c <;> simp [Set.indicator, hω]

lemma null_of_xi_ge (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MgS S] B) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h : M.P (B ∩ {ω | c ≤ ξ ω}) = 0) : M.P B = 0 := by
  have hBm : MeasurableSet B := MgS_le S _ hB
  have hl := lintegral_mul_xi S hξ hind (f := B.indicator 1)
    (Measurable.indicator (m := MgS S) (measurable_const (a := (1 : ℝ≥0∞))) hB) c
  rw [xi_ge M hξ hmap hc0 hc1.le] at hl
  have e : ∫⁻ ω, B.indicator 1 ω * {ω | c ≤ ξ ω}.indicator 1 ω ∂M.P = M.P (B ∩ {ω | c ≤ ξ ω}) := by
    rw [← lintegral_indicator_one (s := B ∩ {ω | c ≤ ξ ω}) (hBm.inter (hξ measurableSet_Ici))]
    congr 1; funext ω; rw [inter_indicator_one]; rfl
  rw [e, h, lintegral_indicator_one hBm] at hl
  have hne : ENNReal.ofReal (1 - c) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact (mul_eq_zero.1 hl.symm).resolve_right hne

lemma nonpos_of_eps {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * b ≤ ε * a) : b ≤ 0 := by
  by_contra hb; push_neg at hb
  have hd : 0 < 2 * (|a| + b + 1) := by positivity
  set ε := b / (2 * (|a| + b + 1)) with hεdef
  have hε0 : 0 < ε := div_pos hb hd
  have hε1 : ε < 1 := by rw [hεdef, div_lt_one hd]; linarith [abs_nonneg a]
  have h1 := h ε hε0 hε1
  have h2 : ε * (|a| + b) ≤ b / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num)]
    nlinarith [abs_nonneg a]
  have h3 : ε * a ≤ ε * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hε0.le
  nlinarith

lemma v_prefs (M : Model Ω) : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

def zSig (Z : Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {B | MeasurableSet B ∧ B ⊆ Z}

lemma zSig_le (Z : Set Ω) : zSig Z ≤ m0 :=
  MeasurableSpace.generateFrom_le fun _ hB => hB.1

def mixRF (S : Setting M L) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) {P0 : Set Ω}
    (hP0 : MeasurableSet P0) (Z : Set Ω) : Filtration L.Lvl m0 :=
  ⟨fun l => revealSigma S σ P0 l ⊔ zSig Z,
    fun _ _ hij => sup_le_sup_right ((revealF S hσ hP0).mono hij) _,
    fun l => sup_le ((revealF S hσ hP0).le l) (zSig_le Z)⟩

section mixR
variable {S : Setting M L} {σ : Ω → L.Lvl} {hσ : IsStopLevel S.G σ} {P0 : Set Ω}
  {hP0 : MeasurableSet P0} {Z : Set Ω}

lemma mixR_G (l : L.Lvl) {B : Set Ω} (hB : MeasurableSet[S.G l] B) :
    MeasurableSet[mixRF S hσ hP0 Z l] B :=
  (le_sup_left : revealSigma S σ P0 l ≤ _) _ (G_le_reveal S σ P0 l _ hB)

lemma mixR_sub (l : L.Lvl) {B : Set Ω} (hB : MeasurableSet B) (hBZ : B ⊆ Z) :
    MeasurableSet[mixRF S hσ hP0 Z l] B :=
  (le_sup_right : zSig Z ≤ _) _ (MeasurableSpace.measurableSet_generateFrom ⟨hB, hBZ⟩)

lemma mixR_P0 (l : L.Lvl) : MeasurableSet[mixRF S hσ hP0 Z l] (P0 ∩ {ω | σ ω ≤ l}) :=
  (le_sup_left : revealSigma S σ P0 l ≤ _) _ (reveal_C S P0 l)

lemma isStopLevel_mixR_of_G {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) :
    IsStopLevel (mixRF S hσ hP0 Z) τ :=
  isStopLevel_iff.2 fun i => mixR_G i (measurableSet_stop_le hτ i)

lemma mixR_le_cell (l : L.Lvl) {K : Set Ω} (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P0 ∨ Disjoint K P0) :
    mixRF S hσ hP0 Z l ≤ cellSig (S.G l) K := by
  refine sup_le ?_ (MeasurableSpace.generateFrom_le fun B hB => ?_)
  · rintro X ⟨B1, B2, h1, h2, e⟩
    rcases hKP with hK | hK
    · refine ⟨({ω | σ ω ≤ l} ∩ B1) ∪ ({ω | σ ω ≤ l}ᶜ ∩ B2),
        ((measurableSet_stop_le hσ l).inter h1).union ((measurableSet_stop_le hσ l).compl.inter h2), ?_⟩
      ext ω
      simp only [mem_inter_iff, mem_union, mem_setOf_eq, mem_compl_iff]
      constructor
      · rintro ⟨hX, hωK⟩
        refine ⟨?_, hωK⟩
        rcases (e ω).1 hX with h | h
        · exact Or.inl ⟨h.1.2, h.2⟩
        · exact Or.inr ⟨fun hs => h.1 ⟨hK hωK, hs⟩, h.2⟩
      · rintro ⟨h | h, hωK⟩
        · exact ⟨(e ω).2 (Or.inl ⟨⟨hK hωK, h.1⟩, h.2⟩), hωK⟩
        · exact ⟨(e ω).2 (Or.inr ⟨fun hc => h.1 hc.2, h.2⟩), hωK⟩
    · refine ⟨B2, h2, ?_⟩
      ext ω
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨hX, hωK⟩
        rcases (e ω).1 hX with h | h
        · exact absurd h.1.1 (Set.disjoint_left.1 hK hωK)
        · exact ⟨h.2, hωK⟩
      · rintro ⟨hY, hωK⟩
        exact ⟨(e ω).2 (Or.inr ⟨fun hc => Set.disjoint_left.1 hK hωK hc.1, hY⟩), hωK⟩
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hKZ hω.2 (hB.2 hω.1)

lemma mixR_le_cell_early (l : L.Lvl) :
    mixRF S hσ hP0 Z l ≤ cellSig (S.G l) (Zᶜ ∩ {ω | l < σ ω}) := by
  refine sup_le ?_ (MeasurableSpace.generateFrom_le fun B hB => ?_)
  · rintro X ⟨B1, B2, h1, h2, e⟩
    refine ⟨B2, h2, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro ⟨hX, hωZ, hl⟩
      rcases (e ω).1 hX with h | h
      · exact absurd h.1.2 (not_le.2 hl)
      · exact ⟨h.2, hωZ, hl⟩
    · rintro ⟨hY, hωZ, hl⟩
      exact ⟨(e ω).2 (Or.inr ⟨fun hc => not_le.2 hl hc.2, hY⟩), hωZ, hl⟩
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hω.2.1 (hB.2 hω.1)

end mixR

lemma mem_stopSigma_of_all {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {A : Set Ω} (hA : ∀ l, MeasurableSet[F l] A) : MeasurableSet[stopSigma F ℓ] A :=
  measurableSet_stopSigma_of (le_iSup_F F ⟨L.top, top_mem L⟩ (hA _))
    fun i => (hA i).inter (measurableSet_stop_le hℓ i)

open Classical in

lemma isStopLevel_pasteZ {F : Filtration L.Lvl m0} {Z : Set Ω}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ Z → MeasurableSet[F l] B)
    (hZ : MeasurableSet Z) {c₁ c₂ : Ω → L.Lvl} (h₁ : Measurable c₁) (h₂ : IsStopLevel F c₂) :
    IsStopLevel F (fun ω => if ω ∈ Z then c₁ ω else c₂ ω) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | (if ω ∈ Z then c₁ ω else c₂ ω) ≤ i} =
      (Z ∩ {ω | c₁ ω ≤ i}) ∪ (Zᶜ ∩ {ω | c₂ ω ≤ i}) := by
    ext ω; by_cases hω : ω ∈ Z <;> simp [hω]
  rw [e]
  exact (hZF i _ (hZ.inter (measurableSet_le h₁ measurable_const)) inter_subset_left).union
    ((hZF i Z hZ subset_rfl).compl.inter (measurableSet_stop_le h₂ i))

lemma isStopLevel_ite_W {F : Filtration L.Lvl m0} {s σ1 σ2 : Ω → L.Lvl} (hs : IsStopLevel F s)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {W : Set Ω} [DecidablePred (· ∈ W)]
    (hW : MeasurableSet[stopSigma F s] W) (hle1 : ∀ ω ∈ W, s ω ≤ σ1 ω)
    (hle2 : ∀ ω ∈ W, s ω ≤ σ2 ω) :
    IsStopLevel F (fun ω => if ω ∈ W then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have hWi := measurableSet_stopSigma_inter hs hW i
  have e : {ω | (if ω ∈ W then σ1 ω else σ2 ω) ≤ i} =
      ((W ∩ {ω | s ω ≤ i}) ∩ {ω | σ1 ω ≤ i}) ∪
        ({ω | σ2 ω ≤ i} \ ((W ∩ {ω | s ω ≤ i}) ∩ {ω | σ2 ω ≤ i})) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_diff]
    by_cases hω : ω ∈ W
    · simp only [hω, if_true, true_and]
      constructor
      · intro h; exact Or.inl ⟨(hle1 ω hω).trans h, h⟩
      · rintro (h | ⟨h, hn⟩)
        · exact h.2
        · exact absurd ⟨(hle2 ω hω).trans h, h⟩ hn
    · simp [hω]
  rw [e]
  exact (hWi.inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stop_le h2 i).diff (hWi.inter (measurableSet_stop_le h2 i)))

lemma integral_compl_xi (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ} (hf : Measurable[MgS S] f) (hfi : Integrable f M.P) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) :
    ∫ ω, {ω | ξ ω < ε}ᶜ.indicator f ω ∂M.P = (1 - ε) * ∫ ω, f ω ∂M.P := by
  have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
  rw [indicator_compl]
  simp only [Pi.sub_apply]
  rw [integral_sub hfi (hfi.indicator hZ), integral_xi_ind S hξ hmap hind hf h0 h1]
  ring

lemma le_topLvV (l : L.Lvl) : l ≤ (⟨L.top, top_mem L⟩ : L.Lvl) := (lvl_le_iff _ _).2 (le_top' l)

lemma null_of_off_Z (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MgS S] B) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (h : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∉ B) : M.P B = 0 := by
  refine null_of_xi_ge S hξ hmap hind hB h0 h1 ?_
  rw [ae_iff] at h
  refine measure_mono_null (fun ω (hω : ω ∈ B ∩ {ω | ε ≤ ξ ω}) => ?_) h
  intro hc; exact hc hω.2 hω.1

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma eqSet_G {S : Setting M L} {a b : Ω → L.Lvl} (ha : IsStopLevel S.G a)
    (hb : IsStopLevel S.G b) : MeasurableSet[S.G ⟨L.top, top_mem L⟩] {ω | a ω = b ω} := by
  have e : {ω | a ω = b ω} = {ω | a ω ≤ b ω} ∩ {ω | b ω ≤ a ω} := by
    ext ω; simp only [mem_setOf_eq, mem_inter_iff, le_antisymm_iff]
  rw [e]
  exact (measurableSet_le (measurable_stop_G ha) (measurable_stop_G hb)).inter
    (measurableSet_le (measurable_stop_G hb) (measurable_stop_G ha))

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace PathAux

variable {L : TechSpace}

lemma topMem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma le_top' {l : ℝ} (hl : l ∈ L.carrier) : l ≤ L.top := le_csSup L.isCompact.bddAbove hl

lemma bot_le' (l : L.Lvl) : L.bot ≤ l :=
  show sInf L.carrier ≤ (l : ℝ) from csInf_le L.isCompact.bddBelow l.2

lemma exists_rightDense (L : TechSpace) :
    ∃ D : Set L.Lvl, D.Countable ∧
      ∀ l : L.Lvl, ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, l ≤ d ∧ (d : ℝ) < l + ε := by
  rcases L.discrete_or_continuous with hfin | ⟨a, b, hab, hL⟩
  · haveI : Finite L.Lvl := hfin.to_subtype
    exact ⟨univ, countable_univ, fun l ε hε => ⟨l, mem_univ _, le_rfl, by linarith⟩⟩
  · have htop : L.top = b := by
      unfold TechSpace.top; rw [hL]; exact csSup_Icc hab
    set topL : L.Lvl := ⟨L.top, topMem L⟩
    refine ⟨(Subtype.val ⁻¹' range ((↑) : ℚ → ℝ)) ∪ {topL}, ?_, ?_⟩
    · exact ((countable_range _).preimage Subtype.val_injective).union (countable_singleton _)
    · intro l ε hε
      have hl : (l : ℝ) ∈ Icc a b := by rw [← hL]; exact l.2
      rcases (le_top' l.2).lt_or_eq with hlt | heq
      · rw [htop] at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : (l : ℝ) < l + ε) hlt)
        have hqL : (q : ℝ) ∈ L.carrier := by
          rw [hL]; exact ⟨hl.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
        refine ⟨⟨q, hqL⟩, Or.inl ⟨q, rfl⟩, hq1.le, ?_⟩
        exact hq2.trans_le (min_le_left _ _)
      · refine ⟨topL, Or.inr rfl, le_top' l.2, ?_⟩
        show L.top < l + ε
        rw [← heq]; linarith

lemma stop_le {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (d : L.Lvl) :
    MeasurableSet[G d] {ω | ℓ ω ≤ d} := by
  have h := hℓ d
  have e : {ω | ℓ ω ≤ d} = {ω | ((ℓ ω : L.Lvl) : WithTop L.Lvl) ≤ (d : WithTop L.Lvl)} := by
    ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
  rw [e]; exact h

lemma shift_prog {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (δ : ℝ) (hδ : 0 < δ) (t : L.Lvl) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      {p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} := by
  obtain ⟨D, hDc, hD⟩ := exists_rightDense L
  haveI : Countable D := hDc.to_subtype
  set ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ δ := fun n => by
    rw [hε]; exact div_le_self hδ.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have hεlim : ∀ η : ℝ, 0 < η → ∃ n, ε n < η := fun η hη => by
    obtain ⟨n, hn⟩ := exists_nat_gt (δ / η)
    refine ⟨n, ?_⟩
    rw [hε, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  have heq : {p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} =
      ⋂ n : ℕ, ⋃ d : D, ⋃ (_ : (d : L.Lvl) ≤ t),
        ({x : Set.Iic t | ((d : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) - δ + ε n} ×ˢ
          {ω | ℓ ω ≤ (d : L.Lvl)}) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_prod, exists_prop]
    constructor
    · intro hp n
      obtain ⟨d, hdD, hld, hdε⟩ := hD (ℓ p.2) (ε n) (hεpos n)
      have hpt : ((p.1 : L.Lvl) : ℝ) ≤ t := p.1.2
      refine ⟨⟨d, hdD⟩, ?_, ?_, hld⟩
      · show (d : ℝ) ≤ t
        have := hεle n; linarith
      · show (d : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) - δ + ε n
        linarith
    · intro h
      by_contra hcon
      push_neg at hcon
      obtain ⟨n, hn⟩ := hεlim _ (sub_pos.2 hcon)
      obtain ⟨d, -, h1, h2⟩ := h n
      have h2' : (ℓ p.2 : ℝ) ≤ ((d : L.Lvl) : ℝ) := h2
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun hdt => ?_
  refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
  · exact measurableSet_le measurable_const
      (((measurable_subtype_coe.comp measurable_subtype_coe).sub_const δ).add_const _)
  · exact G.mono hdt _ (stop_le G hℓ d)

lemma E_prog {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) (δ : ℝ) (hδ : 0 < δ) (c : EReal) :
    ProgMeasurableSet {p : L.Lvl × Ω | (ℓ p.2 : ℝ) + δ ≤ (p.1 : ℝ) ∧ φ p.1 p.2 ≤ c} G := by
  intro t
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G t)]
      (fun p : Set.Iic t × Ω => φ p.1 p.2) := (hprog t).measurable
  have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      ({p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} ∩
        ((fun p : Set.Iic t × Ω => φ p.1 p.2) ⁻¹' Iic c)) :=
    (shift_prog G hℓ δ hδ t).inter (hφm measurableSet_Iic)
  convert ((stronglyMeasurable_const (b := (1 : ℕ))).indicator hm) using 1
  ext p
  simp only [Function.curry, Set.indicator, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic]

end PathAux

open PathAux in

theorem pathwise_of_stopLevels {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel G ℓbar)
    (φ : L.Lvl → Ω → EReal) (hprog : IsStronglyProgressive G φ)
    (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (hstop : ∀ s : Ω → L.Lvl, IsStopLevel G s → ∀ᵐ ω ∂P, ℓbar ω < s ω → φ (s ω) ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
  classical
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  haveI : L.carrier.OrdConnected := by rw [hL]; exact ordConnected_Icc
  haveI : Inhabited L.carrier := ⟨L.bot⟩
  haveI : PolishSpace L.Lvl := L.isCompact.isClosed.polishSpace
  haveI : G.IsRightContinuous := isRightContinuous_mathlib G hG
  set topL : L.Lvl := ⟨L.top, topMem L⟩ with htopL
  have key : ∀ c k : ℕ, ∀ᵐ ω ∂P, ∀ l : L.Lvl,
      (ℓbar ω : ℝ) + 1 / ((k : ℝ) + 1) ≤ (l : ℝ) → ¬ φ l ω ≤ ((c : ℝ) : EReal) := by
    intro c k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set E : Set (L.Lvl × Ω) :=
      {p | (ℓbar p.2 : ℝ) + δ ≤ (p.1 : ℝ) ∧ φ p.1 p.2 ≤ ((c : ℝ) : EReal)} with hE
    have hEp : ProgMeasurableSet E G := E_prog G hℓbar hprog δ hδpos _

    set Sec : Ω → Set L.Lvl := fun ω => {j | L.bot ≤ j ∧ (j, ω) ∈ E} with hSec
    have hSecc : ∀ ω, IsClosed (Sec ω) := by
      intro ω
      show IsClosed ({j : L.Lvl | L.bot ≤ j} ∩ ({j : L.Lvl | (ℓbar ω : ℝ) + δ ≤ (j : ℝ)} ∩
        ((fun l => φ l ω) ⁻¹' Iic ((c : ℝ) : EReal))))
      refine (isClosed_le continuous_const continuous_id).inter ?_
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const continuous_subtype_val
      · exact (hlsc ω).isClosed_preimage _
    have hSecb : ∀ ω, BddBelow (Sec ω) := fun ω => ⟨L.bot, fun j hj => hj.1⟩

    set s : Ω → L.Lvl := fun ω => if (Sec ω).Nonempty then sInf (Sec ω) else topL with hs
    have hsmem : ∀ ω, (Sec ω).Nonempty → s ω ∈ Sec ω := fun ω hne => by
      simp only [hs, if_pos hne]
      exact (hSecc ω).csInf_mem hne (hSecb ω)
    have hdeb : ∀ (l : L.Lvl), l ≠ topL →
        {ω | s ω ≤ l} = {ω | debut E L.bot ω ≤ (l : WithTop L.Lvl)} := by
      intro l hl
      have hlt : (l : ℝ) < L.top := lt_of_le_of_ne (le_top' l.2)
        (fun h => hl (Subtype.ext h))
      ext ω
      simp only [mem_setOf_eq, debut, hittingAfter]
      by_cases hne : (Sec ω).Nonempty
      · have hex : ∃ j, L.bot ≤ j ∧ (j, ω) ∈ E := hne
        rw [if_pos hex]
        simp only [hs, if_pos hne, WithTop.coe_le_coe]
        rfl
      · have hex : ¬ ∃ j, L.bot ≤ j ∧ (j, ω) ∈ E := hne
        rw [if_neg hex]
        simp only [hs, if_neg hne, top_le_iff, WithTop.coe_ne_top, iff_false]
        intro h
        have : L.top ≤ (l : ℝ) := h
        linarith
    have hτ : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[G l] A ∧ {ω | s ω ≤ l} =ᵐ[P] A := by
      intro l
      by_cases hl : l = topL
      · refine ⟨univ, MeasurableSet.univ, ?_⟩
        have : {ω | s ω ≤ l} = univ := eq_univ_of_forall fun ω => by
          show s ω ≤ l
          rw [hl]; exact le_top' (s ω).2
        rw [this]
        exact EventuallyEq.rfl
      · rw [hdeb l hl]
        exact debut_ae_measurableSet P G E hEp L.bot l
    obtain ⟨s', hs'stop, hs'eq⟩ := stopLevel_ae_modification G hG P s hτ
    filter_upwards [hs'eq, hstop s' hs'stop] with ω heq hω l hl hφl
    have hne : (Sec ω).Nonempty := ⟨l, bot_le' l, hl, hφl⟩
    obtain ⟨-, h1, h2⟩ := hsmem ω hne
    rw [heq] at hω
    have hlt : ℓbar ω < s ω := by
      show (ℓbar ω : ℝ) < (s ω : ℝ)
      linarith
    rw [hω hlt] at h2
    exact EReal.coe_ne_top _ (top_le_iff.1 h2)
  filter_upwards [ae_all_iff.2 fun c => ae_all_iff.2 fun k => key c k] with ω h l hl
  by_contra hne
  have hlt : (ℓbar ω : ℝ) < l := hl
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  obtain ⟨c, hc⟩ := exists_nat_ge (φ l ω).toReal
  apply h c k l (by linarith)
  by_cases hbot : φ l ω = ⊥
  · rw [hbot]; exact bot_le
  · rw [← EReal.coe_toReal hne hbot]
    exact EReal.coe_le_coe_iff.2 hc

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

def revealLG (S : Setting M L) {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) {C : Set Ω}
    (hC : MeasurableSet C) : Learning S where
  F := revealF S hτ hC
  rc := reveal_rightCont S.G S.G_rc τ C (revealF S hτ hC) (fun _ _ => Iff.rfl)
  finer := G_le_reveal S τ C

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma sup_zSig_iff (H : MeasurableSpace Ω) (hH : H ≤ m0) (Z : Set Ω) (hZ : MeasurableSet[m0] Z)
    (B : Set Ω) :
    MeasurableSet[H ⊔ @zSig Ω m0 Z] B ↔
      MeasurableSet[m0] B ∧ ∃ A, MeasurableSet[H] A ∧ B ∩ Zᶜ = A ∩ Zᶜ := by
  constructor
  · intro hB
    let T : MeasurableSpace Ω :=
      { MeasurableSet' := fun B => MeasurableSet[m0] B ∧ ∃ A, MeasurableSet[H] A ∧ B ∩ Zᶜ = A ∩ Zᶜ
        measurableSet_empty := ⟨@MeasurableSet.empty _ m0, ∅, @MeasurableSet.empty _ H, rfl⟩
        measurableSet_compl := fun B ⟨hB, A, hA, e⟩ => ⟨hB.compl, Aᶜ, hA.compl, by
          ext ω
          have := congrArg (fun X => ω ∈ X) e
          simp only [mem_inter_iff, mem_compl_iff, eq_iff_iff] at this ⊢
          tauto⟩
        measurableSet_iUnion := fun f hf => by
          choose hfm A hA e using hf
          exact ⟨@MeasurableSet.iUnion _ _ m0 _ _ hfm, ⋃ i, A i, @MeasurableSet.iUnion _ _ H _ _ hA, by
            rw [iUnion_inter, iUnion_inter]; exact iUnion_congr e⟩ }
    have hle : H ⊔ @zSig Ω m0 Z ≤ T := sup_le (fun A hA => ⟨hH A hA, A, hA, rfl⟩)
      (MeasurableSpace.generateFrom_le fun B hB => ⟨hB.1, ∅, @MeasurableSet.empty _ H, by
        rw [empty_inter]; exact eq_empty_of_forall_notMem fun ω hω => hω.2 (hB.2 hω.1)⟩)
    exact hle B hB
  · rintro ⟨hB, A, hA, e⟩
    have hZs : MeasurableSet[@zSig Ω m0 Z] Z :=
      MeasurableSpace.measurableSet_generateFrom ⟨hZ, subset_rfl⟩
    have hBZ : MeasurableSet[@zSig Ω m0 Z] (B ∩ Z) :=
      MeasurableSpace.measurableSet_generateFrom ⟨hB.inter hZ, inter_subset_right⟩
    have heq : B = (A ∩ Zᶜ) ∪ (B ∩ Z) := by
      ext ω
      have := congrArg (fun X => ω ∈ X) e
      simp only [mem_inter_iff, mem_compl_iff, eq_iff_iff] at this
      by_cases hz : ω ∈ Z
      · simp [hz]
      · simp only [mem_union, mem_inter_iff, mem_compl_iff, hz, not_false_eq_true, and_true,
          and_false, or_false] at this ⊢
        exact this
    rw [heq]
    exact (((le_sup_left : H ≤ H ⊔ @zSig Ω m0 Z) _ hA).inter
      ((le_sup_right : @zSig Ω m0 Z ≤ H ⊔ @zSig Ω m0 Z) _ hZs.compl)).union
      ((le_sup_right : @zSig Ω m0 Z ≤ H ⊔ @zSig Ω m0 Z) _ hBZ)

lemma meas_of_later (G : Filtration L.Lvl m0)
    (hG : IsRightContinuous G) (l : L.Lvl)
    (hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + ε) (A : Set Ω)
    (hA : ∀ j : L.Lvl, l < j → MeasurableSet[G j] A) : MeasurableSet[G l] A := by
  apply hG l
  simp only [MeasurableSpace.measurableSet_iInf]
  intro ε hε
  obtain ⟨j, hlj, hjε⟩ := hacc ε hε
  exact (le_iSup₂_of_le j ⟨hlj.le, hjε⟩ le_rfl : G j ≤ _) A (hA j hlj)

lemma later_of_rc (F : Filtration L.Lvl m0) (l : L.Lvl)
    (B : Set Ω)
    (hB : MeasurableSet[⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨆ l' : L.Lvl,
      ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l'] B)
    (ε : ℝ) (hε : 0 < ε) (j : L.Lvl)
    (hj : ∀ l' : L.Lvl, l ≤ l' → (l' : ℝ) < l + ε → l' ≤ j) : MeasurableSet[F j] B := by
  have h1 := (iInf₂_le ε hε : (⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨆ l' : L.Lvl,
    ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l') ≤ _) B hB
  have h2 : (⨆ l' : L.Lvl, ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), F l') ≤ F j :=
    iSup₂_le fun l' hl' => F.mono (hj l' hl'.1 hl'.2)
  exact h2 B h1

theorem zmix_rightCont (H : Filtration L.Lvl m0) (hH : IsRightContinuous H) (Z : Set Ω)
    (hZ : MeasurableSet Z) (F : Filtration L.Lvl m0) (hF : ∀ l, F l = H l ⊔ zSig Z) :
    IsRightContinuous F := by
  classical
  intro l B hB
  by_cases hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + ε
  · have hj : ∀ n : ℕ, ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + 1 / ((n : ℝ) + 1) := fun n =>
      hacc _ (by positivity)
    choose j hlj hjε using hj
    have hBj : ∀ n, MeasurableSet[F (j n)] B := fun n =>
      later_of_rc F l B hB ((j n : ℝ) - l) (by have := hlj n; have : (l : ℝ) < j n := this; linarith)
        (j n) (fun l' _ hl' => le_of_lt (show (l' : ℝ) < j n by linarith))
    have hc : ∀ n, MeasurableSet B ∧ ∃ A, MeasurableSet[H (j n)] A ∧ B ∩ Zᶜ = A ∩ Zᶜ := fun n => by
      have := hBj n
      rw [hF] at this
      exact (sup_zSig_iff _ (H.le _) Z hZ B).1 this
    have hBm : MeasurableSet B := (hc 0).1
    choose A hA e using fun n => (hc n).2
    have hev : ∀ x : L.Lvl, l < x → ∃ N, ∀ n ≥ N, j n < x := by
      intro x hx
      have hx' : (l : ℝ) < x := hx
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
      refine ⟨N, fun n hn => ?_⟩
      show (j n : ℝ) < x
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have := hjε n
      linarith
    set D : Set Ω := ⋂ N : ℕ, ⋃ n ≥ N, A n with hD
    have hDm : MeasurableSet[H l] D := by
      refine meas_of_later H hH l hacc _ fun x hx => ?_
      obtain ⟨N1, hN1⟩ := hev x hx
      have heq : (⋂ N : ℕ, ⋃ n ≥ N, A n) = ⋂ N : ℕ, ⋃ n ≥ N + N1, A n := by
        ext ω
        simp only [mem_iInter, mem_iUnion, exists_prop]
        constructor
        · intro h N; exact h (N + N1)
        · intro h N
          obtain ⟨n, hn, hb⟩ := h N
          exact ⟨n, by omega, hb⟩
      rw [hD, heq]
      refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun hn => ?_
      exact H.mono (hN1 n (by omega)).le _ (hA n)
    rw [hF]
    refine (sup_zSig_iff _ (H.le _) Z hZ B).2 ⟨hBm, D, hDm, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_compl_iff, hD, mem_iInter, mem_iUnion, exists_prop]
    have hiff : ∀ n, ω ∉ Z → (ω ∈ B ↔ ω ∈ A n) := fun n hz => by
      have := congrArg (fun X => ω ∈ X) (e n)
      simp only [mem_inter_iff, mem_compl_iff, hz, not_false_eq_true, and_true, eq_iff_iff] at this
      exact this
    constructor
    · rintro ⟨hb, hz⟩
      exact ⟨fun N => ⟨N, le_rfl, (hiff N hz).1 hb⟩, hz⟩
    · rintro ⟨h, hz⟩
      obtain ⟨n, -, hn⟩ := h 0
      exact ⟨(hiff n hz).2 hn, hz⟩
  · push_neg at hacc
    obtain ⟨ε, hε, hfar⟩ := hacc
    exact later_of_rc F l B hB ε hε l (fun l' hll' hl' => by
      rcases eq_or_lt_of_le hll' with h | h
      · exact h.symm.le
      · exact absurd (hfar l' h) (not_le.2 hl'))

def mixRLG (S : Setting M L) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) {Z : Set Ω} (hZ : MeasurableSet Z) : Learning S :=
  ⟨mixRF S hσ hP0 Z,
    zmix_rightCont (revealF S hσ hP0) (revealLG S hσ hP0).rc Z hZ _ (fun _ => rfl),
    fun l => (G_le_reveal S σ P0 l).trans le_sup_left⟩

section mixR
variable {S : Setting M L} {σ : Ω → L.Lvl} {hσ : IsStopLevel S.G σ} {P0 : Set Ω}
  {hP0 : MeasurableSet P0} {Z : Set Ω}

lemma cell_repG {K : Set Ω} (hKZ : K ⊆ Zᶜ)
    (hKP : K ⊆ P0 ∨ Disjoint K P0) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel (mixRF S hσ hP0 Z) ℓ) :
    ∃ τ, IsStopLevel S.G τ ∧ ∀ ω ∈ K, ℓ ω = τ ω := by
  have hc : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[S.G l] A ∧ {ω | ℓ ω ≤ l} =ᶠ[𝓟 K] A := by
    intro l
    obtain ⟨G, hG, e⟩ := mixR_le_cell l hKZ hKP _ (measurableSet_stop_le hℓ l)
    refine ⟨G, hG, ?_⟩
    refine Filter.eventuallyEq_principal.2 fun ω hω => ?_
    have := congrArg (fun X => ω ∈ X) e
    simp only [mem_inter_iff, mem_setOf_eq, hω, and_true, eq_iff_iff] at this
    exact propext this
  obtain ⟨τ, hτ, he⟩ := stopLevel_filter_modification S.G S.G_rc (𝓟 K) ℓ hc
  exact ⟨τ, hτ, fun ω hω => (Filter.eventuallyEq_principal.1 he hω).symm⟩

lemma min_repG {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (mixRF S hσ hP0 Z) ℓ) :
    ∃ g, IsStopLevel S.G g ∧ ∀ ω ∈ Zᶜ, g ω = min (ℓ ω) (σ ω) := by
  have hc : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[S.G l] A ∧
      {ω | min (ℓ ω) (σ ω) ≤ l} =ᶠ[𝓟 Zᶜ] A := by
    intro l
    obtain ⟨G, hG, e⟩ := mixR_le_cell_early (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) l _
      (measurableSet_stop_le hℓ l)
    refine ⟨{ω | σ ω ≤ l} ∪ G, (measurableSet_stop_le hσ l).union hG, ?_⟩
    refine Filter.eventuallyEq_principal.2 fun ω hω => ?_
    have := congrArg (fun X => ω ∈ X) e
    simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff] at this
    show (ω ∈ {ω | min (ℓ ω) (σ ω) ≤ l}) = (ω ∈ ({ω | σ ω ≤ l} ∪ G))
    apply propext
    simp only [mem_setOf_eq, mem_union, min_le_iff]
    by_cases hs : σ ω ≤ l
    · simp [hs]
    · have hl : l < σ ω := lt_of_not_ge hs
      have h2 : ℓ ω ≤ l ↔ ω ∈ G := ⟨fun h => (this.1 ⟨h, hω, hl⟩).1,
        fun h => (this.2 ⟨h, hω, hl⟩).1⟩
      simp [hs, h2]
  obtain ⟨τ, hτ, he⟩ := stopLevel_filter_modification S.G S.G_rc (𝓟 Zᶜ) _ hc
  exact ⟨τ, hτ, fun ω hω => Filter.eventuallyEq_principal.1 he hω⟩

end mixR

lemma lt_mem_stopSigma_right' {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G s] {ω | τ ω < s ω} := by
  obtain ⟨D, hDc, hD⟩ := PathAux.exists_rightDense L
  have key : ∀ i : L.Lvl, MeasurableSet[G i] ({ω | τ ω < s ω} ∩ {ω | s ω ≤ i}) := by
    intro i
    have heq : {ω | τ ω < s ω} ∩ {ω | s ω ≤ i} =
        (⋃ q ∈ D, ⋃ (_ : q ≤ i), ({ω | τ ω ≤ q} ∩ {ω | s ω ≤ q}ᶜ)) ∩ {ω | s ω ≤ i} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_compl_iff, not_le, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (τ ω : ℝ) < s ω := h1
        obtain ⟨q, hq, hτq, hqs⟩ := hD (τ ω) ((s ω : ℝ) - τ ω) (sub_pos.2 h1')
        have hqs' : q < s ω := by show (q : ℝ) < s ω; linarith
        exact ⟨⟨q, hq, hqs'.le.trans h2, hτq, hqs'⟩, h2⟩
      · rintro ⟨⟨q, hq, hqi, hτq, hqs⟩, h2⟩
        exact ⟨lt_of_le_of_lt hτq hqs, h2⟩
    rw [heq]
    refine MeasurableSet.inter ?_ (measurableSet_stop_le hs i)
    refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun hqi => ?_
    exact G.mono hqi _ ((measurableSet_stop_le hτ q).inter (measurableSet_stop_le hs q).compl)
  refine measurableSet_stopSigma_of (le_iSup_F G ⟨L.top, top_mem L⟩ ?_) key
  have := key ⟨L.top, top_mem L⟩
  rwa [show {ω | τ ω < s ω} ∩ {ω | s ω ≤ (⟨L.top, top_mem L⟩ : L.Lvl)} = {ω | τ ω < s ω} from
    inter_eq_left.2 fun ω _ => le_topLvV _] at this

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem sb_mix_geG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
      σ ω ≤ lstar S (mixRLG S hσ hP0 (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set F : Learning S := mixRLG S hσ hP0 hZm with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  obtain ⟨g, hg, hgeq⟩ := min_repG (hP0 := hP0) (hσ := hσ) (Z := Z) hℓsF
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  set W : Set Ω := Zᶜ ∩ {ω | ℓs ω < σ ω} with hWdef
  have hWs : MeasurableSet[stopSigma F.F ℓs] W :=
    (mem_stopSigma_of_all hℓsF hZc).inter (RobustTechReg.lt_mem_stopSigma _ _ _ hℓsF (hFG hσ))
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓbar ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m :=
    isStopLevel_piece2 hℓsF (hFG hτ) hWs (fun ω hω => (le_of_lt hω.2).trans (hσb ω))
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact le_rfl
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  set g' : Ω → L.Lvl := fun ω => if ω ∈ {ω | g ω < σ ω} then g ω else ℓbar ω with hg'def
  have hg' : IsStopLevel S.G g' :=
    isStopLevel_ite_W hg hg hτ (RobustTechReg.lt_mem_stopSigma _ _ _ hg hσ) (fun ω _ => le_rfl)
      (fun ω hω => (le_of_lt hω).trans (hσb ω))
  have hJg' : J M M.v g' ≤ J M M.v ℓbar := by
    have := hℓbar.1.2 g' hg'
    rwa [payVal_eq M hg' hvW, payVal_eq M hτ hvW] at this
  have e1 : (fun ω => rv M M.v m ω - rv M M.v ℓs ω) =
      Zᶜ.indicator (fun ω => rv M M.v ℓbar ω - rv M M.v g' ω) := by
    funext ω
    by_cases hz : ω ∈ Zᶜ
    · rw [indicator_of_mem hz]
      by_cases hlt : ℓs ω < σ ω
      · have hW : ω ∈ W := ⟨hz, hlt⟩
        have hgω : g ω = ℓs ω := by rw [hgeq ω hz]; exact min_eq_left hlt.le
        have hg'ω : g' ω = ℓs ω := by
          simp only [hg'def, mem_setOf_eq, hgω, if_pos hlt]
        simp only [rv, hmdef, if_pos hW, hg'ω]
      · have hW : ω ∉ W := fun h => hlt h.2
        have hgω : g ω = σ ω := by rw [hgeq ω hz]; exact min_eq_right (not_lt.1 hlt)
        have hg'ω : g' ω = ℓbar ω := by
          simp only [hg'def, mem_setOf_eq, hgω, lt_irrefl, if_false]
        simp only [rv, hmdef, if_neg hW, hg'ω, sub_self]
    · rw [indicator_of_notMem hz]
      have hW : ω ∉ W := fun h => hz h.1
      simp only [rv, hmdef, if_neg hW, sub_self]
  have hIm := integrable_rv M hvW (measurable_stop hm)
  have hIs := integrable_rv M hvW (measurable_stop hℓsF)
  have hIb := integrable_rv M hvW (measurable_stop hτ)
  have hIg := integrable_rv M hvW (measurable_stop hg')
  have hc := integral_compl_xi S hξ hmap hind
    (f := fun ω => rv M M.v ℓbar ω - rv M M.v g' ω)
    ((measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hg'))) (hIb.sub hIg) h0 h1
  rw [← hZdef] at hc
  have key : J M M.v m - J M M.v ℓs = (1 - ε) * (J M M.v ℓbar - J M M.v g') := by
    unfold J
    rw [← integral_sub hIm hIs, e1, hc, integral_sub hIb hIg]
  have hge : J M M.v ℓs ≤ J M M.v m := by nlinarith
  have hmopt : IsOpt S F M.v (sandbox ℓbar) m := ⟨hm, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans (by
    rw [hobj ℓs hℓsF hble, hobj m hm hmb]; exact EReal.coe_le_coe_iff.2 hge)⟩
  filter_upwards [hL.2 m hmopt] with ω h hξω
  by_contra hlt
  have hW : ω ∈ W := ⟨fun hz => (not_lt.2 hξω) hz, lt_of_not_ge hlt⟩
  simp only [hmdef, if_pos hW] at h
  exact absurd (lt_of_le_of_lt h (lt_of_not_ge hlt)) (not_lt.2 (hσb ω))

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma eExp_negphi_topG {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {c ρ : Ω → L.Lvl} (hcm : Measurable (fun ω => φ (c ω) ω))
    (hρ : IsStopLevel S.G ρ) (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    (hcρ : ∀ᵐ ω ∂M.P, φ (c ω) ω = ⊥ ∨ φ (c ω) ω = φ (ρ ω) ω)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) :
    eExp M.P (fun ω => -φ (c ω) ω) = ⊤ := by
  classical
  set B : Ω → ℝ := fun ω => |(φ (ρ ω) ω).toReal|
  have hB : Integrable B M.P :=
    (memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨ρ, hρ⟩)).abs
  have hneg : ∫⁻ ω, (-(-φ (c ω) ω)).toENNReal ∂M.P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hρf, hcρ] with ω hω hc
    simp only [neg_neg]
    rcases hc with hc | hc
    · rw [hc]; simp
    · rw [hc]
      induction h : φ (ρ ω) ω using EReal.rec with
      | bot => simp
      | top => exact absurd h hω
      | coe x =>
        rw [EReal.real_coe_toENNReal]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [B, h, EReal.toReal_coe]
        exact le_abs_self x
  have hpos : ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P = ⊤ := by
    have hDm : MeasurableSet {ω | φ (c ω) ω = ⊥} := hcm (measurableSet_singleton ⊥)
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * M.P {ω | φ (c ω) ω = ⊥} := (ENNReal.top_mul hbot).symm
      _ = ∫⁻ ω, {ω | φ (c ω) ω = ⊥}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂M.P :=
          (lintegral_indicator_const hDm _).symm
      _ ≤ ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | φ (c ω) ω = ⊥}
        · rw [Set.indicator_of_mem hω]; simp only [mem_setOf_eq] at hω; rw [hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  unfold eExp
  rw [if_neg hneg, hpos, ← EReal.coe_ennreal_toReal hneg, EReal.coe_ennreal_top, EReal.top_sub_coe]

lemma agentObj_topG {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c ρ : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) (hρ : IsStopLevel S.G ρ) (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    (hcρ : ∀ᵐ ω ∂M.P, φ (c ω) ω = ⊥ ∨ φ (c ω) ω = φ (ρ ω) ω)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) : agentObj S F u φ c = ⊤ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm, eExp_negphi_topG hφ.1 hcm hρ hρf hcρ hbot, EReal.coe_add_top]

lemma stop_of_G {S : Setting M L} (F : Learning S) {ρ : Ω → L.Lvl} (hρ : IsStopLevel S.G ρ) :
    IsStopLevel F.F ρ :=
  isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρ i)

open Classical in

theorem mix_regimeG {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Learning S}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl} (hℓ : IsContLStar S F u φ h ℓ)
    {ρ : Ω → L.Lvl} (hρ : IsStopLevel S.G ρ) (hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω)
    (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) :
    (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧ (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set A : Set Ω := {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} with hAdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    (measurableSet_le (measurable_stop_G hh) (measurable_stop_G ht)).inter
      (phi_stop_meas_G hφ.2.1 ht (measurableSet_singleton ⊥))
  have hAMg := set_Mg S hAG
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  have htm := measurable_stop ht
  have hρm := measurable_stop hρ
  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos htb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind hAMg (by linarith) (by linarith)
  have hA1pos : M.P (A ∩ Z1) ≠ 0 := by
    intro h0
    have : M.P.real (A ∩ Z1) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hA1] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  have hZ1Z : Z1 ⊆ Z := fun ω (h' : ξ ω < ε / 2) => show ξ ω < ε by linarith
  let c : Ω → L.Lvl := fun ω =>
    if ω ∈ Z then (if ω ∈ A ∩ Z1 then t ω else ρ ω) else ρ ω
  have hcF : IsStopLevel F.F c :=
    isStopLevel_pasteZ hZF hZm (Measurable.ite (hAm.inter hZ1m) htm hρm) (stop_of_G F hρ)
  have hch : ∀ᵐ ω ∂M.P, h ω ≤ c ω := by
    filter_upwards [hρh] with ω h2
    simp only [c]; split_ifs with hz ha
    · exact ha.1.1
    · exact h2
    · exact h2
  have hctop : agentObj S F u φ c = ⊤ := by
    refine agentObj_topG hφ F hu hcF hρ hρf (ae_of_all _ fun ω => ?_) ?_
    · simp only [c]; split_ifs with hz ha
      · exact Or.inl ha.1.2
      · exact Or.inr rfl
      · exact Or.inr rfl
    · refine fun h0 => hA1pos (measure_mono_null (fun ω hω => ?_) h0)
      have hz : ω ∈ Z := hZ1Z hω.2
      simp only [c, mem_setOf_eq, if_pos hz, if_pos hω]
      exact hω.1.2
  have hl1 : ∀ᵐ ω ∂M.P, c ω ≤ ℓ ω :=
    hℓ.2 _ ⟨hcF, hch, fun ℓ' _ _ => by rw [hctop]; exact le_top⟩
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hctop ▸ hℓ.1.2.2 _ hcF hch)
  have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)
  refine ⟨hfin', ?_⟩
  filter_upwards [hl1] with ω h1 hz
  have hz' : ω ∉ Z := fun h' => absurd h' (not_lt.2 hz)
  simp only [c, if_neg hz'] at h1
  exact h1

lemma null_of_good_off_Z (S : Setting M L) (hp0 : 0 < M.prior) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {A : Set Ω} (hA : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A)
    (hn : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 1 → ω ∉ A) : M.P A = 0 := by
  by_contra hne
  apply pos_good hp0 (Gtop_le_top' S _ hA) hne
  refine null_of_off_Z S hξ hmap hind
    ((set_Mg S hA).inter (θ_meas_Mg S (measurableSet_singleton 1))) h0.le h1 ?_
  filter_upwards [hn] with ω hω hz hc
  exact hω hz hc.2 hc.1

theorem contLStar_top_of_NF {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hp0 : 0 < M.prior) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hNF : ∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
      ¬ ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) {P0 : Set Ω} (hP0 : MeasurableSet P0)
    (hP0θ : ∀ ω ∈ P0, M.θ ω ≠ 1) {u : StatePayoff} {ℓ : Ω → L.Lvl}
    (hℓ : IsContLStar S (mixRLG S hσ hP0 (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε}))
      u φ h ℓ) :
    ∀ᵐ ω ∂M.P, ℓ ω = ⟨L.top, top_mem L⟩ := by
  classical
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set F : Learning S := mixRLG S hσ hP0 (hξ measurableSet_Iio : MeasurableSet Z) with hFdef
  set topL : L.Lvl := ⟨L.top, top_mem L⟩

  have hbot : ∀ ℓ' : Ω → L.Lvl, IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      agentObj S F u φ ℓ' = ⊥ := by
    intro ℓ' hℓ' hℓ'h
    by_contra hne
    have hft := ae_ne_top_of_obj hφ F u hℓ' hne
    obtain ⟨τ, hτ, hτe⟩ := cell_repG (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z)
      (K := Zᶜ ∩ {ω | M.θ ω = 1}) inter_subset_left
      (Or.inr (Set.disjoint_left.2 fun ω hω hP => hP0θ ω hP hω.2)) hℓ'
    set ρ : Ω → L.Lvl := fun ω => max (τ ω) (h ω) with hρdef
    have hρ : IsStopLevel S.G ρ := isStopLevel_max hτ hh
    apply hNF ρ hρ (ae_of_all _ fun ω => le_max_right _ _)
    have hT : MeasurableSet[S.G topL] {ω | φ (ρ ω) ω = ⊤} :=
      phi_stop_meas_G hφ.2.1 hρ (measurableSet_singleton ⊤)
    have h0' := null_of_good_off_Z S hp0 hξ hmap hind h0 h1 hT (by
      filter_upwards [hft, hℓ'h] with ω e1 e2 hz hθ hc
      have hK : ω ∈ Zᶜ ∩ {ω | M.θ ω = 1} := ⟨fun h' => (not_lt.2 hz) h', hθ⟩
      have : ρ ω = ℓ' ω := by
        simp only [hρdef]; rw [← hτe ω hK]; exact max_eq_left e2
      apply e1; rw [← this]; exact hc)
    rw [measure_eq_zero_iff_ae_notMem] at h0'
    exact h0'
  have htopF : IsStopLevel F.F (fun _ => topL) := isStopLevel_const _ _
  have hopt : IsContOpt S F u φ h (fun _ => topL) :=
    ⟨htopF, ae_of_all _ fun ω => le_topLvV _, fun ℓ' hℓ' hℓ'h => by
      rw [hbot ℓ' hℓ' hℓ'h]; exact bot_le⟩
  filter_upwards [hℓ.2 _ hopt] with ω hω
  exact le_antisymm (le_topLvV _) hω

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem kappaG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    {ρ : Ω → L.Lvl} (hρ : IsStopLevel S.G ρ) (hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω)
    (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ κ : Ω → L.Lvl, IsStopLevel S.G κ ∧ (∀ ω, h ω ≤ κ ω) ∧ (∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤) ∧
      (∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
        (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ κ ω) ∧
      (∀ᵐ ω ∂M.P, ε ≤ ξ ω → contLStar S (mixRLG S hℓbar.1.1 MeasurableSet.empty
        (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω = κ ω) := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set F : Learning S := mixRLG S hτ MeasurableSet.empty hZm with hFdef
  have hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ Z → MeasurableSet[F.F l] B :=
    fun l B hB hBZ => mixR_sub (hσ := hτ) (hP0 := MeasurableSet.empty) l hB hBZ
  have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have reg := mix_regimeG hφ hh ht htb hξ hmap hind hε0 hε1.le hZF hvW hℓ hρ hρh hρf
  obtain ⟨τ, hτG, hτe⟩ := cell_repG (S := S) (hσ := hτ) (hP0 := MeasurableSet.empty) (Z := Z)
    (K := Zᶜ) subset_rfl (Or.inr (disjoint_empty _)) hℓ.1.1
  have hMg : ∀ {B : Set Ω}, MeasurableSet[S.G ⟨L.top, top_mem L⟩] B → MeasurableSet[MgS S] B :=
    fun hB => set_Mg S hB
  have hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    have hB := hMg (phi_stop_meas_G hφ.2.1 hτG (measurableSet_singleton ⊤))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [reg.1] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; apply h1; rw [hτe ω hz']; exact hc)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  have hτh : ∀ᵐ ω ∂M.P, h ω ≤ τ ω := by
    have hB := hMg (measurableSet_lt (measurable_stop_G hτG) (measurable_stop_G hh))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [hℓ.1.2.1] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; rw [hτe ω hz'] at h1; exact absurd hc (not_lt.2 h1))
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω
    simpa only [mem_setOf_eq, not_lt] using hω
  refine ⟨fun ω => max (τ ω) (h ω), isStopLevel_max hτG hh, fun ω => le_max_right _ _, ?_, ?_, ?_⟩
  · filter_upwards [hτf, hτh] with ω h1 h2
    rw [max_eq_left h2]; exact h1
  · intro ρ' hρ' hρ'h hρ'f
    have hle := (mix_regimeG hφ hh ht htb hξ hmap hind hε0 hε1.le hZF hvW hℓ hρ' hρ'h hρ'f).2
    have hB := hMg (measurableSet_lt (measurable_stop_G hτG) (measurable_stop_G hρ'))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [hle] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; have h2 := h1 hz; rw [hτe ω hz'] at h2; exact absurd hc (not_lt.2 h2))
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω
    simp only [mem_setOf_eq, not_lt] at hω
    exact hω.trans (le_max_left _ _)
  · filter_upwards [hτh] with ω h1 hz
    have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
    show ℓ' ω = _
    rw [hτe ω hz', max_eq_left h1]

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma le_mem_stopSigmaG {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω ≤ s ω} := by
  have e : {ω | τ ω ≤ s ω} = {ω | s ω < τ ω}ᶜ := by ext ω; simp
  rw [e]; exact (lt_mem_stopSigma_right' hs hτ).compl

lemma eq_mem_stopSigmaG {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω = s ω} := by
  have e : {ω | τ ω = s ω} = {ω | τ ω ≤ s ω} \ {ω | τ ω < s ω} := by
    ext ω; simp only [mem_setOf_eq, mem_diff, not_lt]
    exact ⟨fun h => ⟨h.le, h.symm.le⟩, fun h => le_antisymm h.1 h.2⟩
  rw [e]; exact (le_mem_stopSigmaG hτ hs).diff (RobustTechReg.lt_mem_stopSigma _ _ _ hτ hs)

lemma dom_rv_sG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω) :
    ∫ ω in A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω},
        rv M M.v (lstar S F M.v (sandbox ℓbar)) ω ∂M.P ≤
      ∫ ω in A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω},
        rv M M.v (contLStar S F M.v φ h) ω ∂M.P := by
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hE : MeasurableSet[stopSigma F.F h] {ω | ℓs ω = h ω} :=
    stopSigma_of_eq_on hℓsF (eq_mem_stopSigmaG hℓsF hhF) fun ω hω => hω.symm
  have hAE := hAF.inter hE
  have hAEs : MeasurableSet[stopSigma F.F ℓs] (A ∩ {ω | ℓs ω = h ω}) :=
    stopSigma_of_eq_on hhF hAE fun ω hω => hω.2
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] ((A ∩ {ω | ℓs ω = h ω}) ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hAE
  have hB2ae : ((A ∩ {ω | ℓs ω = h ω}) ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P]
      (A ∩ {ω | ℓs ω = h ω} : Set Ω) := by
    filter_upwards [hℓ'h] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have hd := hW F M.v (v_prefs M) A hA
  simp only [stopEvent] at hd
  rw [← hℓsdef, ← hℓ'def] at hd
  have L1 : ∫ ω in A ∩ {ω | ℓs ω = h ω}, princRV M F.F ℓs ω ∂M.P =
      ∫ ω in A ∩ {ω | ℓs ω = h ω}, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    exact setIntegral_ind_belief M hℓsF hvW hAEs
  have L2 : ∫ ω in A ∩ {ω | ℓs ω = h ω}, princRV M F.F ℓ' ω ∂M.P =
      ∫ ω in A ∩ {ω | ℓs ω = h ω}, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  rw [L1, L2] at hd
  exact hd

lemma dom_eps_sG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    (hAZ : ∀ᵐ ω ∂M.P, ω ∈ A → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω) :
    ∫ ω, (A ∩ {ω | ξ ω < ε}ᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
      rv M M.v (contLStar S F M.v φ h) ω) ω ∂M.P ≤ 2 * C * ε := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAm : MeasurableSet A := stopSigma_le _ _ _ hA
  set E : Set Ω := {ω | ℓs ω = h ω} with hEdef
  have hEm : MeasurableSet E := stopSigma_le _ _ _ (eq_mem_stopSigmaG hℓsF hhF)
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set D : Ω → ℝ := fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω with hDdef
  have hDi : Integrable D M.P :=
    (integrable_rv M hvW (measurable_stop hℓsF)).sub (integrable_rv M hvW (measurable_stop hℓ'F))
  have hd := dom_rv_sG hτ hh hW F hA hℓ'F hℓ'h
  rw [← hℓsdef, ← hℓ'def] at hd
  have hd0 : ∫ ω, (A ∩ E).indicator D ω ∂M.P ≤ 0 := by
    rw [integral_indicator (hAm.inter hEm)]
    simp only [hDdef]
    rw [integral_sub ((integrable_rv M hvW (measurable_stop hℓsF)).integrableOn)
      ((integrable_rv M hvW (measurable_stop hℓ'F)).integrableOn)]
    linarith
  have hsplit : (A ∩ E).indicator D = fun ω =>
      ((A ∩ E) ∩ Zᶜ).indicator D ω + ((A ∩ E) ∩ Z).indicator D ω := by
    funext ω
    by_cases hz : ω ∈ Z
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
  have hI1 : Integrable (((A ∩ E) ∩ Zᶜ).indicator D) M.P :=
    hDi.indicator ((hAm.inter hEm).inter hZm.compl)
  have hI2 : Integrable (((A ∩ E) ∩ Z).indicator D) M.P := hDi.indicator ((hAm.inter hEm).inter hZm)
  rw [hsplit, integral_add hI1 hI2] at hd0
  have hZpart : -(2 * C * ε) ≤ ∫ ω, ((A ∩ E) ∩ Z).indicator D ω ∂M.P := by
    have hb : ∀ ω, -(Z.indicator (fun _ => 2 * C) ω) ≤ ((A ∩ E) ∩ Z).indicator D ω := by
      intro ω
      by_cases hz : ω ∈ Z
      · rw [indicator_of_mem hz]
        by_cases ha : ω ∈ (A ∩ E) ∩ Z
        · rw [indicator_of_mem ha]
          have := hC ℓs ω; have := hC ℓ' ω
          simp only [hDdef]
          rw [abs_le] at *; linarith
        · rw [indicator_of_notMem ha]
          have := hC ℓs ω; have := abs_nonneg (rv M M.v ℓs ω); linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]; simp
    have hint := integral_mono ((integrable_const (2 * C)).indicator hZm).neg hI2 hb
    simp only [Pi.neg_apply] at hint
    rw [integral_neg, integral_indicator_const _ hZm, realMeas_xi M hξ hmap h0 h1] at hint
    simp only [smul_eq_mul] at hint
    linarith
  have hae : (A ∩ Zᶜ).indicator D =ᵐ[M.P] ((A ∩ E) ∩ Zᶜ).indicator D := by
    filter_upwards [hAZ] with ω hω
    by_cases ha : ω ∈ A ∩ Zᶜ
    · have hE : ω ∈ E := hω ha.1 (not_lt.1 ha.2)
      rw [indicator_of_mem ha, indicator_of_mem (show ω ∈ (A ∩ E) ∩ Zᶜ from ⟨⟨ha.1, hE⟩, ha.2⟩)]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun h' => ha ⟨h'.1.1, h'.2⟩)]
  rw [integral_congr_ae hae]
  linarith

lemma dom_eps_s0G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    :
    ∫ ω, ((A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ {ω | ξ ω < ε}ᶜ).indicator
      (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
      rv M M.v (contLStar S F M.v φ h) ω) ω ∂M.P ≤ 2 * C * ε := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAm : MeasurableSet A := stopSigma_le _ _ _ hA
  set E : Set Ω := {ω | ℓs ω = h ω} with hEdef
  have hEm : MeasurableSet E := stopSigma_le _ _ _ (eq_mem_stopSigmaG hℓsF hhF)
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set D : Ω → ℝ := fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω with hDdef
  have hDi : Integrable D M.P :=
    (integrable_rv M hvW (measurable_stop hℓsF)).sub (integrable_rv M hvW (measurable_stop hℓ'F))
  have hd := dom_rv_sG hτ hh hW F hA hℓ'F hℓ'h
  rw [← hℓsdef, ← hℓ'def] at hd
  have hd0 : ∫ ω, (A ∩ E).indicator D ω ∂M.P ≤ 0 := by
    rw [integral_indicator (hAm.inter hEm)]
    simp only [hDdef]
    rw [integral_sub ((integrable_rv M hvW (measurable_stop hℓsF)).integrableOn)
      ((integrable_rv M hvW (measurable_stop hℓ'F)).integrableOn)]
    linarith
  have hsplit : (A ∩ E).indicator D = fun ω =>
      ((A ∩ E) ∩ Zᶜ).indicator D ω + ((A ∩ E) ∩ Z).indicator D ω := by
    funext ω
    by_cases hz : ω ∈ Z
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
  have hI1 : Integrable (((A ∩ E) ∩ Zᶜ).indicator D) M.P :=
    hDi.indicator ((hAm.inter hEm).inter hZm.compl)
  have hI2 : Integrable (((A ∩ E) ∩ Z).indicator D) M.P := hDi.indicator ((hAm.inter hEm).inter hZm)
  rw [hsplit, integral_add hI1 hI2] at hd0
  have hZpart : -(2 * C * ε) ≤ ∫ ω, ((A ∩ E) ∩ Z).indicator D ω ∂M.P := by
    have hb : ∀ ω, -(Z.indicator (fun _ => 2 * C) ω) ≤ ((A ∩ E) ∩ Z).indicator D ω := by
      intro ω
      by_cases hz : ω ∈ Z
      · rw [indicator_of_mem hz]
        by_cases ha : ω ∈ (A ∩ E) ∩ Z
        · rw [indicator_of_mem ha]
          have := hC ℓs ω; have := hC ℓ' ω
          simp only [hDdef]
          rw [abs_le] at *; linarith
        · rw [indicator_of_notMem ha]
          have := hC ℓs ω; have := abs_nonneg (rv M M.v ℓs ω); linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]; simp
    have hint := integral_mono ((integrable_const (2 * C)).indicator hZm).neg hI2 hb
    simp only [Pi.neg_apply] at hint
    rw [integral_neg, integral_indicator_const _ hZm, realMeas_xi M hξ hmap h0 h1] at hint
    simp only [smul_eq_mul] at hint
    linarith
  linarith

theorem sb_mix_goodG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) (hP0Mg : MeasurableSet[MgS S] P0)
    (hP0θ : ∀ ω ∈ P0, M.θ ω = 0) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∉ P0 →
      ℓbar ω ≤ lstar S (mixRLG S hσ hP0 (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set F : Learning S := mixRLG S hσ hP0 hZm with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  have hsb := sb_mix_geG hℓbar hσ hσb hP0 hξ hmap hind h0 h1
  obtain ⟨τs, hτs, hτse⟩ := cell_repG (hσ := hσ) (hP0 := hP0) (Z := Z)
    (K := Zᶜ ∩ P0ᶜ) inter_subset_left
    (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓsF
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  have hP0σ : MeasurableSet[stopSigma F.F σ] P0 := by
    refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
      (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) i)
    have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) topL
    rwa [show P0 ∩ {ω | σ ω ≤ topL} = P0 from
      inter_eq_left.2 fun ω _ => le_topLvV _] at this
  set W : Set Ω := (Zᶜ ∩ (P0ᶜ ∩ {ω | σ ω ≤ ℓs ω})) ∩ {ω | ℓs ω < ℓbar ω} with hWdef
  have hWs : MeasurableSet[stopSigma F.F ℓs] W :=
    ((mem_stopSigma_of_all hℓsF hZc).inter
      (measurableSet_stopSigma_inter_le' (hFG hσ) hℓsF hP0σ.compl)).inter
      (RobustTechReg.lt_mem_stopSigma _ _ _ hℓsF (hFG hτ))
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓbar ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m := isStopLevel_piece2 hℓsF (hFG hτ) hWs (fun ω hω => le_of_lt hω.2)
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact le_rfl
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  set g' : Ω → L.Lvl := fun ω => if ω ∈ {ω | τs ω < ℓbar ω} then τs ω else ℓbar ω with hg'def
  have hg' : IsStopLevel S.G g' :=
    isStopLevel_ite_W hτs hτs hτ (RobustTechReg.lt_mem_stopSigma _ _ _ hτs hτ) (fun ω _ => le_rfl)
      (fun ω hω => le_of_lt hω)
  have hJg' : J M M.v g' ≤ J M M.v ℓbar := by
    have := hℓbar.1.2 g' hg'
    rwa [payVal_eq M hg' hvW, payVal_eq M hτ hvW] at this
  set f : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v g' ω with hfdef
  have e1 : (fun ω => rv M M.v m ω - rv M M.v ℓs ω) =ᵐ[M.P] Zᶜ.indicator (P0ᶜ.indicator f) := by
    filter_upwards [hsb] with ω hs
    by_cases hz : ω ∈ Zᶜ
    · have hz' : ε ≤ ξ ω := not_lt.1 hz
      rw [indicator_of_mem hz]
      by_cases hp : ω ∈ P0
      · have hW : ω ∉ W := fun h => h.1.2.1 hp
        rw [indicator_of_notMem (show ω ∉ P0ᶜ from fun h => h hp)]
        simp only [rv, hmdef, if_neg hW, sub_self]
      · rw [indicator_of_mem (show ω ∈ P0ᶜ from hp)]
        have hτω : ℓs ω = τs ω := hτse ω ⟨hz, hp⟩
        by_cases hlt : ℓs ω < ℓbar ω
        · have hW : ω ∈ W := ⟨⟨hz, hp, hs hz'⟩, hlt⟩
          have hlt' : τs ω < ℓbar ω := hτω ▸ hlt
          have hg'ω : g' ω = ℓs ω := by
            simp only [hg'def, mem_setOf_eq, if_pos hlt', hτω]
          simp only [hfdef, rv, hmdef, if_pos hW, hg'ω]
        · have hW : ω ∉ W := fun h => hlt h.2
          have hlt' : ¬ τs ω < ℓbar ω := hτω ▸ hlt
          have hg'ω : g' ω = ℓbar ω := by
            simp only [hg'def, mem_setOf_eq, if_neg hlt']
          simp only [hfdef, rv, hmdef, if_neg hW, hg'ω, sub_self]
    · rw [indicator_of_notMem hz]
      have hW : ω ∉ W := fun h => hz h.1.1
      simp only [rv, hmdef, if_neg hW, sub_self]
  have hIm := integrable_rv M hvW (measurable_stop hm)
  have hIs := integrable_rv M hvW (measurable_stop hℓsF)
  have hIb := integrable_rv M hvW (measurable_stop hτ)
  have hIg := integrable_rv M hvW (measurable_stop hg')
  have hfi : Integrable f M.P := hIb.sub hIg
  have hfMg : Measurable[MgS S] f :=
    (measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hg'))
  have hc := integral_compl_xi S hξ hmap hind (f := P0ᶜ.indicator f)
    (Measurable.indicator (m := MgS S) hfMg hP0Mg.compl) (hfi.indicator hP0.compl) h0 h1
  rw [← hZdef] at hc
  have hpos : ∫ ω, f ω ∂M.P ≤ ∫ ω, P0ᶜ.indicator f ω ∂M.P := by
    refine integral_mono hfi (hfi.indicator hP0.compl) fun ω => ?_
    by_cases hp : ω ∈ P0
    · rw [indicator_of_notMem (show ω ∉ P0ᶜ from fun h => h hp)]
      have hθ := hP0θ ω hp
      have hg'b : g' ω ≤ ℓbar ω := by
        simp only [hg'def, mem_setOf_eq]; split_ifs with hl
        · exact le_of_lt hl
        · exact le_rfl
      simp only [hfdef, rv_zero M.v hθ]
      linarith [bad_le M.hv hg'b]
    · rw [indicator_of_mem (show ω ∈ P0ᶜ from hp)]
  have hf0 : 0 ≤ ∫ ω, f ω ∂M.P := by
    simp only [hfdef]; rw [integral_sub hIb hIg]; unfold J at hJg'; linarith
  have key : J M M.v m - J M M.v ℓs = (1 - ε) * ∫ ω, P0ᶜ.indicator f ω ∂M.P := by
    unfold J
    rw [← integral_sub hIm hIs, integral_congr_ae e1, hc]
  have hge : J M M.v ℓs ≤ J M M.v m := by
    have := mul_nonneg (sub_nonneg.2 h1) (hf0.trans hpos); linarith
  have hmopt : IsOpt S F M.v (sandbox ℓbar) m := ⟨hm, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans (by
    rw [hobj ℓs hℓsF hble, hobj m hm hmb]; exact EReal.coe_le_coe_iff.2 hge)⟩
  filter_upwards [hL.2 m hmopt, hsb] with ω h hs hz hp
  by_contra hlt
  have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
  have hW : ω ∈ W := ⟨⟨hz', hp, hs hz⟩, lt_of_not_ge hlt⟩
  simp only [hmdef, if_pos hW] at h
  exact hlt h

theorem sb_mix_badG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) (hP0θ : ∀ ω ∈ P0, M.θ ω = 0) (Z : Set Ω)
    (hZm : MeasurableSet Z) :
    ∀ᵐ ω ∂M.P, ω ∉ Z → ω ∈ P0 →
      lstar S (mixRLG S hσ hP0 hZm) M.v (sandbox ℓbar) ω ≤ σ ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set F : Learning S := mixRLG S hσ hP0 hZm with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  have hP0σ : MeasurableSet[stopSigma F.F σ] P0 := by
    refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
      (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) i)
    have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) topL
    rwa [show P0 ∩ {ω | σ ω ≤ topL} = P0 from
      inter_eq_left.2 fun ω _ => le_topLvV _] at this
  set W : Set Ω := (Zᶜ ∩ P0) ∩ {ω | σ ω ≤ ℓs ω} with hWdef
  have hWσ : MeasurableSet[stopSigma F.F σ] W :=
    ((mem_stopSigma_of_all (hFG hσ) hZc).inter hP0σ).inter (le_mem_stopSigmaG (hFG hσ) hℓsF)
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWσ
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then σ ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m :=
    isStopLevel_ite_W (hFG hσ) (hFG hσ) hℓsF hWσ (fun _ _ => le_rfl) (fun ω hω => hω.2)
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact hσb ω
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  have hJd := J_diff_C M hvW (measurable_stop hm) (measurable_stop hℓsF) (C := W) (ℓ1' := σ)
    (ℓ2' := ℓs) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hopt := hL.1.2 m hm
  rw [hobj m hm hmb, hobj ℓs hℓsF hble, EReal.coe_le_coe_iff] at hopt
  set W2 : Set Ω := W ∩ {ω | σ ω < ℓs ω} with hW2def
  have hW2m : MeasurableSet W2 :=
    hWm.inter (measurableSet_lt (measurable_stop hσ) (measurable_stop hℓsF))
  set f : Ω → ℝ := fun ω => rv M M.v σ ω - rv M M.v ℓs ω with hfdef
  have hfi : Integrable f M.P :=
    (integrable_rv M hvW (measurable_stop hσ)).sub (integrable_rv M hvW (measurable_stop hℓsF))
  have hWW2 : W.indicator f = W2.indicator f := by
    funext ω
    by_cases hw : ω ∈ W
    · by_cases hw2 : ω ∈ W2
      · rw [indicator_of_mem hw, indicator_of_mem hw2]
      · rw [indicator_of_mem hw, indicator_of_notMem hw2]
        have heq : σ ω = ℓs ω := le_antisymm hw.2 (not_lt.1 fun h => hw2 ⟨hw, h⟩)
        simp only [hfdef, rv, heq, sub_self]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw h.1)]
  have h00 : M.P W2 = 0 := by
    refine null_of_pos_setIntegral_nonpos hW2m hfi.integrableOn
      (ae_of_all _ fun ω hω => ?_) ?_
    · have hθ := hP0θ ω hω.1.1.2
      simp only [hfdef, rv_zero M.v hθ]
      exact sub_pos.2 (bad_lt M.hv hω.2)
    · rw [← integral_indicator hW2m, ← hWW2]
      have : ∫ ω, W.indicator f ω ∂M.P = J M M.v m - J M M.v ℓs := hJd.symm
      linarith
  rw [measure_eq_zero_iff_ae_notMem] at h00
  filter_upwards [h00] with ω hω hz hp
  by_contra hlt
  have hlt' : σ ω < ℓs ω := lt_of_not_ge hlt
  exact hω ⟨⟨⟨hz, hp⟩, le_of_lt hlt'⟩, hlt'⟩

theorem stop_noDom_of_eqG {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (heqA : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, lstar S F u (sandbox ℓbar) ω = h ω →
        contLStar S F u φ h ω = h ω) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  classical
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hvW := contW_of_principal L M.hv
  have hτ := hℓbar.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hLb.1.1
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have heq := heqA hW F u hu
  set B : Set Ω := A ∩ {ω | h ω = ℓs ω} with hBdef
  have eB : A ∩ stopEvent S (sandbox ℓbar) h F u = B := by
    ext ω; simp only [stopEvent, mem_inter_iff, mem_setOf_eq, hBdef]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [eB] at hlt
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hBh : MeasurableSet[stopSigma F.F h] B := hAF.inter (eq_mem_stopSigmaG hhF hℓsF)
  have hBs : MeasurableSet[stopSigma F.F ℓs] B := stopSigma_of_eq_on hhF hBh fun ω hω => hω.2.symm
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  have L1 : ∫ ω in B, princRV M F.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓsF hvW hBs
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hBh
  have hB2ae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρ.1.2.1] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M F.F ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  have L3 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hBm ?_
    filter_upwards [heq] with ω h1 hω
    have e1 : ℓ' ω = h ω := h1 hω.2.symm
    simp only [rv]; rw [e1, hω.2]
  rw [L1, L2, L3] at hlt
  exact lt_irrefl _ hlt

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma eExp_negphi_topF {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {c ρ : Ω → L.Lvl} (hcm : Measurable (fun ω => φ (c ω) ω))
    {Bd : Ω → ℝ} (hBd : Integrable Bd M.P) (hρB : ∀ᵐ ω ∂M.P, |(φ (ρ ω) ω).toReal| ≤ Bd ω)
    (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    (hcρ : ∀ᵐ ω ∂M.P, φ (c ω) ω = ⊥ ∨ φ (c ω) ω = φ (ρ ω) ω)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) :
    eExp M.P (fun ω => -φ (c ω) ω) = ⊤ := by
  classical
  have hneg : ∫⁻ ω, (-(-φ (c ω) ω)).toENNReal ∂M.P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hBd.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hρf, hcρ, hρB] with ω hω hc hb
    simp only [neg_neg]
    rcases hc with hc | hc
    · rw [hc]; simp
    · rw [hc]
      induction h : φ (ρ ω) ω using EReal.rec with
      | bot => simp
      | top => exact absurd h hω
      | coe x =>
        rw [EReal.real_coe_toENNReal]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [h, EReal.toReal_coe] at hb ⊢
        exact (le_abs_self x).trans hb
  have hpos : ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P = ⊤ := by
    have hDm : MeasurableSet {ω | φ (c ω) ω = ⊥} := hcm (measurableSet_singleton ⊥)
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * M.P {ω | φ (c ω) ω = ⊥} := (ENNReal.top_mul hbot).symm
      _ = ∫⁻ ω, {ω | φ (c ω) ω = ⊥}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂M.P :=
          (lintegral_indicator_const hDm _).symm
      _ ≤ ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | φ (c ω) ω = ⊥}
        · rw [Set.indicator_of_mem hω]; simp only [mem_setOf_eq] at hω; rw [hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  unfold eExp
  rw [if_neg hneg, hpos, ← EReal.coe_ennreal_toReal hneg, EReal.coe_ennreal_top, EReal.top_sub_coe]

lemma agentObj_topF {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c ρ : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) {Bd : Ω → ℝ} (hBd : Integrable Bd M.P)
    (hρB : ∀ᵐ ω ∂M.P, |(φ (ρ ω) ω).toReal| ≤ Bd ω) (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
    (hcρ : ∀ᵐ ω ∂M.P, φ (c ω) ω = ⊥ ∨ φ (c ω) ω = φ (ρ ω) ω)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) : agentObj S F u φ c = ⊤ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm, eExp_negphi_topF hφ.1 hcm hBd hρB hρf hcρ hbot, EReal.coe_add_top]

theorem mix_regimeF {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Learning S}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl} (hℓ : IsContLStar S F u φ h ℓ)
    {ρ : Ω → L.Lvl} (hρF : IsStopLevel F.F ρ) {Bd : Ω → ℝ} (hBd : Integrable Bd M.P)
    (hρB : ∀ᵐ ω ∂M.P, |(φ (ρ ω) ω).toReal| ≤ Bd ω) (hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω)
    (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) :
    (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧ (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set A : Set Ω := {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} with hAdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    (measurableSet_le (measurable_stop_G hh) (measurable_stop_G ht)).inter
      (phi_stop_meas_G hφ.2.1 ht (measurableSet_singleton ⊥))
  have hAMg := set_Mg S hAG
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  have htm := measurable_stop ht
  have hρm := measurable_stop hρF
  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos htb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind hAMg (by linarith) (by linarith)
  have hA1pos : M.P (A ∩ Z1) ≠ 0 := by
    intro h0
    have : M.P.real (A ∩ Z1) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hA1] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  have hZ1Z : Z1 ⊆ Z := fun ω (h' : ξ ω < ε / 2) => show ξ ω < ε by linarith
  let c : Ω → L.Lvl := fun ω =>
    if ω ∈ Z then (if ω ∈ A ∩ Z1 then t ω else ρ ω) else ρ ω
  have hcF : IsStopLevel F.F c :=
    isStopLevel_pasteZ hZF hZm (Measurable.ite (hAm.inter hZ1m) htm hρm) hρF
  have hch : ∀ᵐ ω ∂M.P, h ω ≤ c ω := by
    filter_upwards [hρh] with ω h2
    simp only [c]; split_ifs with hz ha
    · exact ha.1.1
    · exact h2
    · exact h2
  have hctop : agentObj S F u φ c = ⊤ := by
    refine agentObj_topF hφ F hu hcF hBd hρB hρf (ae_of_all _ fun ω => ?_) ?_
    · simp only [c]; split_ifs with hz ha
      · exact Or.inl ha.1.2
      · exact Or.inr rfl
      · exact Or.inr rfl
    · refine fun h0 => hA1pos (measure_mono_null (fun ω hω => ?_) h0)
      have hz : ω ∈ Z := hZ1Z hω.2
      simp only [c, mem_setOf_eq, if_pos hz, if_pos hω]
      exact hω.1.2
  have hl1 : ∀ᵐ ω ∂M.P, c ω ≤ ℓ ω :=
    hℓ.2 _ ⟨hcF, hch, fun ℓ' _ _ => by rw [hctop]; exact le_top⟩
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hctop ▸ hℓ.1.2.2 _ hcF hch)
  have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)
  refine ⟨hfin', ?_⟩
  filter_upwards [hl1] with ω h1 hz
  have hz' : ω ∉ Z := fun h' => absurd h' (not_lt.2 hz)
  simp only [c, if_neg hz'] at h1
  exact h1

theorem C1S {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {φ : L.Lvl → Ω → EReal}
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {κ : Ω → L.Lvl} (hκ : IsStopLevel S.G κ) (hκh : ∀ ω, h ω ≤ κ ω)
    (hκZ : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
      contLStar S (mixRLG S hℓbar.1.1 MeasurableSet.empty
        (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω = κ ω) :
    ∀ᵐ ω ∂M.P, h ω = ℓbar ω → κ ω = ℓbar ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set B : Set Ω := {ω | h ω = ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := eq_mem_stopSigmaG hh hτ
  have hBl : MeasurableSet[stopSigma S.G ℓbar] B := stopSigma_of_eq_on hh hBh fun ω hω => hω.symm
  have hBMg : MeasurableSet[MgS S] B := set_Mg S (eqSet_G hh hτ)
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  set f : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v κ ω with hfdef
  have hfMg : Measurable[MgS S] (B.indicator f) :=
    Measurable.indicator (m := MgS S) ((measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hκ))) hBMg
  have hfi : Integrable (B.indicator f) M.P :=
    ((integrable_rv M hvW (measurable_stop hτ)).sub
      (integrable_rv M hvW (measurable_stop hκ))).indicator hBm
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, B.indicator f ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    have hℓ'e := hκZ ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRLG S hτ MeasurableSet.empty hZm with hFdef
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    have hsb := sb_mix_geG hℓbar hτ (fun _ => le_rfl) MeasurableSet.empty hξ hmap hind
      h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω := by
      filter_upwards [hsb, hble] with ω h1 h2 hB hz
      have hB' : h ω = ℓbar ω := hB
      rw [hB']; exact le_antisymm h2 (h1 hz)
    have hde := dom_eps_sG hτ hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    have hae : (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
        rv M M.v (contLStar S F M.v φ h) ω) =ᵐ[M.P] Zᶜ.indicator (B.indicator f) := by
      filter_upwards [hsb, hble, hℓ'e] with ω e1 e2 e3
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        rw [indicator_of_mem hz]
        by_cases hb : ω ∈ B
        · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩), indicator_of_mem hb]
          have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
          have hc : contLStar S F M.v φ h ω = κ ω := e3 hz'
          simp only [hfdef, rv, hs, hc]
        · rw [indicator_of_notMem (fun h' => hb h'.1), indicator_of_notMem hb]
      · rw [indicator_of_notMem (fun h' => hz h'.2), indicator_of_notMem hz]
    rw [integral_congr_ae hae, integral_compl_xi S hξ hmap hind hfMg hfi h0.le h1.le] at hde
    linarith
  have hX : ∫ ω, B.indicator f ω ∂M.P ≤ 0 := nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by
    have := hineq ε h0 h1; linarith
  set κ' : Ω → L.Lvl := fun ω => if ω ∈ B then κ ω else ℓbar ω with hκ'def
  have hκ' : IsStopLevel S.G κ' := isStopLevel_ite_mixed hh hκ hτ hBh hBl fun ω _ => hκh ω
  have hJ : J M M.v κ' - J M M.v ℓbar = -∫ ω, B.indicator f ω ∂M.P := by
    unfold J
    rw [← integral_sub (integrable_rv M hvW (measurable_stop hκ'))
      (integrable_rv M hvW (measurable_stop hτ)), ← integral_neg]
    congr 1; funext ω
    by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, hfdef, rv, hκ'def, if_pos hb]; ring
    · simp only [indicator_of_notMem hb, rv, hκ'def, if_neg hb, sub_self, neg_zero]
  have hopt : IsPrincipalOpt S κ' := ⟨hκ', fun ℓ'' h'' => (hℓbar.1.2 ℓ'' h'').trans (by
    rw [payVal_eq M hτ hvW, payVal_eq M hκ' hvW]; linarith)⟩
  have heq := huniq κ' ℓbar hopt hℓbar.1
  filter_upwards [heq] with ω h1 hB
  simp only [hκ'def, if_pos (show ω ∈ B from hB)] at h1
  exact h1

theorem PAcore {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDB : ∀ ω ∈ D, h ω < ℓbar ω)
    {ν : Ω → L.Lvl} (hνG : IsStopLevel S.G ν) (hνD : ∀ ω ∈ D, h ω < ν ω)
    {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσdef : ∀ ω, σ ω = min (h ω) (ℓbar ω))
    {P0 : Set Ω} (hP0m : MeasurableSet P0) (hP0def : P0 = D ∩ {ω | M.θ ω = 0})
    (hreg : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∈ P0 →
      ν ω ≤ contLStar S (mixRLG S hσ hP0m
        (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω) :
    M.P D = 0 := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  have hσb : ∀ ω, σ ω ≤ ℓbar ω := fun ω => by rw [hσdef]; exact min_le_right _ _
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := RobustTechReg.lt_mem_stopSigma _ _ _ hh hτ
  have hP0Mg : MeasurableSet[MgS S] P0 := by
    rw [hP0def]; exact (set_Mg S hDG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hP0θ : ∀ ω ∈ P0, M.θ ω = 0 := fun ω hω => by rw [hP0def] at hω; exact hω.2
  have hP0D : ∀ ω ∈ P0, ω ∈ D := fun ω hω => by rw [hP0def] at hω; exact hω.1
  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (h ω) - M.v.bad (ν ω) with hgdef
  have hgI : Integrable g M.P := (hbadI (measurable_stop hh)).sub (hbadI (measurable_stop hνG))
  have hgi : Integrable (P0.indicator g) M.P := hgI.indicator hP0m
  have hgMg : Measurable[MgS S] (P0.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hh) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hνG) hvW.2)) hP0Mg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, P0.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRLG S hσ hP0m hZm with hFdef
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have hsb := sb_mix_geG hℓbar hσ hσb hP0m hξ hmap hind h0.le h1.le
    have hgd := sb_mix_goodG hℓbar hσ hσb hP0m hP0Mg hP0θ hξ hmap hind h0.le h1.le
    have hbd := sb_mix_badG hℓbar hσ hσb hP0m hP0θ Z hZm
    have hde := dom_eps_s0G hτ hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC
    rw [← hℓ'def] at hde
    have hlow : Zᶜ.indicator (P0.indicator g) ≤ᵐ[M.P]
        ((B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ).indicator
          (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω - rv M M.v ℓ' ω) := by
      filter_upwards [hsb, hgd, hbd, hreg ε h0 h1] with ω e1 e2 e3 e4
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        by_cases hp : ω ∈ P0
        · have hb : ω ∈ B := hDB ω (hP0D ω hp)
          have hσω : σ ω = h ω := by rw [hσdef]; exact min_eq_left (le_of_lt hb)
          have hs : lstar S F M.v (sandbox ℓbar) ω = h ω :=
            le_antisymm ((e3 hz hp).trans (le_of_eq hσω)) (hσω ▸ e1 hz')
          rw [indicator_of_mem hz, indicator_of_mem hp,
            indicator_of_mem (show ω ∈ (B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ
              from ⟨⟨hb, hs⟩, hz⟩)]
          have hθ : M.θ ω = 0 := hP0θ ω hp
          have hle : ν ω ≤ ℓ' ω := e4 hz' hp
          simp only [hgdef, rv_zero M.v hθ, hs]
          linarith [bad_le M.hv hle]
        · rw [indicator_of_mem hz, indicator_of_notMem hp]
          have hn : ω ∉ (B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ := by
            rintro ⟨⟨hb, hs⟩, -⟩
            have hb' : h ω < ℓbar ω := hb
            have hs' : lstar S F M.v (sandbox ℓbar) ω = h ω := hs
            have this : ℓbar ω ≤ lstar S F M.v (sandbox ℓbar) ω := e2 hz' hp
            rw [hs'] at this
            exact absurd hb' (not_lt.2 this)
          rw [indicator_of_notMem hn]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable (((B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ).indicator
        (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω - rv M M.v ℓ' ω)) M.P := by
      have hLs := (isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))).1.1
      have hhF : IsStopLevel F.F h := stop_of_G F hh
      refine ((integrable_rv M hvW (measurable_stop hLs)).sub
        (integrable_rv M hvW (measurable_stop hℓ.1.1))).indicator ?_
      exact ((stopSigma_le _ _ _ hBh).inter
        (stopSigma_le _ _ _ (eq_mem_stopSigmaG hLs hhF))).inter hZm.compl
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    linarith
  have hX : ∫ ω, P0.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hP00 : M.P P0 = 0 := by
    refine null_of_pos_setIntegral_nonpos hP0m hgI.integrableOn ?_ ?_
    · exact ae_of_all _ fun ω hp => sub_pos.2 (bad_lt M.hv (hνD ω (hP0D ω hp)))
    · rw [← integral_indicator hP0m]; exact hX
  have hD0 : M.P D = 0 := by
    by_contra hne
    have := pos_bad hp0 hp1 (Gtop_le_top' S _ hDG) hne
    rw [← hP0def] at this
    exact this hP00
  exact hD0

theorem PBcore {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDB : ∀ ω ∈ D, h ω = ℓbar ω)
    {ν : Ω → L.Lvl} (hνG : IsStopLevel S.G ν) (hνD : ∀ ω ∈ D, ℓbar ω < ν ω)
    {P0 : Set Ω} (hP0m : MeasurableSet P0) (hP0def : P0 = D ∩ {ω | M.θ ω = 0})
    (hreg : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
      (ω ∈ P0 → ν ω ≤ contLStar S (mixRLG S hℓbar.1.1 hP0m
        (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω) ∧
      (h ω = ℓbar ω → ω ∉ P0 → contLStar S (mixRLG S hℓbar.1.1 hP0m
        (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω = ℓbar ω)) :
    M.P D = 0 := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set B : Set Ω := {ω | h ω = ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := eq_mem_stopSigmaG hh hτ
  have hP0Mg : MeasurableSet[MgS S] P0 := by
    rw [hP0def]; exact (set_Mg S hDG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hP0θ : ∀ ω ∈ P0, M.θ ω = 0 := fun ω hω => by rw [hP0def] at hω; exact hω.2
  have hP0D : ∀ ω ∈ P0, ω ∈ D := fun ω hω => by rw [hP0def] at hω; exact hω.1

  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (ℓbar ω) - M.v.bad (ν ω) with hgdef
  have hgI : Integrable g M.P := (hbadI (measurable_stop hτ)).sub (hbadI (measurable_stop hνG))
  have hgi : Integrable (P0.indicator g) M.P := hgI.indicator hP0m
  have hgMg : Measurable[MgS S] (P0.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hτ) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hνG) hvW.2)) hP0Mg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, P0.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRLG S hτ hP0m hZm with hFdef
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have hsb := sb_mix_geG hℓbar hτ (fun _ => le_rfl) hP0m hξ hmap hind h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω := by
      filter_upwards [hsb, hble] with ω h1 h2 hB hz
      have hB' : h ω = ℓbar ω := hB
      rw [hB']; exact le_antisymm h2 (h1 hz)
    have hde := dom_eps_sG hτ hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    rw [← hℓ'def] at hde
    have hlow : Zᶜ.indicator (P0.indicator g) ≤ᵐ[M.P]
        (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω) := by
      filter_upwards [hsb, hble, hreg ε h0 h1] with ω e1 e2 e3
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
        by_cases hp : ω ∈ P0
        · have hb : ω ∈ B := hDB ω (hP0D ω hp)
          rw [indicator_of_mem hz, indicator_of_mem hp,
            indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
          have hθ : M.θ ω = 0 := hP0θ ω hp
          have hle : ν ω ≤ ℓ' ω := (e3 hz').1 hp
          simp only [hgdef, rv_zero M.v hθ, hs]
          linarith [bad_le M.hv hle]
        · rw [indicator_of_mem hz, indicator_of_notMem hp]
          by_cases hb : ω ∈ B
          · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
            have : ℓ' ω = ℓbar ω := (e3 hz').2 hb hp
            simp only [rv, hs, this, sub_self, le_refl]
          · rw [indicator_of_notMem (fun h' => hb h'.1)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable ((B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω)) M.P :=
      ((integrable_rv M hvW (measurable_stop (isLStar_lstar
        ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))).1.1)).sub
        (integrable_rv M hvW (measurable_stop hℓ.1.1))).indicator
        ((stopSigma_le _ _ _ hBh).inter hZm.compl)
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    linarith
  have hX : ∫ ω, P0.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hP00 : M.P P0 = 0 := by
    refine null_of_pos_setIntegral_nonpos hP0m hgI.integrableOn ?_ ?_
    · exact ae_of_all _ fun ω hp => sub_pos.2 (bad_lt M.hv (hνD ω (hP0D ω hp)))
    · rw [← integral_indicator hP0m]; exact hX
  have hD0 : M.P D = 0 := by
    by_contra hne
    have := pos_bad hp0 hp1 (Gtop_le_top' S _ hDG) hne
    rw [← hP0def] at this
    exact this hP00
  exact hD0

end T4

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace T4

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma eExp_negphi_ne_botG {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi S φ)
    {c : Ω → L.Lvl} (hc : IsStopLevel S.G c) (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) :
    eExp M.P (fun ω => -φ (c ω) ω) ≠ ⊥ := by
  classical
  set B : Ω → ℝ := fun ω => |(φ (c ω) ω).toReal|
  have hB : Integrable B M.P := (memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨c, hc⟩)).abs
  have hneg : ∫⁻ ω, (-(-φ (c ω) ω)).toENNReal ∂M.P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hnt] with ω hω
    simp only [neg_neg]
    induction h : φ (c ω) ω using EReal.rec with
    | bot => simp
    | top => exact absurd h hω
    | coe x =>
      rw [EReal.real_coe_toENNReal]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [B, h, EReal.toReal_coe]
      exact le_abs_self x
  unfold eExp
  rw [if_neg hneg, ← EReal.coe_ennreal_toReal hneg]
  exact sub_ne_bot' _ _

lemma obj_ne_bot_G {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    {h : Ω → L.Lvl} (F : Learning S) {u : StatePayoff} (huW : ContW L u) {ℓ : Ω → L.Lvl}
    (hℓ : IsContOpt S F u φ h ℓ) {ρ : Ω → L.Lvl} (hρ : IsStopLevel S.G ρ)
    (hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω) (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) :
    agentObj S F u φ ℓ ≠ ⊥ := by
  have hρF : IsStopLevel F.F ρ := stop_of_G F hρ
  have hge := hℓ.2.2 ρ hρF hρh
  rw [agentObj_eq F huW hρF (phi_stop_measurable hφ.2.1 F hρF)] at hge
  intro hbot
  rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hge
  rcases hge with h1 | h1
  · exact EReal.coe_ne_bot _ h1
  · exact eExp_negphi_ne_botG hφ.1 hρ hρf h1

lemma memLp_abs_phi {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    Integrable (fun ω => |(φ (s ω) ω).toReal|) M.P :=
  (memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨s, hs⟩)).abs

theorem stop_reach_G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  classical
  haveI := M.isProb
  obtain ⟨t, ht, htb⟩ := hreach
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  set σ : Ω → L.Lvl := fun ω => min (h ω) (ℓbar ω) with hσdef
  have hσ : IsStopLevel S.G σ := isStopLevel_min hh hτ
  have hσh : ∀ ω, σ ω ≤ h ω := fun ω => min_le_left _ _
  have hBlt : MeasurableSet[S.G topL] {ω | h ω < ℓbar ω} :=
    measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)
  refine stop_noDom_of_eqG hℓbar hwp hh fun hW F u hu => ?_
  have hvu := contW_of_prefs L M.hv hu
  have hρu := isContLStar_contLStar (hwp F u hu h hh)
  have hble := sb_le hτ F hu
  by_cases hex : ∃ ρ : Ω → L.Lvl, IsStopLevel S.G ρ ∧ (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) ∧
      (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤)
  · obtain ⟨ρ0, hρ0, hρ0h, hρ0f⟩ := hex
    obtain ⟨κ, hκ, hκh, hκf, hκmax, -⟩ := kappaG hℓbar hp0 hφ hwp hh ht htb hρ0 hρ0h hρ0f
      hξ hmap hind (ε := 1 / 2) (by norm_num) (by norm_num)
    have hκZ : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
        contLStar S (mixRLG S hℓbar.1.1 MeasurableSet.empty
          (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω = κ ω := by
      intro ε h0 h1
      obtain ⟨κe, hκe, hκeh, hκef, hκemax, hℓ'e⟩ :=
        kappaG hℓbar hp0 hφ hwp hh ht htb hρ0 hρ0h hρ0f hξ hmap hind h0 h1
      filter_upwards [hℓ'e, hκmax κe hκe (ae_of_all _ hκeh) hκef,
        hκemax κ hκ (ae_of_all _ hκh) hκf] with ω e1 e2 e3 hz
      rw [e1 hz]; exact le_antisymm e2 e3
    have hC1 := C1S hℓbar huniq hwp hh hW hξ hmap hind hκ hκh hκZ

    have hkey : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
        ∀ᵐ ω ∂M.P, h ω ≤ ℓbar ω → h ω < s ω → φ (s ω) ω = ⊤ := by
      intro s hs
      have hsI := memLp_abs_phi hφ hs
      have hsT : MeasurableSet[S.G topL] {ω | φ (s ω) ω ≠ ⊤} :=
        (phi_stop_meas_G hφ.2.1 hs (measurableSet_singleton ⊤)).compl

      set DA : Set Ω := ({ω | h ω < ℓbar ω} ∩ {ω | h ω < s ω}) ∩ {ω | φ (s ω) ω ≠ ⊤} with hDAdef
      have hDAG : MeasurableSet[S.G topL] DA :=
        (hBlt.inter (measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hs))).inter hsT
      set PA : Set Ω := DA ∩ {ω | M.θ ω = 0} with hPAdef
      have hPAm : MeasurableSet PA := ((S.G.le _) _ hDAG).inter hθ0m
      have hregA : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∈ PA →
          s ω ≤ contLStar S (mixRLG S hσ hPAm
            (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω := by
        intro ε h0 h1
        set Z : Set Ω := {ω | ξ ω < ε} with hZdef
        have hZm : MeasurableSet Z := hξ measurableSet_Iio
        set F' : Learning S := mixRLG S hσ hPAm hZm with hF'def
        have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F'.F l] B' :=
          fun l B' hB' hBZ => mixR_sub (hσ := hσ) (hP0 := hPAm) l hB' hBZ
        have hℓ := isContLStar_contLStar (hwp F' M.v (v_prefs M) h hh)
        have hPAs : MeasurableSet[stopSigma F'.F σ] PA := by
          refine measurableSet_stopSigma_of (le_iSup_F F'.F topL ?_)
            (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hPAm) (Z := Z) i)
          have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hPAm) (Z := Z) topL
          rwa [show PA ∩ {ω | σ ω ≤ topL} = PA from
            inter_eq_left.2 fun ω _ => le_topLvV _] at this
        set ρ : Ω → L.Lvl := fun ω => if ω ∈ PA then s ω else κ ω with hρdef
        have hρF : IsStopLevel F'.F ρ :=
          isStopLevel_ite_W (stop_of_G F' hσ) (stop_of_G F' hs) (stop_of_G F' hκ) hPAs
            (fun ω hω => (hσh ω).trans (le_of_lt hω.1.1.2)) (fun ω _ => (hσh ω).trans (hκh ω))
        have hBd : Integrable (fun ω => |(φ (s ω) ω).toReal| + |(φ (κ ω) ω).toReal|) M.P :=
          hsI.add (memLp_abs_phi hφ hκ)
        have hρB : ∀ᵐ ω ∂M.P, |(φ (ρ ω) ω).toReal| ≤
            |(φ (s ω) ω).toReal| + |(φ (κ ω) ω).toReal| := ae_of_all _ fun ω => by
          simp only [hρdef]; split_ifs
          · linarith [abs_nonneg (φ (κ ω) ω).toReal]
          · linarith [abs_nonneg (φ (s ω) ω).toReal]
        have hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω := ae_of_all _ fun ω => by
          simp only [hρdef]; split_ifs with hp
          · exact le_of_lt hp.1.1.2
          · exact hκh ω
        have hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
          filter_upwards [hκf] with ω e
          simp only [hρdef]; split_ifs with hp
          · exact hp.1.2
          · exact e
        have reg := mix_regimeF hφ hh ht htb hξ hmap hind h0 h1.le hZF hvW hℓ hρF hBd hρB hρh hρf
        filter_upwards [reg.2] with ω e hz hp
        have e' := e hz
        simp only [hρdef, if_pos hp] at e'
        exact e'
      have hDA0 : M.P DA = 0 := PAcore hℓbar hp0 hp1 hwp hh hW hξ hmap hind hDAG
        (fun ω hω => hω.1.1) hs (fun ω hω => hω.1.2) hσ (fun ω => rfl) hPAm rfl hregA

      set BB : Set Ω := {ω | h ω = ℓbar ω} with hBBdef
      have hBBh : MeasurableSet[stopSigma S.G h] BB := eq_mem_stopSigmaG hh hτ
      set DB : Set Ω := ({ω | h ω = ℓbar ω} ∩ {ω | ℓbar ω < s ω}) ∩ {ω | φ (s ω) ω ≠ ⊤}
        with hDBdef
      have hDBG : MeasurableSet[S.G topL] DB :=
        ((eqSet_G hh hτ).inter (measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hs))).inter
          hsT
      set PB : Set Ω := DB ∩ {ω | M.θ ω = 0} with hPBdef
      have hPBm : MeasurableSet PB := ((S.G.le _) _ hDBG).inter hθ0m
      set κ2 : Ω → L.Lvl := fun ω => if ω ∈ BB then ℓbar ω else κ ω with hκ2def
      have hκ2 : IsStopLevel S.G κ2 :=
        isStopLevel_ite_ge hh hτ hκ hBBh (fun ω hω => le_of_eq hω) (fun ω _ => hκh ω)
      have hκ2h : ∀ ω, h ω ≤ κ2 ω := fun ω => by
        simp only [hκ2def]; split_ifs with hb
        · exact le_of_eq hb
        · exact hκh ω
      have hκ2f : ∀ᵐ ω ∂M.P, φ (κ2 ω) ω ≠ ⊤ := by
        filter_upwards [hκf, hC1] with ω h1 h2
        simp only [hκ2def]; split_ifs with hb
        · rw [← h2 hb]; exact h1
        · exact h1
      have hregB : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
          (ω ∈ PB → s ω ≤ contLStar S (mixRLG S hℓbar.1.1 hPBm
            (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω) ∧
          (h ω = ℓbar ω → ω ∉ PB → contLStar S (mixRLG S hℓbar.1.1 hPBm
            (hξ measurableSet_Iio : MeasurableSet {ω | ξ ω < ε})) M.v φ h ω = ℓbar ω) := by
        intro ε h0 h1
        set Z : Set Ω := {ω | ξ ω < ε} with hZdef
        have hZm : MeasurableSet Z := hξ measurableSet_Iio
        set F' : Learning S := mixRLG S hτ hPBm hZm with hF'def
        have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F'.F l] B' :=
          fun l B' hB' hBZ => mixR_sub (hσ := hτ) (hP0 := hPBm) l hB' hBZ
        have hℓ := isContLStar_contLStar (hwp F' M.v (v_prefs M) h hh)
        set ℓ' := contLStar S F' M.v φ h with hℓ'def
        have hPBs : MeasurableSet[stopSigma F'.F ℓbar] PB := by
          refine measurableSet_stopSigma_of (le_iSup_F F'.F topL ?_)
            (fun i => mixR_P0 (S := S) (hσ := hτ) (hP0 := hPBm) (Z := Z) i)
          have := mixR_P0 (S := S) (hσ := hτ) (hP0 := hPBm) (Z := Z) topL
          rwa [show PB ∩ {ω | ℓbar ω ≤ topL} = PB from
            inter_eq_left.2 fun ω _ => le_topLvV _] at this
        set ρ : Ω → L.Lvl := fun ω => if ω ∈ PB then s ω else κ2 ω with hρdef
        have hρF : IsStopLevel F'.F ρ :=
          isStopLevel_ite_W (stop_of_G F' hτ) (stop_of_G F' hs) (stop_of_G F' hκ2) hPBs
            (fun ω hω => le_of_lt hω.1.1.2)
            (fun ω hω => by
              have hb : ω ∈ BB := hω.1.1.1
              simp only [hκ2def, if_pos hb, le_refl])
        have hBd : Integrable (fun ω => |(φ (s ω) ω).toReal| + |(φ (κ2 ω) ω).toReal|) M.P :=
          hsI.add (memLp_abs_phi hφ hκ2)
        have hρB : ∀ᵐ ω ∂M.P, |(φ (ρ ω) ω).toReal| ≤
            |(φ (s ω) ω).toReal| + |(φ (κ2 ω) ω).toReal| := ae_of_all _ fun ω => by
          simp only [hρdef]; split_ifs
          · linarith [abs_nonneg (φ (κ2 ω) ω).toReal]
          · linarith [abs_nonneg (φ (s ω) ω).toReal]
        have hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω := ae_of_all _ fun ω => by
          simp only [hρdef]; split_ifs with hp
          · exact (le_of_eq hp.1.1.1).trans (le_of_lt hp.1.1.2)
          · exact hκ2h ω
        have hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
          filter_upwards [hκ2f] with ω e
          simp only [hρdef]; split_ifs with hp
          · exact hp.1.2
          · exact e
        have reg := mix_regimeF hφ hh ht htb hξ hmap hind h0 h1.le hZF hvW hℓ hρF hBd hρB hρh hρf
        obtain ⟨τ1, hτ1, hτ1e⟩ := cell_repG (S := S) (hσ := hτ) (hP0 := hPBm) (Z := Z)
          (K := Zᶜ ∩ PBᶜ) inter_subset_left
          (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓ.1.1
        set ρ1 : Ω → L.Lvl := fun ω => max (τ1 ω) (h ω) with hρ1def
        have hρ1 : IsStopLevel S.G ρ1 := isStopLevel_max hτ1 hh
        have hKof : ∀ ω, ε ≤ ξ ω → M.θ ω = 1 → ω ∈ Zᶜ ∩ PBᶜ := fun ω hz hθ =>
          ⟨fun h'' => (not_lt.2 hz) h'', fun h'' => by
            have := h''.2; simp only [mem_setOf_eq] at this; rw [hθ] at this; exact one_ne_zero this⟩
        have hρ1e : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 1 → ρ1 ω = ℓ' ω := by
          filter_upwards [hℓ.1.2.1] with ω e hz hθ
          simp only [hρ1def]; rw [← hτ1e ω (hKof ω hz hθ)]; exact max_eq_left e
        have hρ1f : ∀ᵐ ω ∂M.P, φ (ρ1 ω) ω ≠ ⊤ := by
          have h0' := null_of_good_off_Z S hp0 hξ hmap hind h0 h1
            (phi_stop_meas_G hφ.2.1 hρ1 (measurableSet_singleton ⊤)) (by
              filter_upwards [reg.1, hρ1e] with ω e1 e2 hz hθ hc
              apply e1; rw [← e2 hz hθ]; exact hc)
          rw [measure_eq_zero_iff_ae_notMem] at h0'; exact h0'
        have hρ1κ := hκmax ρ1 hρ1 (ae_of_all _ fun ω => le_max_right _ _) hρ1f
        filter_upwards [reg.2, hℓ.1.2.1, hρ1κ, hC1] with ω e1 e2 e3 e4 hz
        refine ⟨fun hp => ?_, fun hb hp => ?_⟩
        · have e' := e1 hz
          simp only [hρdef, if_pos hp] at e'
          exact e'
        · have hK : ω ∈ Zᶜ ∩ PBᶜ := ⟨fun h' => (not_lt.2 hz) h', hp⟩
          have hτω : ℓ' ω = τ1 ω := hτ1e ω hK
          have hup : ℓ' ω ≤ ℓbar ω := by
            have : ρ1 ω = ℓ' ω := by
              simp only [hρ1def]; rw [← hτω]; exact max_eq_left e2
            rw [← this, ← e4 hb]; exact e3
          have hlo := e1 hz
          simp only [hρdef, if_neg hp, hκ2def, if_pos (show ω ∈ BB from hb)] at hlo
          exact le_antisymm hup hlo
      have hDB0 : M.P DB = 0 := PBcore hℓbar hp0 hp1 hwp hh hW hξ hmap hind hDBG
        (fun ω hω => hω.1.1) hs (fun ω hω => hω.1.2) hPBm rfl hregB
      rw [measure_eq_zero_iff_ae_notMem] at hDA0 hDB0
      filter_upwards [hDA0, hDB0] with ω a b hle hlt
      by_contra hne
      rcases lt_or_eq_of_le hle with hl | he
      · exact a ⟨⟨hl, hlt⟩, hne⟩
      · exact b ⟨⟨he, show ℓbar ω < s ω by rw [← he]; exact hlt⟩, hne⟩

    set h' : Ω → L.Lvl := fun ω => if ω ∈ {ω | ℓbar ω < h ω} then topL else h ω with hh'def
    have hh' : IsStopLevel S.G h' :=
      isStopLevel_piece2 hh (isStopLevel_const _ topL) (lt_mem_stopSigma_right' hτ hh)
        (fun ω _ => le_topLvV _)
    have hpath := pathwise_of_stopLevels hLinf S.G S.G_rc M.P h' hh' φ hφ.2.1 hφ.1.2.1
      (fun s hs => by
        filter_upwards [hkey s hs] with ω e hlt
        by_cases hc : ℓbar ω < h ω
        · simp only [hh'def, mem_setOf_eq, if_pos hc] at hlt
          exact absurd hlt (not_lt.2 (le_topLvV _))
        · simp only [hh'def, mem_setOf_eq, if_neg hc] at hlt
          exact e (not_lt.1 hc) hlt)
    have hobj := obj_ne_bot_G hφ F hvu hρu.1 hρ0 hρ0h hρ0f
    have hft := ae_ne_top_of_obj hφ F u hρu.1.1 hobj
    filter_upwards [hpath, hft, hρu.1.2.1, hble] with ω e1 e2 e3 e4 hE
    have hhb : h ω ≤ ℓbar ω := by rw [← hE]; exact e4
    have hh'ω : h' ω = h ω := by
      simp only [hh'def, mem_setOf_eq, if_neg (not_lt.2 hhb)]
    by_contra hne
    have hlt : h ω < contLStar S F u φ h ω := lt_of_le_of_ne e3 (Ne.symm hne)
    exact e2 (e1 _ (hh'ω ▸ hlt))
  · push_neg at hex
    have hNF : ∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
        ¬ ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := fun ρ hρ hρh => hex ρ hρ hρh

    set DA : Set Ω := {ω | h ω < ℓbar ω} with hDAdef
    set PA : Set Ω := DA ∩ {ω | M.θ ω = 0} with hPAdef
    have hPAm : MeasurableSet PA := ((S.G.le _) _ hBlt).inter hθ0m
    have hDA0 : M.P DA = 0 := PAcore hℓbar hp0 hp1 hwp hh hW hξ hmap hind hBlt
      (fun ω hω => hω) (isStopLevel_const _ topL)
      (fun ω hω => lt_of_lt_of_le hω (le_topLvV _)) hσ (fun ω => rfl) hPAm rfl
      (fun ε h0 h1 => by
        have := contLStar_top_of_NF hφ hp0 hh hNF hξ hmap hind h0 h1 hσ hPAm
          (fun ω hω hθ => by have := hω.2; simp only [mem_setOf_eq] at this; rw [hθ] at this;
                             exact one_ne_zero this)
          (isContLStar_contLStar (hwp _ M.v (v_prefs M) h hh))
        filter_upwards [this] with ω e _ _
        exact le_of_eq e.symm)

    have hB := C1S hℓbar huniq hwp hh hW hξ hmap hind (κ := fun _ => topL)
      (isStopLevel_const _ topL) (fun ω => le_topLvV _) (fun ε h0 h1 => by
        have := contLStar_top_of_NF hφ hp0 hh hNF hξ hmap hind h0 h1 hτ MeasurableSet.empty
          (fun ω hω => absurd hω (Set.notMem_empty ω))
          (isContLStar_contLStar (hwp _ M.v (v_prefs M) h hh))
        filter_upwards [this] with ω e _
        exact e)
    rw [measure_eq_zero_iff_ae_notMem] at hDA0
    filter_upwards [hDA0, hB, hρu.1.2.1, hble] with ω a b c d hE
    have hhb : h ω ≤ ℓbar ω := by rw [← hE]; exact d
    have he : h ω = ℓbar ω := le_antisymm hhb (not_lt.1 a)
    have htop : topL = ℓbar ω := b he
    refine le_antisymm ?_ c
    rw [he, ← htop]; exact le_topLvV _

end T4

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) :=
  RobustTechReg.T4.stop_reach_G hℓbar huniq hLinf hp0 hp1 hh hφ hwp hreach
