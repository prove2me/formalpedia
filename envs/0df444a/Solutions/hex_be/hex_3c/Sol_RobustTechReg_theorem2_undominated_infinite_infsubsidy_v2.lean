-- Prove2me | solution 1 for RobustTechReg.theorem2_undominated_infinite_infsubsidy_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:57:00.559847+00:00
-- url     : https://prove2.me/submissions/59d03a5c-29cf-4006-a143-c9bb399b99de

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_a0.hex_ea.Thm_RobustTechReg_debut_ae_measurableSet
import Theorems.hex_58.hex_1c.Thm_RobustTechReg_isRightContinuous_mathlib
import Theorems.hex_fa.hex_33.Thm_RobustTechReg_stopLevel_ae_modification
import Theorems.hex_ce.hex_81.Thm_RobustTechReg_reveal_rightCont
import Theorems.hex_f1.hex_f9.Thm_RobustTechReg_reveal_stop_decomp
import Theorems.hex_ee.hex_92.Thm_RobustTechReg_lt_mem_stopSigma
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

noncomputable def rd (g : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin g (Set.Ioi x) x

lemma rd_mono {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) : Monotone (rd g) := by
  intro x y hxy
  have := hgc.monotoneOn_rightDeriv (by simp : x ∈ interior Set.univ) (by simp) hxy
  exact this

lemma rd_le_slope {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    rd g x * (y - x) ≤ g y - g x := by
  have h := hgc.rightDeriv_le_slope_of_mem_interior (by simp : x ∈ interior Set.univ)
    (Set.mem_univ y) hxy
  rw [slope_def_field] at h
  unfold rd
  rwa [le_div_iff₀ (sub_pos.mpr hxy)] at h

lemma slope_le_rd {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    g y - g x ≤ rd g y * (y - x) := by
  have h := hgc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x)
    (by simp : y ∈ interior Set.univ) hxy
  have h2 := hgc.leftDeriv_le_rightDeriv_of_mem_interior (by simp : y ∈ interior Set.univ)
  rw [slope_def_field] at h
  unfold rd
  rw [div_le_iff₀ (sub_pos.mpr hxy)] at h
  nlinarith [sub_pos.mpr hxy]

lemma rd_nonneg {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) (x : ℝ) :
    0 ≤ rd g x := by
  have h := slope_le_rd hgc (show x - 1 < x by linarith)
  have : g (x - 1) < g x := hg (by linarith)
  nlinarith

lemma convex_gain {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x1 y1 x0 y0 : ℝ}
    (h1 : x1 ≤ y1) (h0 : y0 ≤ x0) (h01 : x0 ≤ x1) :
    rd g x1 * (y1 - x1) ≤ g y1 - g x1 ∧ rd g x1 * (y0 - x0) ≤ g y0 - g x0 := by
  constructor
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; simp
    · exact rd_le_slope hgc h
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [h]; simp
    · have e1 := slope_le_rd hgc h
      have e2 := rd_mono hgc h01
      have : 0 ≤ x0 - y0 := by linarith
      nlinarith

lemma v_facts {v : StatePayoff} (hv : IsPrincipalPayoff v) {m p : L.Lvl} (hmp : m ≤ p) :
    v.good m ≤ v.good p ∧ v.bad p ≤ v.bad m ∧ v.bad m ≤ v.good m := by
  have hm0 : (0 : ℝ) ≤ m := L.nonneg m.2
  have hp0 : (0 : ℝ) ≤ p := L.nonneg p.2
  refine ⟨hv.good_strictMono.monotoneOn hm0 hp0 hmp, hv.bad_strictAnti.antitoneOn hm0 hp0 hmp, ?_⟩
  have h1 : v.good 0 ≤ v.good m := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hm0 hm0
  have h2 : v.bad m ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hm0 hm0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  linarith

lemma gain_pt {v : StatePayoff} (hv : IsPrincipalPayoff v) {g : ℝ → ℝ}
    (hgc : ConvexOn ℝ Set.univ g) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) {m p : L.Lvl} (hmp : m ≤ p) :
    rd g (v.good m) * (v.ind θ p - v.ind θ m) ≤ (v.comp g).ind θ p - (v.comp g).ind θ m := by
  obtain ⟨h1, h0, h01⟩ := v_facts hv hmp
  obtain ⟨e1, e0⟩ := convex_gain hgc h1 h0 h01
  rcases hθ with rfl | rfl
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith

lemma ereal_coe_le_bot {x : ℝ} : ¬ ((x : EReal) ≤ ⊥) := by
  intro h; exact EReal.coe_ne_bot x (le_bot_iff.mp h)

theorem sandbox_lower_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) :
    J M M.v ℓbar ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hℓs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (ℓbar ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hfeas.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ ℓbar ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then ℓbar ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | ℓbar ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ ω, ℓ' ω ≤ ℓbar ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact le_rfl
    · simp only [hℓ'_def, if_neg hω]; exact hmle ω

  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm).sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos (ae_of_all _ hℓ'le)]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : ℓbar ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = ℓbar ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v ℓbar - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm) (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith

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

lemma outcome_spec {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) :
    IsLStar S F u φ (lstar S F u φ) ∧ outcome S F u φ = payVal M F.F M.v (lstar S F u φ) := by
  have e : lstar S F u φ = h.choose := by unfold lstar; rw [dif_pos h]
  refine ⟨e ▸ h.choose_spec, ?_⟩
  unfold outcome; rw [if_pos h]

lemma J_eq_of_condExp_const (M : Model Ω) (F : Filtration L.Lvl m0) (i : L.Lvl) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[F i] ℓ) {w : StatePayoff} (hw : ContW L w) {c : ℝ}
    (hc : M.P[M.θ | F i] =ᵐ[M.P] fun _ => c) : J M w ℓ = ∫ ω, w.ind c (ℓ ω) ∂M.P := by
  haveI := M.isProb
  have hm : F i ≤ m0 := F.le i
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have ham : Measurable[F i] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hℓ hw.1
  have hbm : Measurable[F i] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hℓ hw.2
  have hdm : Measurable[F i] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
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
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * c) M.P :=
    (integrable_const c).bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * c ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := F i) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    refine integral_congr_ae ?_
    filter_upwards [h1, hc] with ω h h'
    have h'' : M.P[fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω | F i] ω =
        (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | F i] ω := h
    rw [h'', h']
  have e1 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω, w.ind c (ℓ ω) ∂M.P =
      ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * c) ∂M.P := by
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdθ, integral_add hb hdc, key]

lemma J_const (M : Model Ω) (w : StatePayoff) (l : L.Lvl) :
    J M w (fun _ => l) = w.ind M.prior l := by
  haveI := M.isProb
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  unfold J rv StatePayoff.ind Model.prior
  have e : (fun ω => M.θ ω * w.good ((fun _ => l) ω : L.Lvl) + (1 - M.θ ω) * w.bad ((fun _ => l) ω : L.Lvl))
      = fun ω => M.θ ω * (w.good l - w.bad l) + w.bad l := by ext ω; ring
  rw [e, integral_add (hθ.mul_const _) (integrable_const _), integral_mul_const]
  simp; ring

end Aux

open Aux in
theorem theorem_1_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, SolvesL_v2 S u (sandbox ℓbar)) ∧ SolvesD_v2 S (sandbox ℓbar) := by
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hin := sandbox_inPhi_v2 hτ
  have hvW := contW_of_principal L M.hv
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hup : ∀ φ', InPhi_v2 S φ' → ∀ u ∈ AgentPrefs M.v,
      outcome S G0 u φ' ≤ payVal M S.G M.v ℓbar := by
    intro φ' hφ' u hu
    obtain ⟨hL, he⟩ := outcome_spec (hφ'.2.2 G0 u hu)
    rw [he]
    exact hℓbar.1.2 _ hL.1.1
  have hlow : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      payVal M S.G M.v ℓbar ≤ outcome S F u (sandbox ℓbar) := by
    intro F u hu
    obtain ⟨hL, he⟩ := outcome_spec (hin.2.2 F u hu)
    rw [he, payVal_eq M hτ hvW, payVal_eq M hL.1.1 hvW]
    exact sandbox_lower_bound hτ F hu hL
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine ⟨fun u hu => ⟨hin, fun φ' hφ' => ?_⟩, ⟨hin, fun φ' hφ' => ?_⟩⟩
  · calc worstL S u φ' ≤ ((outcome S G0 u φ' : ℝ) : EReal) := iInf_le _ G0
      _ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hup φ' hφ' u hu)
      _ ≤ worstL S u (sandbox ℓbar) :=
          le_iInf fun F => EReal.coe_le_coe_iff.mpr (hlow F u hu)
  · calc worstD S φ' ≤ ((outcome S G0 M.v φ' : ℝ) : EReal) :=
          (iInf_le _ G0).trans (iInf₂_le M.v hvprefs)
      _ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (hup φ' hφ' M.v hvprefs)
      _ ≤ worstD S (sandbox ℓbar) :=
          le_iInf fun F => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hlow F u hu)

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

theorem sandbox_stop_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) {τ : Ω → L.Lvl} (hτF : IsStopLevel F.F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    J M M.v τ ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hτm' : Measurable τ := measurable_stop hτF
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    filter_upwards [hlo, hhi] with ω h1 h2 using le_trans h1 h2
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (τ ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hlo.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ τ ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v τ ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then τ ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | τ ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω := hhi.mono fun ω h => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h
    · simp only [hℓ'_def, if_neg hω]; exact le_trans (hmle ω) h

  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm').sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos hℓ'le]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : τ ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = τ ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v τ - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm') (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith

def noInfo (S : Setting M L) : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩

lemma payVal_le_worstD_sandbox {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    ((payVal M S.G M.v ℓbar : ℝ) : EReal) ≤ worstD S (sandbox ℓbar) := by
  have hvW := contW_of_principal L M.hv
  refine le_iInf fun F => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨hL, he⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  rw [he, payVal_eq M hℓbar hvW, payVal_eq M hL.1.1 hvW]
  exact sandbox_lower_bound hℓbar F hu hL

lemma payVal_le_outcome_of_solvesD {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) : payVal M S.G M.v ℓbar ≤ outcome S F u φ := by
  have h1 := payVal_le_worstD_sandbox (M := M) hℓbar.1.1
  have h2 := hφ.2 _ (sandbox_inPhi_v2 hℓbar.1.1)
  have h3 : worstD S φ ≤ ((outcome S F u φ : ℝ) : EReal) := (iInf_le _ F).trans (iInf₂_le u hu)
  exact EReal.coe_le_coe_iff.mp (h1.trans (h2.trans h3))

lemma lstar_ae_eq {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    {ℓ ℓ' : Ω → L.Lvl} (h : IsLStar S F u φ ℓ) (h' : IsLStar S F u φ ℓ') : ℓ =ᵐ[M.P] ℓ' := by
  filter_upwards [h.2 ℓ' h'.1, h'.2 ℓ h.1] with ω h1 h2 using le_antisymm h2 h1

end Aux

open Aux in

theorem dualRobust_noInfo_lstar {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (ℓ : Ω → L.Lvl) (hℓ : IsLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ ℓ) :
    ℓ =ᵐ[M.P] ℓbar := by
  have h1 := payVal_le_outcome_of_solvesD hℓbar hφ ⟨S.G, S.G_rc, fun _ => le_rfl⟩ hu
  obtain ⟨hL, he⟩ := outcome_spec ⟨ℓ, hℓ⟩
  rw [he] at h1
  have hopt : IsPrincipalOpt S (lstar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ) :=
    ⟨hL.1.1, fun ℓ' hℓ' => (hℓbar.1.2 ℓ' hℓ').trans h1⟩
  exact (lstar_ae_eq hℓ hL).trans (huniq _ _ hopt hℓbar.1)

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

lemma eExp_eq_bot_of_ae (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ᵐ ω ∂P, ω ∈ B → X ω = ⊥) : eExp P X = ⊥ := by
  classical
  have h : X =ᵐ[P] fun ω => if ω ∈ B then ⊥ else X ω := by
    filter_upwards [hX] with ω hω
    by_cases hb : ω ∈ B
    · rw [if_pos hb]; exact hω hb
    · rw [if_neg hb]
  rw [eExp_congr_ae P h]
  exact eExp_eq_bot P hB hpos fun ω hω => by simp [hω]

lemma eExp_eq_coe_of_ae (P : Measure Ω) {X : Ω → EReal} {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) : eExp P X = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [eExp_congr_ae P h]; exact eExp_coe P hf

lemma lintegral_neg_ne_top_of_eExp_ne_bot (P : Measure Ω) {X : Ω → EReal} (h : eExp P X ≠ ⊥) :
    ∫⁻ ω, (-X ω).toENNReal ∂P ≠ ⊤ := by
  intro htop; apply h; unfold eExp; rw [if_pos htop]

theorem lemma8_weak {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    outcome S F u φ ≤ outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  have huW := contW_of_prefs L M.hv hu
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hℓbar
  have hbarF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  obtain ⟨hLφ, heφ⟩ := outcome_spec (hφ.2.2 F u hu)
  obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ_def
  set ℓs := lstar S F u (sandbox ℓbar) with hℓs_def
  have hφF := hLφ.1.1
  have hsF := hLs.1.1
  rw [heφ, hes, payVal_eq M hφF hvW, payVal_eq M hsF hvW]
  have hmeasφ : ∀ ℓ, IsStopLevel F.F ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable hφ.2.1 F hℓ
  set U : (Ω → L.Lvl) → Ω → ℝ := fun ℓ ω => u.ind (belief M F.F ℓ ω) (ℓ ω) with hU
  have hUint : ∀ ℓ, IsStopLevel F.F ℓ → Integrable (U ℓ) M.P :=
    fun ℓ hℓ => integrable_ind_belief M hℓ huW
  have hUJ : ∀ ℓ, IsStopLevel F.F ℓ → ∫ ω, U ℓ ω ∂M.P = J M u ℓ :=
    fun ℓ hℓ => payVal_eq M hℓ huW
  have hobj : ∀ ℓ, agentObj S F u φ ℓ = eExp M.P (fun ω => ((U ℓ ω : ℝ) : EReal) - φ (ℓ ω) ω) :=
    fun ℓ => rfl

  have hbarInt : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hℓbar⟩)

  have hobjbar : agentObj S F u φ ℓbar =
      ((∫ ω, (U ℓbar ω - (φ (ℓbar ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hbarF).sub hbarInt) ?_
    filter_upwards [hfin] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
  have hbarne : agentObj S F u φ ℓbar ≠ ⊥ := by rw [hobjbar]; exact EReal.coe_ne_bot _
  have hφne : agentObj S F u φ ℓφ ≠ ⊥ := fun h =>
    hbarne (le_bot_iff.mp (h ▸ hLφ.1.2 ℓbar hbarF))

  have hA : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := by
    by_contra hcon
    have hB : MeasurableSet {ω | ℓbar ω < ℓφ ω} := measurableSet_lt hτm (measurable_stop hφF)
    have hpos : M.P {ω | ℓbar ω < ℓφ ω} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [not_le] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos ?_
    filter_upwards [hlim] with ω hω hb
    rw [hω _ hb]; exact EReal.sub_top _

  have hS : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hLs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1

  have hφtop : ∀ᵐ ω ∂M.P, φ (ℓφ ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓφ ω) ω = ⊤} :=
      hmeasφ ℓφ hφF (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓφ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [ne_eq, not_not] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
    rw [Set.mem_ofPred_eq] at hω
    rw [hω]; exact EReal.sub_top _

  have hgood : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓφ ω) ω ∧ φ (ℓφ ω) ω ≠ ⊤ ∧ φ (ℓφ ω) ω ≠ ⊥ := by
    filter_upwards [hdec, hfin, hA, hφtop] with ω hd hf ha ht
    have h1 := hd (ℓφ ω) (ℓbar ω) ha le_rfl
    exact ⟨h1, ht, fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1))⟩

  have hφInt : Integrable (fun ω => (φ (ℓφ ω) ω).toReal) M.P := by
    have hm : Measurable (fun ω => (φ (ℓφ ω) ω).toReal) :=
      measurable_ereal_toReal.comp (hmeasφ ℓφ hφF)
    have hlin := lintegral_neg_ne_top_of_eExp_ne_bot M.P (by rw [← hobj]; exact hφne)
    have hpm : AEMeasurable (fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal) M.P :=
      measurable_ereal_toENNReal.comp_aemeasurable ((((hUint _ hφF).1.aemeasurable.coe_real_ereal).sub
        (hmeasφ ℓφ hφF).aemeasurable).neg)
    have hpos := integrable_toReal_of_lintegral_ne_top hpm hlin
    refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun ω => (φ (ℓbar ω) ω).toReal)
      (g₂ := fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal.toReal + U ℓφ ω)
      ?_ ?_ hbarInt (hpos.add (hUint _ hφF))
    · filter_upwards [hgood, hfin] with ω hg hf
      exact EReal.toReal_le_toReal hg.1 hf.2 hg.2.1
    · filter_upwards [hgood] with ω hg
      have e : (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)) =
          (((φ (ℓφ ω) ω).toReal - U ℓφ ω : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hg.2.1 hg.2.2, ← EReal.coe_sub, ← EReal.coe_neg]
        congr 1; simp
      rw [e, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      have := le_max_left ((φ (ℓφ ω) ω).toReal - U ℓφ ω) 0
      linarith
  have hobjφ : agentObj S F u φ ℓφ =
      ((∫ ω, (U ℓφ ω - (φ (ℓφ ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hφF).sub hφInt) ?_
    filter_upwards [hgood] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.2.1 hω.2.2]

  set ℓ1 : Ω → L.Lvl := fun ω => max (ℓφ ω) (ℓs ω) with hℓ1
  set ℓ0 : Ω → L.Lvl := fun ω => min (ℓφ ω) (ℓs ω) with hℓ0
  have h1F : IsStopLevel F.F ℓ1 := isStopLevel_max hφF hsF
  have h0F : IsStopLevel F.F ℓ0 := isStopLevel_min hφF hsF
  have hgood1 : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ1 ω) ω ∧ φ (ℓ1 ω) ω ≤ φ (ℓφ ω) ω := by
    filter_upwards [hdec, hA, hS] with ω hd ha hs
    have hle : ℓ1 ω ≤ ℓbar ω := max_le ha hs
    exact ⟨hd _ _ hle le_rfl, hd _ _ (le_max_left _ _) hle⟩
  have h1Int : Integrable (fun ω => (φ (ℓ1 ω) ω).toReal) M.P := by
    refine integrable_of_le_of_le
      (measurable_ereal_toReal.comp (hmeasφ ℓ1 h1F)).aestronglyMeasurable ?_ ?_ hbarInt hφInt
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.1 hf.2 (ne_top_of_le_ne_top hg.2.1 h1.2)
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
  have hobj1 : agentObj S F u φ ℓ1 =
      ((∫ ω, (U ℓ1 ω - (φ (ℓ1 ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ h1F).sub h1Int) ?_
    filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
    rw [EReal.coe_sub, EReal.coe_toReal (ne_top_of_le_ne_top hg.2.1 h1.2)
      (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1)))]

  have hJ0 : J M u ℓ0 ≤ J M u ℓs := by
    have h := hLs.1.2 ℓ0 h0F
    have hf0 : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω := hS.mono fun ω h => le_trans (min_le_right _ _) h
    rw [agentObj_sandbox F huW hτm h0F, if_pos hf0, agentObj_sandbox F huW hτm hsF, if_pos hS] at h
    exact EReal.coe_le_coe_iff.mp h
  have hJ1 : J M u ℓφ ≤ J M u ℓ1 := by
    have := J_max_min M huW (measurable_stop hφF) (measurable_stop hsF)
    linarith
  have hopt1 : IsOpt S F u φ ℓ1 := by
    refine ⟨h1F, fun ℓ' hℓ' => le_trans (hLφ.1.2 ℓ' hℓ') ?_⟩
    rw [hobjφ, hobj1, EReal.coe_le_coe_iff,
      integral_sub (hUint _ hφF) hφInt, integral_sub (hUint _ h1F) h1Int, hUJ _ hφF, hUJ _ h1F]
    have : ∫ ω, (φ (ℓ1 ω) ω).toReal ∂M.P ≤ ∫ ω, (φ (ℓφ ω) ω).toReal ∂M.P := by
      refine integral_mono_ae h1Int hφInt ?_
      filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
    linarith
  have hB : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓφ ω := by
    filter_upwards [hLφ.2 ℓ1 hopt1] with ω hω
    exact le_trans (le_max_right _ _) hω
  exact sandbox_stop_bound hℓbar F hu hLs hφF hB hA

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

lemma v_sign {v : StatePayoff} (hv : IsPrincipalPayoff v) (l : L.Lvl) :
    0 ≤ v.good l ∧ v.bad l ≤ 0 := by
  have hl0 : (0 : ℝ) ≤ l := L.nonneg l.2
  have h1 : v.good 0 ≤ v.good l := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hl0 hl0
  have h2 : v.bad l ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hl0 hl0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  exact ⟨h1, h2⟩

noncomputable def kink (α : ℝ) : ℝ → ℝ := fun y => max y (α * y)

lemma kink_mem {v : StatePayoff} {α : ℝ} (hα : 1 ≤ α) : v.comp (kink α) ∈ AgentPrefs v := by
  refine ⟨kink α, ?_, ?_, rfl⟩
  · intro y z hyz
    simp only [kink]
    have : α * y < α * z := by nlinarith
    exact max_lt (lt_of_lt_of_le hyz (le_max_left _ _)) (lt_of_lt_of_le this (le_max_right _ _))
  · have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => α * y) := by
      have := (convexOn_id (𝕜 := ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))).smul (by linarith : (0:ℝ) ≤ α)
      simpa [smul_eq_mul] using this
    have := h1.sup h2
    exact this

lemma rv_kink {v : StatePayoff} (hv : IsPrincipalPayoff v) {α : ℝ} (hα : 1 ≤ α) (M : Model Ω)
    (hMv : M.v = v) (ℓ : Ω → L.Lvl) (ω : Ω) :
    rv M (v.comp (kink α)) ℓ ω = α * (M.θ ω * v.good (ℓ ω)) + (1 - M.θ ω) * v.bad (ℓ ω) := by
  obtain ⟨h1, h0⟩ := v_sign hv (ℓ ω)
  simp only [rv, StatePayoff.ind, StatePayoff.comp, Function.comp, kink]
  rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
  ring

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

theorem lemma4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
    (hpos : M.P A ≠ 0) : ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤ := by
  classical
  haveI := M.isProb
  by_contra hfin
  set Gl : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩ with hGl
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hAm : MeasurableSet A := stopSigma_le S.G ℓbar A hA
  have hAtop : MeasurableSet[Filtration.top' S.G] A :=
    (measurableSet_stopSigma_iff_aux hbarG hA).1
  have hθA := pos_good (S := S) hprior hAtop hpos
  have hvW := contW_of_principal L M.hv
  have hsm := measurable_stop hs
  have hbm := measurable_stop hbarG

  have hmeasφ : ∀ ℓ, IsStopLevel S.G ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable (F := Gl) hφ.1.2.1 hℓ
  have hD : ∀ ℓ, IsStopLevel S.G ℓ → Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    fun ℓ hℓ => memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓ, hℓ⟩)

  have hsA : ∀ᵐ ω ∂M.P, ω ∈ A → φ (s ω) ω ≠ ⊤ := by
    have h := ae_lt_top' (μ := M.P.restrict A)
      (measurable_ereal_toENNReal.comp (hmeasφ s hs)).aemeasurable hfin
    rw [ae_restrict_iff' hAm] at h
    filter_upwards [h] with ω hω hωA
    have := hω hωA
    simp only [Function.comp] at this
    intro htop; rw [htop] at this; simp at this

  set f1 : Ω → ℝ := fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (ℓbar ω)) with hf1
  set f0 : Ω → ℝ := fun ω => (1 - M.θ ω) * (M.v.bad (s ω) - M.v.bad (ℓbar ω)) with hf0
  obtain ⟨Ca, hCa⟩ := exists_bound _ hvW.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
  have hga := measurable_comp_lvl hsm hvW.1
  have hgb := measurable_comp_lvl hbm hvW.1
  have hba := measurable_comp_lvl hsm hvW.2
  have hbb := measurable_comp_lvl hbm hvW.2
  have hf1i : Integrable f1 M.P := by
    refine Integrable.of_bound (M.θ_meas.mul (hga.sub hgb)).aestronglyMeasurable (Ca + Ca)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf1]
    simp only
    rw [abs_mul]
    have := θ_abs_le M ω
    have h2 : |M.v.good (s ω) - M.v.good (ℓbar ω)| ≤ Ca + Ca :=
      (abs_sub _ _).trans (add_le_add (hCa _) (hCa _))
    nlinarith [abs_nonneg (M.θ ω), abs_nonneg (M.v.good (s ω) - M.v.good (ℓbar ω))]
  have hf0i : Integrable f0 M.P := by
    refine Integrable.of_bound ((measurable_const.sub M.θ_meas).mul (hba.sub hbb)).aestronglyMeasurable
      (Cb + Cb) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf0]
    simp only
    rw [abs_mul]
    have h1 : |1 - M.θ ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [θ_nonneg M ω, θ_le_one M ω]
    have h2 : |M.v.bad (s ω) - M.v.bad (ℓbar ω)| ≤ Cb + Cb :=
      (abs_sub _ _).trans (add_le_add (hCb _) (hCb _))
    nlinarith [abs_nonneg (1 - M.θ ω), abs_nonneg (M.v.bad (s ω) - M.v.bad (ℓbar ω))]
  set c1 : ℝ := ∫ ω in A, f1 ω ∂M.P with hc1
  set c0 : ℝ := ∫ ω in A, f0 ω ∂M.P with hc0
  set K : ℝ := ∫ ω in A, ((φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) ∂M.P with hK
  have hc1pos : 0 < c1 := by
    rw [hc1, setIntegral_pos_iff_support_of_nonneg_ae _ hf1i.integrableOn]
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hθA) (measure_mono ?_)
      rintro ω ⟨hωA, hω1⟩
      refine ⟨?_, hωA⟩
      simp only [Function.mem_support, hf1, Set.mem_ofPred_eq] at hω1 ⊢
      rw [hω1, one_mul]
      have hlt := hAs ω hωA
      have := M.hv.good_strictMono (L.nonneg (ℓbar ω).2) (L.nonneg (s ω).2) hlt
      linarith
    · rw [EventuallyLE, ae_restrict_iff' hAm]
      refine ae_of_all _ fun ω hωA => ?_
      simp only [Pi.zero_apply, hf1]
      exact mul_nonneg (θ_nonneg M ω) (by
        have := (v_facts M.hv (hAs ω hωA).le).1; linarith)
  set α : ℝ := max 1 ((K - c0) / c1) with hα
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαc : K - c0 ≤ α * c1 := by
    have : (K - c0) / c1 ≤ α := le_max_right _ _
    rwa [div_le_iff₀ hc1pos] at this
  set u : StatePayoff := M.v.comp (kink α) with hu_def
  have hu : u ∈ AgentPrefs M.v := kink_mem hα1
  have huW := contW_of_prefs L M.hv hu

  obtain ⟨ℓs, hLs⟩ := hφ.1.2.2 Gl u hu
  have hae : ℓs =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓs hLs
  have hsG : IsStopLevel S.G ℓs := hLs.1.1

  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then s ω else ℓbar ω with hℓ'
  have hℓ'G : IsStopLevel S.G ℓ' := isStopLevel_piece hbarG hs hA fun ω hω => (hAs ω hω).le

  have hge : agentObj S Gl u φ ℓs ≤ agentObj S Gl u φ ℓ' := by
    by_cases hbot : agentObj S Gl u φ ℓs = ⊥
    · rw [hbot]; exact bot_le
    have htop : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ := by
      by_contra hcon
      have hB : MeasurableSet {ω | φ (ℓs ω) ω = ⊤} := hmeasφ ℓs hsG (measurableSet_singleton ⊤)
      have hpos' : M.P {ω | φ (ℓs ω) ω = ⊤} ≠ 0 := by
        rw [ae_iff] at hcon
        simpa only [ne_eq, not_not] using hcon
      apply hbot
      refine eExp_eq_bot_of_ae M.P hB hpos' (ae_of_all _ fun ω hω => ?_)
      rw [Set.mem_ofPred_eq] at hω
      rw [hω]; exact EReal.sub_top _
    have hfin_s : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ ∧ φ (ℓs ω) ω ≠ ⊥ := by
      filter_upwards [htop, hninf ℓs hsG] with ω h1 h2 using ⟨h1, h2⟩
    have hfin_bar : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
      filter_upwards [hfin_s, hae] with ω h he using he ▸ h
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin_bar, hsA, hninf s hs] with ω hb ha hn
      by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]; exact ⟨ha hω, hn⟩
      · simp only [hℓ', hω, if_false]; exact hb
    have hUs := integrable_ind_belief M hsG huW
    have hU' := integrable_ind_belief M hℓ'G huW
    have e1 : agentObj S Gl u φ ℓs =
        ((J M u ℓs - ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hUs.sub (hD ℓs hsG))
        (X := fun ω => ((u.ind (belief M S.G ℓs ω) (ℓs ω) : ℝ) : EReal) - φ (ℓs ω) ω)
        (by filter_upwards [hfin_s] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hUs (hD ℓs hsG)]
      congr 2
      exact payVal_eq M hsG huW
    have e2 : agentObj S Gl u φ ℓ' =
        ((J M u ℓ' - ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hU'.sub (hD ℓ' hℓ'G))
        (X := fun ω => ((u.ind (belief M S.G ℓ' ω) (ℓ' ω) : ℝ) : EReal) - φ (ℓ' ω) ω)
        (by filter_upwards [hfin'] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hU' (hD ℓ' hℓ'G)]
      congr 2
      exact payVal_eq M hℓ'G huW
    rw [e1, e2, EReal.coe_le_coe_iff]

    have hJs : J M u ℓs = J M u ℓbar := by
      unfold J
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [rv, h]
    have hφs : ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P = ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [h]
    rw [hJs, hφs]

    have hJ : J M u ℓ' - J M u ℓbar = α * c1 + c0 := by
      unfold J
      rw [← integral_sub (integrable_rv M huW (measurable_stop hℓ'G)) (integrable_rv M huW hbm)]
      have : (fun ω => rv M u ℓ' ω - rv M u ℓbar ω) = A.indicator (fun ω => α * f1 ω + f0 ω) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, hu_def, rv_kink M.hv hα1 M rfl, rv_kink M.hv hα1 M rfl]
          simp only [hℓ', hω, if_true, hf1, hf0]; ring
        · rw [Set.indicator_of_notMem hω]
          simp only [rv, hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm, integral_add ((hf1i.const_mul α).integrableOn) hf0i.integrableOn,
        integral_const_mul]
    have hΦ : ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P - ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P = K := by
      rw [← integral_sub (hD ℓ' hℓ'G) (hD ℓbar hbarG)]
      have : (fun ω => (φ (ℓ' ω) ω).toReal - (φ (ℓbar ω) ω).toReal) =
          A.indicator (fun ω => (φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; simp only [hℓ', hω, if_true]
        · rw [Set.indicator_of_notMem hω]; simp only [hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm]
    linarith
  have hopt : IsOpt S Gl u φ ℓ' := ⟨hℓ'G, fun ℓ'' h => (hLs.1.2 ℓ'' h).trans hge⟩
  have hle := hLs.2 ℓ' hopt
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hae] with ω h1 h2 hωA
  simp only [hℓ', hωA, if_true] at h1
  rw [h2] at h1
  exact absurd (hAs ω hωA) (not_lt.2 h1)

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

def fullFilt : Filtration L.Lvl m0 := ⟨fun _ => m0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

def fullL (S : Setting M L) : Learning S where
  F := fullFilt
  rc := fun _ => (iInf₂_le (1 : ℝ) one_pos).trans (iSup₂_le fun _ _ => le_rfl)
  finer := fun l => S.G.le l

lemma stop_full {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    IsStopLevel (fullFilt (L := L) (m0 := m0)) ℓ := by
  refine isStopLevel_iff.2 fun i => ?_
  have : {ω | ℓ ω ≤ i} = (fun ω => ((ℓ ω : L.Lvl) : ℝ)) ⁻¹' Iic (i : ℝ) := rfl
  rw [this]
  exact (measurable_subtype_coe.comp hℓ) measurableSet_Iic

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

lemma good_le {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a ≤ b) :
    v.good a ≤ v.good b := hv.good_strictMono.monotoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma bad_le {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a ≤ b) :
    v.bad b ≤ v.bad a := hv.bad_strictAnti.antitoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma bad_lt {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a < b) :
    v.bad b < v.bad a := hv.bad_strictAnti (L.nonneg a.2) (L.nonneg b.2) h

lemma good_lt {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a < b) :
    v.good a < v.good b := hv.good_strictMono (L.nonneg a.2) (L.nonneg b.2) h

lemma rv_one (w : StatePayoff) {ℓ : Ω → L.Lvl} {ω : Ω} (h : M.θ ω = 1) :
    rv M w ℓ ω = w.good (ℓ ω) := by
  simp [rv, StatePayoff.ind, h]

lemma rv_zero (w : StatePayoff) {ℓ : Ω → L.Lvl} {ω : Ω} (h : M.θ ω = 0) :
    rv M w ℓ ω = w.bad (ℓ ω) := by
  simp [rv, StatePayoff.ind, h]

theorem lemma8_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v, outcome S F u φ < outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτm := measurable_stop hℓbar
  have hvW := contW_of_principal L M.hv
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hθ1m : MeasurableSet {ω | M.θ ω = 1} := M.θ_meas (measurableSet_singleton 1)
  have hbarG : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_meas_G hφ.2.1 hℓbar
  have hbotG : Measurable[S.G topL] (fun ω => φ L.bot ω) :=
    (hφ.1.1 L.bot).mono (S.G.mono (bot_le' _)) le_rfl
  have hbarm : Measurable (fun ω => φ (ℓbar ω) ω) := hbarG.mono (S.G.le topL) le_rfl
  have hbotm : Measurable (fun ω => φ L.bot ω) := hbotG.mono (S.G.le topL) le_rfl

  set E : Set Ω := {ω | φ (ℓbar ω) ω < φ L.bot ω} with hEdef
  have hEpos : M.P E ≠ 0 := by
    intro h0
    apply hneq
    have hae : ∀ᵐ ω ∂M.P, φ L.bot ω ≤ φ (ℓbar ω) ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0] with ω hω
      exact not_lt.1 hω
    refine ⟨fun ω => (φ L.bot ω).toReal, measurable_ereal_toReal.comp (hφ.1.1 L.bot), fun s hs => ?_⟩
    filter_upwards [hlim, hdec, hfin, hae] with ω hl hd hf ha
    rw [sandbox_apply]
    split_ifs with h
    · have h1 := hd L.bot (s ω) (bot_le' _) h
      have h2 := hd (s ω) (ℓbar ω) h le_rfl
      have e1 : φ (s ω) ω = φ L.bot ω := le_antisymm h1 (ha.trans h2)
      have e2 : φ L.bot ω = φ (ℓbar ω) ω := le_antisymm ha (h2.trans h1)
      rw [zero_add, e1, EReal.coe_toReal (e2 ▸ hf.1) (e2 ▸ hf.2)]
    · rw [hl _ (lt_of_not_ge h)]; exact (EReal.top_add_coe _).symm

  have hEmG : MeasurableSet[S.G topL] E :=
    (hbarG.prodMk hbotG) (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hEtop : MeasurableSet[Filtration.top' S.G] E := by
    unfold Filtration.top'; exact le_iSup (fun l => S.G l) topL E hEmG
  have hE0 := pos_bad hp0 hp1 hEtop hEpos

  set En : ℕ → Set Ω := fun n =>
    {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((n : ℝ) + 1) : ℝ)) : EReal) < φ L.bot ω} with hEn
  obtain ⟨n, hn⟩ : ∃ n, M.P (En n ∩ {ω | M.θ ω = 0}) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hE0
    have hsub' : ∀ᵐ ω ∂M.P, ω ∈ E ∩ {ω | M.θ ω = 0} → ω ∈ ⋃ n, En n ∩ {ω | M.θ ω = 0} := by
      filter_upwards [hfin] with ω hf hω
      obtain ⟨h1, h2⟩ := hω
      rw [mem_iUnion]
      simp only [mem_inter_iff, hEn, mem_setOf_eq]
      set x := (φ (ℓbar ω) ω).toReal
      have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
      simp only [hEdef, mem_setOf_eq, hx] at h1
      by_cases ht : φ L.bot ω = ⊤
      · exact ⟨0, by rw [ht]; exact EReal.coe_lt_top _, h2⟩
      · have hb : φ L.bot ω ≠ ⊥ := ne_bot_of_gt h1
        set y := (φ L.bot ω).toReal
        have hy : φ L.bot ω = (y : EReal) := (EReal.coe_toReal ht hb).symm
        rw [hy, EReal.coe_lt_coe_iff] at h1
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        exact ⟨m, by rw [hy, EReal.coe_lt_coe_iff]; linarith, h2⟩
    have hsub : (E ∩ {ω | M.θ ω = 0} : Set Ω) ≤ᵐ[M.P] ⋃ n, En n ∩ {ω | M.θ ω = 0} := hsub'
    exact le_antisymm ((measure_mono_ae hsub).trans (measure_iUnion_null hcon).le) bot_le
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hEnm : MeasurableSet (En n) :=
    measurableSet_lt (measurable_coe_real_ereal.comp
      ((measurable_ereal_toReal.comp hbarm).add_const _)) hbotm
  set Q : Set Ω := En n ∩ {ω | M.θ ω = 0} with hQdef
  have hQm : MeasurableSet Q := hEnm.inter hθ0m

  set Cv : ℝ := M.v.bad L.bot - M.v.bad L.top with hCv
  have hCv0 : 0 ≤ Cv := by
    have := bad_le M.hv (show L.bot ≤ topL from bot_le' _)
    simp only [hCv]; linarith
  have hCvl : ∀ l : L.Lvl, M.v.bad L.bot - M.v.bad l ≤ Cv := fun l => by
    have := bad_le M.hv (show l ≤ topL from le_top' l)
    simp only [hCv]; linarith
  set ε : ℝ := δ / (Cv + 1) with hε
  have hεpos : 0 < ε := div_pos hδpos (by linarith)
  have hεC : ε * Cv < δ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hug : ∀ l, u.good l = ε * M.v.good l := fun _ => rfl
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  set F : Learning S := fullL S with hFdef

  set ℓs : Ω → L.Lvl := fun ω => if M.θ ω = 1 then ℓbar ω else L.bot with hℓs
  have hℓsm : Measurable ℓs := Measurable.ite hθ1m hτm measurable_const
  have hℓsF : IsStopLevel F.F ℓs := stop_full hℓsm
  have hℓs_le : ∀ ω, ℓs ω ≤ ℓbar ω := fun ω => by
    simp only [hℓs]; split_ifs
    · exact le_rfl
    · exact bot_le' _
  have hpt : ∀ (w : StatePayoff) (c : ℝ), 0 < c → (∀ l, w.good l = c * M.v.good l) →
      (∀ l, w.bad l = c * M.v.bad l) → ∀ (ℓ : Ω → L.Lvl) ω, ℓ ω ≤ ℓbar ω →
      rv M w ℓ ω ≤ rv M w ℓs ω ∧ (rv M w ℓs ω ≤ rv M w ℓ ω → ℓ ω = ℓs ω) := by
    intro w c hc hg hb ℓ ω hle
    rcases M.θ_binary ω with h | h
    · have hs : ℓs ω = L.bot := by simp only [hℓs]; rw [if_neg (by rw [h]; norm_num)]
      rw [rv_zero w h, rv_zero w h, hs, hb, hb]
      refine ⟨mul_le_mul_of_nonneg_left (bad_le M.hv (bot_le' _)) hc.le, fun h' => ?_⟩
      by_contra hne
      have hlt : L.bot < ℓ ω := lt_of_le_of_ne (bot_le' _) (Ne.symm hne)
      have := bad_lt M.hv hlt
      nlinarith
    · have hs : ℓs ω = ℓbar ω := by simp only [hℓs]; rw [if_pos h]
      rw [rv_one w h, rv_one w h, hs, hg, hg]
      refine ⟨mul_le_mul_of_nonneg_left (good_le M.hv hle) hc.le, fun h' => ?_⟩
      by_contra hne
      have hlt : ℓ ω < ℓbar ω := lt_of_le_of_ne hle hne
      have := good_lt M.hv hlt
      nlinarith
  have hJsG : ∀ (w : StatePayoff) (c : ℝ), 0 < c → (∀ l, w.good l = c * M.v.good l) →
      (∀ l, w.bad l = c * M.v.bad l) → ContW L w → ∀ ℓ, Measurable ℓ →
      (∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω) →
      J M w ℓ ≤ J M w ℓs ∧ (J M w ℓs ≤ J M w ℓ → ∀ᵐ ω ∂M.P, ℓ ω = ℓs ω) := by
    intro w c hc hg hb hwW ℓ hℓ hle
    have i1 := integrable_rv M hwW hℓ
    have i2 := integrable_rv M hwW hℓsm
    refine ⟨integral_mono_ae i1 i2 ?_, fun hge => ?_⟩
    · filter_upwards [hle] with ω h using (hpt w c hc hg hb ℓ ω h).1
    · have hnn : 0 ≤ᵐ[M.P] fun ω => rv M w ℓs ω - rv M w ℓ ω := by
        filter_upwards [hle] with ω h
        exact sub_nonneg.2 (hpt w c hc hg hb ℓ ω h).1
      have hz : ∫ ω, (rv M w ℓs ω - rv M w ℓ ω) ∂M.P = 0 := by
        rw [integral_sub i2 i1]
        have := integral_nonneg_of_ae hnn
        rw [integral_sub i2 i1] at this
        unfold J at hge; linarith
      have := (integral_eq_zero_iff_of_nonneg_ae hnn (i2.sub i1)).1 hz
      filter_upwards [this, hle] with ω hω h
      exact (hpt w c hc hg hb ℓ ω h).2 (by simp only [Pi.zero_apply] at hω; linarith)
  have hJs := hJsG u ε hεpos hug hub huW
  have hsOpt : IsLStar S F u (sandbox ℓbar) ℓs := by
    have hobj_s : agentObj S F u (sandbox ℓbar) ℓs = ((J M u ℓs : ℝ) : EReal) := by
      rw [agentObj_sandbox F huW hτm hℓsF, if_pos (ae_of_all _ hℓs_le)]
    refine ⟨⟨hℓsF, fun ℓ' hℓ' => ?_⟩, fun ℓ' h' => ?_⟩
    · rw [agentObj_sandbox F huW hτm hℓ', hobj_s]
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (hJs ℓ' (measurable_stop hℓ') h).1
      · exact bot_le
    · have h1 := h'.2 ℓs hℓsF
      rw [agentObj_sandbox F huW hτm h'.1, hobj_s] at h1
      split_ifs at h1 with h
      · have := (hJs ℓ' (measurable_stop h'.1) h).2 (EReal.coe_le_coe_iff.1 h1)
        filter_upwards [this] with ω hω
        rw [hω]
      · exact absurd h1 ereal_coe_le_bot
  have hout_s : outcome S F u (sandbox ℓbar) = J M M.v ℓs := by
    obtain ⟨hL, he⟩ := outcome_spec ⟨ℓs, hsOpt⟩
    rw [he, payVal_eq M hL.1.1 hvW]
    unfold J
    refine integral_congr_ae ?_
    filter_upwards [lstar_ae_eq hL hsOpt] with ω hω
    simp only [rv, hω]

  obtain ⟨hLφ, heφ⟩ := outcome_spec (hφ.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ_def
  have hφF := hLφ.1.1
  have hmeasφ : ∀ ℓ, IsStopLevel F.F ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable hφ.2.1 F hℓ
  set U : (Ω → L.Lvl) → Ω → ℝ := fun ℓ ω => u.ind (belief M F.F ℓ ω) (ℓ ω) with hU
  have hUint : ∀ ℓ, IsStopLevel F.F ℓ → Integrable (U ℓ) M.P :=
    fun ℓ hℓ => integrable_ind_belief M hℓ huW
  have hUJ : ∀ ℓ, IsStopLevel F.F ℓ → ∫ ω, U ℓ ω ∂M.P = J M u ℓ :=
    fun ℓ hℓ => payVal_eq M hℓ huW
  have hobj : ∀ ℓ, agentObj S F u φ ℓ = eExp M.P (fun ω => ((U ℓ ω : ℝ) : EReal) - φ (ℓ ω) ω) :=
    fun ℓ => rfl
  have hbarF : IsStopLevel F.F ℓbar := stop_full hτm
  have hbarInt : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hℓbar⟩)
  have hobjbar : agentObj S F u φ ℓbar =
      ((∫ ω, (U ℓbar ω - (φ (ℓbar ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hbarF).sub hbarInt) ?_
    filter_upwards [hfin] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
  have hbarne : agentObj S F u φ ℓbar ≠ ⊥ := by rw [hobjbar]; exact EReal.coe_ne_bot _
  have hφne : agentObj S F u φ ℓφ ≠ ⊥ := fun h =>
    hbarne (le_bot_iff.mp (h ▸ hLφ.1.2 ℓbar hbarF))
  have hA : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := by
    by_contra hcon
    have hB : MeasurableSet {ω | ℓbar ω < ℓφ ω} := measurableSet_lt hτm (measurable_stop hφF)
    have hpos : M.P {ω | ℓbar ω < ℓφ ω} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [not_le] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos ?_
    filter_upwards [hlim] with ω hω hb
    rw [hω _ hb]; exact EReal.sub_top _
  have hφtop : ∀ᵐ ω ∂M.P, φ (ℓφ ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓφ ω) ω = ⊤} :=
      hmeasφ ℓφ hφF (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓφ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [ne_eq, not_not] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
    rw [Set.mem_ofPred_eq] at hω
    rw [hω]; exact EReal.sub_top _
  have hgood : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓφ ω) ω ∧ φ (ℓφ ω) ω ≠ ⊤ ∧ φ (ℓφ ω) ω ≠ ⊥ := by
    filter_upwards [hdec, hfin, hA, hφtop] with ω hd hf ha ht
    have h1 := hd (ℓφ ω) (ℓbar ω) ha le_rfl
    exact ⟨h1, ht, fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1))⟩
  have hφInt : Integrable (fun ω => (φ (ℓφ ω) ω).toReal) M.P := by
    have hm : Measurable (fun ω => (φ (ℓφ ω) ω).toReal) :=
      measurable_ereal_toReal.comp (hmeasφ ℓφ hφF)
    have hlin := lintegral_neg_ne_top_of_eExp_ne_bot M.P (by rw [← hobj]; exact hφne)
    have hpm : AEMeasurable (fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal) M.P :=
      measurable_ereal_toENNReal.comp_aemeasurable ((((hUint _ hφF).1.aemeasurable.coe_real_ereal).sub
        (hmeasφ ℓφ hφF).aemeasurable).neg)
    have hpos := integrable_toReal_of_lintegral_ne_top hpm hlin
    refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun ω => (φ (ℓbar ω) ω).toReal)
      (g₂ := fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal.toReal + U ℓφ ω)
      ?_ ?_ hbarInt (hpos.add (hUint _ hφF))
    · filter_upwards [hgood, hfin] with ω hg hf
      exact EReal.toReal_le_toReal hg.1 hf.2 hg.2.1
    · filter_upwards [hgood] with ω hg
      have e : (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)) =
          (((φ (ℓφ ω) ω).toReal - U ℓφ ω : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hg.2.1 hg.2.2, ← EReal.coe_sub, ← EReal.coe_neg]
        congr 1; simp
      rw [e, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      have := le_max_left ((φ (ℓφ ω) ω).toReal - U ℓφ ω) 0
      linarith
  have hobjφ : agentObj S F u φ ℓφ =
      ((∫ ω, (U ℓφ ω - (φ (ℓφ ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hφF).sub hφInt) ?_
    filter_upwards [hgood] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.2.1 hω.2.2]

  set Q' : Set Ω := Q ∩ {ω | ℓφ ω = L.bot} with hQ'def
  have hQ'm : MeasurableSet Q' := hQm.inter ((measurable_stop hφF) (measurableSet_singleton _))
  have hQ'0 : M.P Q' = 0 := by
    by_contra hQ'pos
    set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ Q' then ℓbar ω else ℓφ ω with hℓ'
    have hℓ'm : Measurable ℓ' := Measurable.ite hQ'm hτm (measurable_stop hφF)
    have hℓ'F : IsStopLevel F.F ℓ' := stop_full hℓ'm
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin, hgood] with ω hf hg
      simp only [hℓ']; split_ifs
      · exact hf
      · exact hg.2
    have hφ'eq : (fun ω => (φ (ℓ' ω) ω).toReal) =
        Q'.piecewise (fun ω => (φ (ℓbar ω) ω).toReal) (fun ω => (φ (ℓφ ω) ω).toReal) := by
      funext ω; simp only [hℓ', Set.piecewise]; split_ifs <;> rfl
    have hφ'Int : Integrable (fun ω => (φ (ℓ' ω) ω).toReal) M.P := by
      rw [hφ'eq]; exact Integrable.piecewise hQ'm hbarInt.integrableOn hφInt.integrableOn
    have hobj' : agentObj S F u φ ℓ' =
        ((∫ ω, (U ℓ' ω - (φ (ℓ' ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
      rw [hobj]
      refine eExp_eq_coe_of_ae M.P ((hUint _ hℓ'F).sub hφ'Int) ?_
      filter_upwards [hfin'] with ω hω
      rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
    have hle := hLφ.1.2 ℓ' hℓ'F
    rw [hobj', hobjφ, EReal.coe_le_coe_iff, integral_sub (hUint _ hℓ'F) hφ'Int,
      integral_sub (hUint _ hφF) hφInt, hUJ _ hℓ'F, hUJ _ hφF] at hle
    unfold J at hle
    have i1 := integrable_rv M huW hℓ'm
    have i2 := integrable_rv M huW (measurable_stop hφF)
    have hgi : Integrable (fun ω => (rv M u ℓ' ω - rv M u ℓφ ω) -
        ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal)) M.P :=
      (i1.sub i2).sub (hφ'Int.sub hφInt)
    have hgle : ∫ ω, ((rv M u ℓ' ω - rv M u ℓφ ω) -
        ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal)) ∂M.P ≤ 0 := by
      have e := integral_sub (i1.sub i2) (hφ'Int.sub hφInt)
      simp only [Pi.sub_apply] at e
      rw [e, integral_sub i1 i2, integral_sub hφ'Int hφInt]
      linarith
    have hind : (Q'.indicator fun _ => δ - ε * Cv) ≤ᵐ[M.P] fun ω =>
        (rv M u ℓ' ω - rv M u ℓφ ω) - ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal) := by
      filter_upwards [hgood, hfin] with ω hg hf
      by_cases hq : ω ∈ Q'
      · rw [indicator_of_mem hq]
        have hl' : ℓ' ω = ℓbar ω := by simp only [hℓ']; rw [if_pos hq]
        obtain ⟨⟨hEnω, h0⟩, hbot⟩ := hq
        have h0' : M.θ ω = 0 := h0
        have hbot' : ℓφ ω = L.bot := hbot
        simp only [hEn, mem_setOf_eq] at hEnω
        have hφb : φ L.bot ω ≠ ⊤ := by rw [← hbot']; exact hg.2.1
        have hφb' : φ L.bot ω ≠ ⊥ := by rw [← hbot']; exact hg.2.2
        rw [← EReal.coe_toReal hφb hφb', EReal.coe_lt_coe_iff] at hEnω
        rw [rv_zero u h0', rv_zero u h0', hl', hbot', hub, hub]
        have := mul_le_mul_of_nonneg_left (hCvl (ℓbar ω)) hεpos.le
        nlinarith
      · rw [indicator_of_notMem hq]
        have hl' : ℓ' ω = ℓφ ω := by simp only [hℓ']; rw [if_neg hq]
        simp only [rv, hl', sub_self, le_refl]
    have hlow := integral_mono_ae ((integrable_const (δ - ε * Cv)).indicator hQ'm) hgi hind
    rw [integral_indicator_const _ hQ'm, smul_eq_mul] at hlow
    have hpos : 0 < M.P.real Q' := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hQ'pos (measure_ne_top _ _)
    have := mul_pos hpos (show 0 < δ - ε * Cv by linarith)
    linarith
  have hQne : ∀ᵐ ω ∂M.P, ω ∈ Q → ℓφ ω ≠ L.bot := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ'0
    filter_upwards [hQ'0] with ω hω hq hb
    exact hω ⟨hq, hb⟩

  refine ⟨F, u, hu, ?_⟩
  rw [heφ, payVal_eq M hφF hvW, hout_s]
  have hv := hJsG M.v 1 one_pos (fun l => (one_mul _).symm) (fun l => (one_mul _).symm) hvW
    ℓφ (measurable_stop hφF) hA
  refine lt_of_le_of_ne hv.1 fun heq => hn ?_
  have hae := hv.2 heq.ge
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae, hQne] with ω h1 h2 hq
  apply h2 hq
  have h0 : M.θ ω = 0 := hq.2
  rw [h1]; simp only [hℓs]; rw [if_neg (by rw [h0]; norm_num)]

theorem lemma8_dominance {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ :=
  ⟨fun F _ hu => lemma8_weak hℓbar hφ hlim hdec hfin F hu,
    lemma8_strict hℓbar hp0 hp1 hφ hlim hdec hfin hneq⟩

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

lemma toENNReal_le_of_le {x y : EReal} (h : x ≤ y) : x.toENNReal ≤ y.toENNReal :=
  EReal.toENNReal_le_toENNReal h

lemma eExp_mono_ae (P : Measure Ω) {X Y : Ω → EReal} (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    eExp P X ≤ eExp P Y := by
  unfold eExp
  have hN : ∫⁻ ω, (-Y ω).toENNReal ∂P ≤ ∫⁻ ω, (-X ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun ω hω => toENNReal_le_of_le (EReal.neg_le_neg_iff.2 hω))
  have hP : ∫⁻ ω, (X ω).toENNReal ∂P ≤ ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun ω hω => toENNReal_le_of_le hω)
  by_cases hX : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤
  · rw [if_pos hX]; exact bot_le
  · have hY : ∫⁻ ω, (-Y ω).toENNReal ∂P ≠ ⊤ := ne_top_of_le_ne_top hX hN
    rw [if_neg hX, if_neg hY]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hP)
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 hN)

lemma sub_ne_bot' (b : ℝ≥0∞) (y : ℝ) : (b : EReal) - (y : EReal) ≠ ⊥ := by
  induction b using ENNReal.recTopCoe with
  | top => rw [EReal.coe_ennreal_top, EReal.top_sub_coe]; exact top_ne_bot
  | coe b => rw [show ((b : ℝ≥0∞) : EReal) = ((b : ℝ) : EReal) from rfl, ← EReal.coe_sub]
             exact EReal.coe_ne_bot _

lemma ereal_sub_add_sub {a b : ℝ≥0∞} {x y : ℝ} :
    ((a : EReal) - (x : EReal)) + ((b : EReal) - (y : EReal)) =
      ((a + b : ℝ≥0∞) : EReal) - ((x + y : ℝ) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_of_ne_bot (sub_ne_bot' b y),
      top_add, EReal.coe_ennreal_top, EReal.top_sub_coe]
  rcases eq_or_ne b ⊤ with rfl | hb
  · rw [EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.add_top_of_ne_bot (sub_ne_bot' a x),
      add_top, EReal.coe_ennreal_top, EReal.top_sub_coe]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    max_eq_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1; ring

lemma indicator_toENNReal {B : Set Ω} {X : Ω → EReal} (ω : Ω) :
    (B.indicator X ω).toENNReal = B.indicator (fun ω => (X ω).toENNReal) ω := by
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

lemma neg_indicator_toENNReal {B : Set Ω} {X : Ω → EReal} (ω : Ω) :
    (-B.indicator X ω).toENNReal = B.indicator (fun ω => (-X ω).toENNReal) ω := by
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

lemma eExp_split (P : Measure Ω) (X : Ω → EReal) {B : Set Ω} (hB : MeasurableSet B) :
    eExp P X = eExp P (B.indicator X) + eExp P (Bᶜ.indicator X) := by
  unfold eExp
  simp_rw [indicator_toENNReal, neg_indicator_toENNReal]
  rw [lintegral_indicator hB, lintegral_indicator hB.compl, lintegral_indicator hB,
    lintegral_indicator hB.compl]
  have hN := lintegral_add_compl (fun ω => (-X ω).toENNReal) (μ := P) hB
  have hP := lintegral_add_compl (fun ω => (X ω).toENNReal) (μ := P) hB
  set n1 := ∫⁻ ω in B, (-X ω).toENNReal ∂P
  set n2 := ∫⁻ ω in Bᶜ, (-X ω).toENNReal ∂P
  set p1 := ∫⁻ ω in B, (X ω).toENNReal ∂P
  set p2 := ∫⁻ ω in Bᶜ, (X ω).toENNReal ∂P
  rw [← hN, ← hP]
  by_cases h1 : n1 = ⊤
  · rw [if_pos h1, h1, top_add, if_pos rfl, EReal.bot_add]
  by_cases h2 : n2 = ⊤
  · rw [if_pos h2, h2, add_top, if_pos rfl, EReal.add_bot]
  rw [if_neg h1, if_neg h2, if_neg (ENNReal.add_ne_top.2 ⟨h1, h2⟩)]
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2]
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [ereal_sub_add_sub, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]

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

lemma isMax_or_cover (hfin : L.carrier.Finite) (l : L.Lvl) :
    IsMax l ∨ ∃ j > l, Set.Ioo l j = ∅ := by
  haveI : Finite L.Lvl := hfin.to_subtype
  by_cases h : IsMax l
  · exact Or.inl h
  · right
    rw [not_isMax_iff] at h
    obtain ⟨j, hj, hmin⟩ := (Set.toFinite {x : L.Lvl | l < x}).exists_minimal h
    refine ⟨j, hj, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
    exact absurd (hmin hx.1 hx.2.le) (not_le.2 hx.2)

lemma rc_of_finite (hfin : L.carrier.Finite) (F : Filtration L.Lvl m0) : IsRightContinuous F := by
  intro l
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ l' : L.Lvl, l ≤ l' → (l' : ℝ) < (l : ℝ) + ε → l' = l := by
    rcases isMax_or_cover hfin l with h | ⟨j, hj, hIoo⟩
    · exact ⟨1, one_pos, fun l' h1 _ => le_antisymm (h h1) h1⟩
    · refine ⟨(j : ℝ) - l, sub_pos.2 hj, fun l' h1 h2 => ?_⟩
      by_contra hne
      have hlt : l < l' := lt_of_le_of_ne h1 (Ne.symm hne)
      have : l' < j := by
        show (l' : ℝ) < j
        linarith
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) l' ⟨hlt, this⟩
  exact (iInf₂_le ε hε).trans (iSup₂_le fun l' hl' => by rw [hgap l' hl'.1 hl'.2])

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

def revealL (S : Setting M L) (hfin : L.carrier.Finite) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) : Learning S where
  F := revealF S hτ hC
  rc := rc_of_finite hfin _
  finer := G_le_reveal S τ C

lemma ereal_add_coe_le_iff {x y : EReal} (c : ℝ) : x + (c : EReal) ≤ y + (c : EReal) ↔ x ≤ y := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    induction y using EReal.rec with
    | bot => simp
    | top => simp
    | coe y => simp [EReal.top_add_coe, ← EReal.coe_add]
  | coe x =>
    induction y using EReal.rec with
    | bot => simp [← EReal.coe_add]
    | top => simp [EReal.top_add_coe, ← EReal.coe_add]
    | coe y => rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; simp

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

open Classical in

noncomputable def firstHit (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) (ω : Ω) : L.Lvl :=
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  if h : (Finset.univ.filter (fun k => ω ∈ R k)).Nonempty then
    (Finset.univ.filter (fun k => ω ∈ R k)).min' h else ⟨L.top, top_mem L⟩

lemma firstHit_le_iff (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) (ω : Ω) (l : L.Lvl) :
    firstHit hfin R ω ≤ l ↔ (∃ k ≤ l, ω ∈ R k) ∨ ((∀ k, ω ∉ R k) ∧ (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l) := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold firstHit
  split_ifs with h
  · constructor
    · intro hl
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Or.inl ⟨_, hl, hm⟩
    · rintro (⟨k, hkl, hk⟩ | ⟨hno, _⟩)
      · exact (Finset.min'_le _ k (by simp [hk])).trans hkl
      · obtain ⟨k, hk⟩ := h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact absurd hk (hno k)
  · have hno : ∀ k, ω ∉ R k := fun k hk => h ⟨k, by simp [hk]⟩
    constructor
    · intro hl; exact Or.inr ⟨hno, hl⟩
    · rintro (⟨k, _, hk⟩ | ⟨_, hl⟩)
      · exact absurd hk (hno k)
      · exact hl

lemma firstHit_stop (hfin : L.carrier.Finite) {Fl : Filtration L.Lvl m0} {R : L.Lvl → Set Ω}
    (hR : ∀ l, MeasurableSet[Fl l] (R l)) : IsStopLevel Fl (firstHit hfin R) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  rw [isStopLevel_iff]
  intro l
  have e : {ω | firstHit hfin R ω ≤ l} = (⋃ k, ⋃ (_ : k ≤ l), R k) ∪
      ({ω | ∀ k, ω ∉ R k} ∩ {_ω | (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l}) := by
    ext ω; simp only [mem_setOf_eq, firstHit_le_iff, mem_union, mem_iUnion, mem_inter_iff,
      exists_prop]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    Fl.mono hk _ (hR k)) ?_
  by_cases ht : (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l
  · have : {ω | ∀ k, ω ∉ R k} = ⋂ k, (R k)ᶜ := by ext ω; simp
    rw [this]
    exact (MeasurableSet.iInter fun k => (Fl.mono ((le_top' k).trans ht) _ (hR k)).compl).inter
      (by simp only [ht, setOf_true]; exact @MeasurableSet.univ _ (Fl l))
  · simp only [ht, setOf_false, inter_empty]; exact @MeasurableSet.empty _ (Fl l)

lemma firstHit_eq (hfin : L.carrier.Finite) {R : L.Lvl → Set Ω} {ℓ : Ω → L.Lvl} {ω : Ω}
    (h : ∀ l, ℓ ω ≤ l ↔ ω ∈ R l) : firstHit hfin R ω = ℓ ω := by
  apply le_antisymm
  · exact (firstHit_le_iff hfin R ω (ℓ ω)).2 (Or.inl ⟨ℓ ω, le_rfl, (h _).1 le_rfl⟩)
  · rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
    · exact ((h k).2 hkR).trans hk
    · exact absurd ((h ⟨L.top, top_mem L⟩).1 (show ℓ ω ≤ ⟨L.top, top_mem L⟩ from le_top' (ℓ ω)))
        (hno _)

lemma reveal_decomp (S : Setting M L) (hfin : L.carrier.Finite) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (revealF S hτ hC) ℓ) :
    (∃ s', IsStopLevel S.G s' ∧ ∀ ω, ω ∉ C → s' ω = ℓ ω) ∧
      (∃ s'', IsStopLevel S.G s'' ∧ ∀ ω, ω ∈ C → s'' ω = ℓ ω) ∧
      IsStopLevel S.G (fun ω => min (ℓ ω) (τ ω)) := by
  have hm : ∀ l, RevealSet S τ C l {ω | ℓ ω ≤ l} := fun l => measurableSet_stop_le hℓ l
  choose B1 B2 h1 h2 e using hm
  refine ⟨⟨firstHit hfin B2, firstHit_stop hfin h2, fun ω hω => firstHit_eq hfin fun l => ?_⟩,
    ⟨firstHit hfin (fun l => (B1 l ∩ {ω | τ ω ≤ l}) ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ)),
      firstHit_stop hfin fun l => ((h1 l).inter (measurableSet_stop_le hτ l)).union
        ((h2 l).inter (measurableSet_stop_le hτ l).compl), fun ω hω => firstHit_eq hfin fun l => ?_⟩, ?_⟩
  · have := e l ω; simp only [mem_setOf_eq] at this; rw [this]; tauto
  · have := e l ω; simp only [mem_setOf_eq] at this; rw [this]
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]; tauto
  · rw [isStopLevel_iff]; intro l
    have : {ω | min (ℓ ω) (τ ω) ≤ l} = {ω | τ ω ≤ l} ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ) := by
      ext ω; have := e l ω; simp only [mem_setOf_eq] at this
      simp only [mem_setOf_eq, min_le_iff, mem_union, mem_inter_iff, mem_compl_iff, this]; tauto
    rw [this]
    exact (measurableSet_stop_le hτ l).union ((h2 l).inter (measurableSet_stop_le hτ l).compl)

lemma lt_mem_stopSigma (hfin : L.carrier.Finite) {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω < s ω} := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have key : ∀ i, MeasurableSet[G i] ({ω | τ ω < s ω} ∩ {ω | τ ω ≤ i}) := by
    intro i
    have : {ω | τ ω < s ω} ∩ {ω | τ ω ≤ i} =
        ⋃ k, ⋃ (_ : k ≤ i), (({ω | τ ω ≤ k} \ {ω | τ ω < k}) ∩ {ω | s ω ≤ k}ᶜ) := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_diff, mem_compl_iff, not_le,
        not_lt, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨τ ω, h2, ⟨le_rfl, le_rfl⟩, h1⟩
      · rintro ⟨k, hk, ⟨h1, h2⟩, h3⟩
        have : τ ω = k := le_antisymm h1 h2
        exact ⟨this ▸ h3, this ▸ hk⟩
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => G.mono hk _
      (((measurableSet_stop_le hτ k).diff (measurableSet_lt_lvl hτ k)).inter
        (measurableSet_stop_le hs k).compl)
  refine measurableSet_stopSigma_of ?_ key
  have : {ω | τ ω < s ω} = ⋃ i, ({ω | τ ω < s ω} ∩ {ω | τ ω ≤ i}) := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨τ ω, h, le_rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => le_iSup_F G i (key i)

lemma eExp_indicator_coe (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    {X : Ω → EReal} (hX : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) {B : Set Ω} (hB : MeasurableSet B) :
    eExp P (B.indicator X) = ((∫ ω, B.indicator f ω ∂P : ℝ) : EReal) := by
  refine eExp_eq_coe_of_ae P (hf.indicator hB) ?_
  filter_upwards [hX] with ω hω
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h, hω]
  · simp [indicator_of_notMem h]

lemma ge_of_lstar {S : Setting M L} {F : Learning S} {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} {τ ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ) (hτF : IsStopLevel F.F τ)
    (hmeas : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω))
    (hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥)
    (hopt : ((J M u (fun ω => min (ℓ ω) (τ ω)) : ℝ) : EReal) +
        eExp M.P (fun ω => -φ (min (ℓ ω) (τ ω)) ω) ≤
      ((J M u τ : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ ω) ω)) :
    ∀ᵐ ω ∂M.P, τ ω ≤ ℓ ω := by
  classical
  haveI := M.isProb
  have hℓF := hℓ.1.1
  have hℓm := measurable_stop hℓF
  have hτm := measurable_stop hτF
  set B : Set Ω := {ω | ℓ ω < τ ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt hℓm hτm
  set ℓ1 : Ω → L.Lvl := fun ω => max (ℓ ω) (τ ω)
  set ℓm : Ω → L.Lvl := fun ω => min (ℓ ω) (τ ω)
  have h1F : IsStopLevel F.F ℓ1 := isStopLevel_max hℓF hτF
  have hmF : IsStopLevel F.F ℓm := isStopLevel_min hℓF hτF
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hτc : ∀ᵐ ω ∂M.P, Φ τ ω = ((-(φ (τ ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h
    simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  set a : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  set b : ℝ := ∫ ω, Bᶜ.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have ha : eExp M.P (B.indicator (Φ τ)) = (a : EReal) := eExp_indicator_coe M.P hτI.neg hτc hBm
  have hb : eExp M.P (Bᶜ.indicator (Φ τ)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hBm.compl
  have e1 : B.indicator (Φ ℓm) = B.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓm]; rw [min_eq_left (le_of_lt h)]
    · simp only [indicator_of_notMem h]
  have e2 : Bᶜ.indicator (Φ ℓm) = Bᶜ.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓm]
      rw [min_eq_right (not_lt.1 (show ¬ ℓ ω < τ ω from h))]
    · simp only [indicator_of_notMem h]
  have e3 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ1]; rw [max_eq_right (le_of_lt h)]
    · simp only [indicator_of_notMem h]
  have e4 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ1]
      rw [max_eq_left (not_lt.1 (show ¬ ℓ ω < τ ω from h))]
    · simp only [indicator_of_notMem h]
  set x := eExp M.P (B.indicator (Φ ℓ))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓ))
  have sm : eExp M.P (Φ ℓm) = x + (b : EReal) := by rw [eExp_split M.P _ hBm, e1, e2, hb]
  have sτ : eExp M.P (Φ τ) = (a : EReal) + (b : EReal) := by rw [eExp_split M.P _ hBm, ha, hb]
  have s1 : eExp M.P (Φ ℓ1) = (a : EReal) + y := by rw [eExp_split M.P _ hBm, e3, e4, ha]
  have sℓ : eExp M.P (Φ ℓ) = x + y := eExp_split M.P _ hBm
  have hJ := J_max_min M hu hℓm hτm
  change ((J M u ℓm : ℝ) : EReal) + eExp M.P (Φ ℓm) ≤ ((J M u τ : ℝ) : EReal) + eExp M.P (Φ τ) at hopt
  rw [sm, sτ, ← add_assoc, ← add_assoc, ereal_add_coe_le_iff] at hopt

  have hbetter : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F hu hℓF (hmeas _ hℓF), agentObj_eq F hu h1F (hmeas _ h1F)]
    change ((J M u ℓ : ℝ) : EReal) + eExp M.P (Φ ℓ) ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [sℓ, s1, ← add_assoc, ← add_assoc]
    refine add_le_add_left ?_ y
    have := add_le_add_right hopt (((J M u ℓ - J M u ℓm : ℝ)) : EReal)
    rw [← add_assoc, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at this
    have e5 : J M u ℓ - J M u ℓm + J M u ℓm = J M u ℓ := by ring
    have e6 : J M u ℓ - J M u ℓm + (J M u τ + a) = J M u ℓ1 + a := by linarith
    rw [e5, e6] at this
    rwa [EReal.coe_add] at this
  have hopt1 : IsOpt S F u φ ℓ1 := ⟨h1F, fun ℓ' hℓ' => (hℓ.1.2 ℓ' hℓ').trans hbetter⟩
  filter_upwards [hℓ.2 ℓ1 hopt1] with ω hω
  exact (le_max_right _ _).trans hω

lemma Gtop_le_top' (S : Setting M L) : S.G ⟨L.top, top_mem L⟩ ≤ Filtration.top' S.G := by
  unfold Filtration.top'; exact le_iSup (fun l => S.G l) _

lemma le_Mg (S : Setting M L) {f : Ω → ℝ≥0∞} (hf : Measurable[S.G ⟨L.top, top_mem L⟩] f) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f :=
  hf.mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

lemma offC_null {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {C : Set Ω} {ℓ s' : Ω → L.Lvl} (hs' : IsStopLevel S.G s') (heq : ∀ ω, ω ∉ C → s' ω = ℓ ω)
    (hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C) (hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0)
    (hΨ : eExp M.P (fun ω => -φ (ℓ ω) ω) ≠ ⊥) :
    M.P {ω | ℓbar ω < s' ω} = 0 := by
  classical
  by_contra hpos
  have hτ := hℓbar.1.1
  set A : Set Ω := {ω | ℓbar ω < s' ω}
  have hAσ := lt_mem_stopSigma hfin hτ hs'
  have h4 := lemma4 hℓbar huniq hprior hφ hninf hs' hAσ (fun ω h => h) hpos
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hs')
  set f : Ω → ℝ≥0∞ := A.indicator (fun ω => (φ (s' ω) ω).toENNReal)
  have hfG : Measurable[S.G ⟨L.top, top_mem L⟩] f :=
    (measurable_ereal_toENNReal.comp (phi_stop_meas_G hφ.1.2.1 hs')).indicator hAG
  have hprod := lintegral_mul_xi S hξ hind (le_Mg S hfG) (1 / 2)
  have hfA : ∫⁻ ω, f ω ∂M.P = ⊤ := by
    rw [lintegral_indicator (S.G.le _ _ hAG)]; exact h4
  rw [hfA, ENNReal.top_mul hhalf] at hprod
  apply hΨ
  unfold eExp
  rw [if_pos]
  refine top_le_iff.1 (hprod ▸ lintegral_mono fun ω => ?_)
  by_cases h : ω ∈ A ∧ 1 / 2 ≤ ξ ω
  · have hl : s' ω = ℓ ω := heq ω (hN ω h.2)
    simp only [f, indicator_of_mem h.1, indicator_of_mem (show ω ∈ {ω | 1 / 2 ≤ ξ ω} from h.2),
      Pi.one_apply, mul_one, neg_neg, hl, le_refl]
  · by_cases hA : ω ∈ A
    · have : ω ∉ {ω | 1 / 2 ≤ ξ ω} := fun h' => h ⟨hA, h'⟩
      simp only [indicator_of_notMem this, mul_zero, zero_le]
    · simp only [f, indicator_of_notMem hA, zero_mul, zero_le]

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

lemma int_C (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {A' : Set Ω} (hA' : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) {h : Ω → ℝ}
    (hh : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h)
    (hhi : Integrable h M.P) :
    ∫ ω, (A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2})).indicator h ω ∂M.P =
      ∫ ω, A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hA'Mg := set_Mg S hA'
  have hA'm : MeasurableSet A' := hMg _ hA'Mg
  set h0 : Ω → ℝ := A'.indicator (fun ω => (1 - M.θ ω) * h ω)
  set h1 : Ω → ℝ := A'.indicator (fun ω => M.θ ω * h ω)
  have hh0 : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h0 :=
    (((measurable_const.sub (θ_meas_Mg S)).mul hh)).indicator hA'Mg
  have hh1 : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h1 :=
    ((θ_meas_Mg S).mul hh).indicator hA'Mg
  have hb0 : ∀ ω, |h0 ω| ≤ |h ω| := fun ω => by
    simp only [h0]; by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, abs_mul]
      rcases M.θ_binary ω with e | e <;> rw [e] <;> norm_num
    · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hb1 : ∀ ω, |h1 ω| ≤ |h ω| := fun ω => by
    simp only [h1]; by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, abs_mul]
      rcases M.θ_binary ω with e | e <;> rw [e] <;> norm_num
    · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hi0 : Integrable h0 M.P := hhi.abs.mono' (hh0.mono hMg le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb0 ω)
  have hi1 : Integrable h1 M.P := hhi.abs.mono' (hh1.mono hMg le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb1 ω)
  have hind01 : ∀ (g : Ω → ℝ) (c : ℝ), Integrable g M.P → (∀ ω, |g ω| ≤ |h ω|) →
      Integrable (fun ω => g ω * {ω | ξ ω < c}.indicator 1 ω) M.P := by
    intro g c hg _
    refine hg.abs.mono' (hg.1.mul ((measurable_one.indicator (hξ measurableSet_Iio)).aestronglyMeasurable))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hω : ω ∈ {ω | ξ ω < c}
    · rw [indicator_of_mem hω]; simp
    · rw [indicator_of_notMem hω]; simp
  have hpt : (A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2})).indicator h =
      fun ω => h0 ω * {ω | ξ ω < 1 / 2}.indicator 1 ω + h1 ω * {ω | ξ ω < η / 2}.indicator 1 ω := by
    funext ω
    simp only [h0, h1, Set.indicator_apply, mem_inter_iff, mem_union, mem_setOf_eq, Pi.one_apply]
    rcases M.θ_binary ω with e | e <;> by_cases hω : ω ∈ A' <;> simp only [e, hω] <;>
      split_ifs <;> norm_num at * <;> linarith
  rw [hpt, integral_add (hind01 h0 _ hi0 hb0) (hind01 h1 _ hi1 hb1),
    integral_mul_xi S hξ hind hh0, integral_mul_xi S hξ hind hh1,
    realMeas_xi M hξ hmap (by norm_num) (by norm_num), realMeas_xi M hξ hmap (by linarith) (by linarith)]
  have hpt2 : (A'.indicator fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω) =
      fun ω => (1 / 2) * h0 ω + (η / 2) * h1 ω := by
    funext ω; simp only [h0, h1]
    by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω]; ring
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_notMem hω]; ring
  rw [hpt2, integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  ring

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

lemma firstHit_mem' (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) {ω : Ω} (hex : ∃ k, ω ∈ R k) :
    ω ∈ R (firstHit hfin R ω) := by
  rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
  · have h2 : firstHit hfin R ω ≤ k := (firstHit_le_iff hfin R ω k).2 (Or.inl ⟨k, le_rfl, hkR⟩)
    rwa [le_antisymm h2 hk]
  · obtain ⟨k, hk⟩ := hex; exact absurd hk (hno k)

lemma integrable_phi_const {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi S φ) (l : L.Lvl) :
    Integrable (fun ω => (φ l ω).toReal) M.P :=
  memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨fun _ => l, isStopLevel_const _ _⟩)

lemma eExp_negphi_top {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {c : Ω → L.Lvl} (hcm : Measurable (fun ω => φ (c ω) ω))
    (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) :
    eExp M.P (fun ω => -φ (c ω) ω) = ⊤ := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set B : Ω → ℝ := fun ω => ∑ l, |(φ l ω).toReal|
  have hB : Integrable B M.P := integrable_finset_sum _ fun l _ => (integrable_phi_const hφ l).abs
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
      have h1 : |(φ (c ω) ω).toReal| ≤ B ω :=
        Finset.single_le_sum (f := fun l => |(φ l ω).toReal|) (fun l _ => abs_nonneg _)
          (Finset.mem_univ (c ω))
      rw [h, EReal.toReal_coe] at h1
      exact (le_abs_self x).trans h1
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

lemma agentObj_top {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) : agentObj S F u φ c = ⊤ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm, eExp_negphi_top hfin hφ.1 hcm hnt hbot, EReal.coe_add_top]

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

open Classical in

noncomputable def lastNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) (ω : Ω) : L.Lvl :=
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  if h : (Finset.univ.filter (fun k => φ k ω ≠ ⊤)).Nonempty then
    (Finset.univ.filter (fun k => φ k ω ≠ ⊤)).max' h else L.bot

lemma le_lastNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) {ω : Ω} {k : L.Lvl}
    (hk : φ k ω ≠ ⊤) : k ≤ lastNP hfin φ ω := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold lastNP
  split_ifs with h
  · exact Finset.le_max' _ k (by simp [hk])
  · exact absurd ⟨k, by simp [hk]⟩ h

lemma lastNP_ne_top (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) {ω : Ω}
    (hex : ∃ k, φ k ω ≠ ⊤) : φ (lastNP hfin φ ω) ω ≠ ⊤ := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold lastNP
  split_ifs with h
  · have hm := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  · obtain ⟨k, hk⟩ := hex; exact absurd ⟨k, by simp [hk]⟩ h

lemma lastNP_le_iff (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) (ω : Ω) (l : L.Lvl) :
    lastNP hfin φ ω ≤ l ↔ ∀ k, l < k → φ k ω = ⊤ := by
  constructor
  · intro h k hk
    by_contra hne
    exact absurd ((le_lastNP hfin φ hne).trans h) (not_le.2 hk)
  · intro h
    by_cases hex : ∃ k, φ k ω ≠ ⊤
    · by_contra hlt
      exact lastNP_ne_top hfin φ hex (h _ (not_le.1 hlt))
    · push_neg at hex
      have : lastNP hfin φ ω = L.bot := by
        classical
        haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
        unfold lastNP
        rw [dif_neg]
        rintro ⟨k, hk⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk (hex k)
      rw [this]; exact bot_le' l

lemma measurable_lastNP (hfin : L.carrier.Finite) {m : MeasurableSpace Ω} {φ : L.Lvl → Ω → EReal}
    (hφ : ∀ l, Measurable[m] (φ l)) : Measurable[m] (lastNP hfin φ) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hle : ∀ i : L.Lvl, MeasurableSet[m] {ω | lastNP hfin φ ω ≤ i} := by
    intro i
    have e : {ω | lastNP hfin φ ω ≤ i} = ⋂ k : L.Lvl, {ω | i < k → φ k ω = ⊤} := by
      ext ω; simp only [mem_setOf_eq, mem_iInter, lastNP_le_iff]
    rw [e]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : i < k
    · simp only [hk, true_implies]; exact hφ k (measurableSet_singleton ⊤)
    · simp only [hk, false_implies, setOf_true]; exact @MeasurableSet.univ _ m
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  rcases stop_real_le (lastNP hfin φ) r with ⟨i, _, heq⟩ | heq
  · rw [heq]; exact hle i
  · rw [heq]; exact @MeasurableSet.empty _ m

def zpSig (Z P : Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom ({B | MeasurableSet B ∧ B ⊆ Z} ∪ {P})

lemma zpSig_le {Z P : Set Ω} (hP : MeasurableSet P) : zpSig Z P ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun B hB => ?_
  rcases hB with ⟨hB, -⟩ | hB
  · exact hB
  · rw [mem_singleton_iff.1 hB]; exact hP

def mixF (S : Setting M L) (Z P : Set Ω) (hP : MeasurableSet P) : Filtration L.Lvl m0 :=
  ⟨fun l => S.G l ⊔ zpSig Z P, fun _ _ hij => sup_le_sup_right (S.G.mono hij) _,
    fun l => sup_le (S.G.le l) (zpSig_le hP)⟩

def mixL (S : Setting M L) (hfin : L.carrier.Finite) (Z P : Set Ω) (hP : MeasurableSet P) :
    Learning S :=
  ⟨mixF S Z P hP, rc_of_finite hfin _, fun _ => le_sup_left⟩

lemma mixF_sub {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {B : Set Ω}
    (hB : MeasurableSet B) (hBZ : B ⊆ Z) : MeasurableSet[mixF S Z P hP l] B :=
  (le_sup_right : zpSig Z P ≤ S.G l ⊔ zpSig Z P) _
    (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hB, hBZ⟩))

lemma mixF_P {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) :
    MeasurableSet[mixF S Z P hP l] P :=
  (le_sup_right : zpSig Z P ≤ S.G l ⊔ zpSig Z P) _
    (MeasurableSpace.measurableSet_generateFrom (Or.inr rfl))

lemma mixF_G {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {B : Set Ω}
    (hB : MeasurableSet[S.G l] B) : MeasurableSet[mixF S Z P hP l] B :=
  (le_sup_left : S.G l ≤ S.G l ⊔ zpSig Z P) _ hB

lemma isStopLevel_mix_of_G {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P}
    {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) : IsStopLevel (mixF S Z P hP) τ :=
  isStopLevel_iff.2 fun i => mixF_G i (measurableSet_stop_le hτ i)

open Classical in

lemma isStopLevel_paste {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P}
    (hZ : MeasurableSet Z) {c₁ c₂ : Ω → L.Lvl} (h₁ : Measurable c₁)
    (h₂ : IsStopLevel (mixF S Z P hP) c₂) :
    IsStopLevel (mixF S Z P hP) (fun ω => if ω ∈ Z then c₁ ω else c₂ ω) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | (if ω ∈ Z then c₁ ω else c₂ ω) ≤ i} =
      (Z ∩ {ω | c₁ ω ≤ i}) ∪ (Zᶜ ∩ {ω | c₂ ω ≤ i}) := by
    ext ω; by_cases hω : ω ∈ Z <;> simp [hω]
  rw [e]
  refine MeasurableSet.union (mixF_sub i (hZ.inter (measurableSet_le h₁ measurable_const))
    inter_subset_left) (MeasurableSet.inter ?_ (measurableSet_stop_le h₂ i))
  exact (mixF_sub (S := S) (hP := hP) i hZ subset_rfl).compl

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

lemma mixF_le_cell {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {K : Set Ω}
    (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P ∨ Disjoint K P) : mixF S Z P hP l ≤ cellSig (S.G l) K := by
  refine sup_le (fun A hA => ⟨A, hA, rfl⟩) (MeasurableSpace.generateFrom_le fun B hB => ?_)
  rcases hB with ⟨_, hBZ⟩ | hB
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hKZ hω.2 (hBZ hω.1)
  · rw [mem_singleton_iff.1 hB]
    rcases hKP with h | h
    · exact ⟨univ, @MeasurableSet.univ _ (S.G l), by rw [univ_inter, inter_eq_right.2 h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (S.G l), by rw [empty_inter, inter_comm, h.inter_eq]⟩

lemma cell_rep {S : Setting M L} (hfin : L.carrier.Finite) {Z P : Set Ω} {hP : MeasurableSet P}
    {K : Set Ω} (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P ∨ Disjoint K P) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (mixF S Z P hP) ℓ) :
    ∃ τ, IsStopLevel S.G τ ∧ ∀ ω ∈ K, ℓ ω = τ ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hc : ∀ l, ∃ G, MeasurableSet[S.G l] G ∧ {ω | ℓ ω ≤ l} ∩ K = G ∩ K := fun l =>
    mixF_le_cell l hKZ hKP _ (measurableSet_stop_le hℓ l)
  choose G hG e using hc
  set R : L.Lvl → Set Ω := fun l => ⋃ k, ⋃ (_ : k ≤ l), G k
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => S.G.mono hk _ (hG k)
  refine ⟨firstHit hfin R, firstHit_stop hfin hR, fun ω hω => (firstHit_eq hfin fun l => ?_).symm⟩
  have hk : ∀ k, ℓ ω ≤ k ↔ ω ∈ G k := fun k => by
    have := congrArg (fun X => ω ∈ X) (e k)
    simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff, hω, and_true] at this
    exact this
  simp only [R, mem_iUnion, exists_prop]
  constructor
  · intro h; exact ⟨l, le_rfl, (hk l).1 h⟩
  · rintro ⟨k, hkl, hkG⟩; exact ((hk k).2 hkG).trans hkl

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

lemma ae_exists_ne_top {φ : L.Lvl → Ω → EReal} (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0) :
    ∀ᵐ ω ∂M.P, ∃ k, φ k ω ≠ ⊤ := by
  rw [ae_iff]; simpa only [not_exists, not_not] using hQ0

open Classical in

theorem mix_regime {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {P : Set Ω} (hP : MeasurableSet P)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl}
    (hℓ : IsLStar S (mixL S hfin {ω | ξ ω < ε} P hP) u φ ℓ)
    {ρ : Ω → L.Lvl} (hρ : IsStopLevel (mixF S {ω | ξ ω < ε} P hP) ρ)
    (hρf : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → φ (ρ ω) ω ≠ ⊤) :
    (∀ᵐ ω ∂M.P, ξ ω < ε → ℓ ω = lastNP hfin φ ω) ∧ (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧
      (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set F : Learning S := mixL S hfin Z P hP with hFdef
  set A : Set Ω := {ω | φ (s ω) ω = ⊥} with hAdef
  set lam : Ω → L.Lvl := lastNP hfin φ with hlam
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    phi_stop_meas_G hφ.2.1 hs (measurableSet_singleton ⊥)
  have hAMg := set_Mg S hAG
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  have hlamm : Measurable lam := measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.le l) le_rfl
  have hsm := measurable_stop hs

  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  set Z2 : Set Ω := {ω | ε / 2 ≤ ξ ω ∧ ξ ω < ε} with hZ2
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hZ2m : MeasurableSet Z2 :=
    (measurableSet_le measurable_const hξ).inter (measurableSet_lt hξ measurable_const)
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hsb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind hAMg (by linarith) (by linarith)
  have hAZ : M.P.real (A ∩ Z) = M.P.real A * ε := realMeas_inter_xi S hξ hmap hind hAMg hε0.le hε1
  have hA2 : M.P.real (A ∩ Z2) = M.P.real A * (ε / 2) := by
    have e : A ∩ Z = (A ∩ Z1) ∪ (A ∩ Z2) := by
      ext ω; simp only [hZdef, hZ1, hZ2, mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨ha, hz⟩
        by_cases h : ξ ω < ε / 2
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, not_lt.1 h, hz⟩
      · rintro (⟨ha, h⟩ | ⟨ha, -, h⟩)
        · exact ⟨ha, by linarith⟩
        · exact ⟨ha, h⟩
    have hd : Disjoint (A ∩ Z1) (A ∩ Z2) := by
      rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨-, h2, -⟩
      simp only [hZ1, mem_setOf_eq] at h1; linarith
    have := measureReal_union (μ := M.P) hd (hAm.inter hZ2m)
    rw [← e, hAZ, hA1] at this
    linarith
  have hpos : ∀ T : Set Ω, MeasurableSet T → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      M.P (A ∩ T) ≠ 0 := by
    intro T _ hT h0
    have : M.P.real (A ∩ T) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hT] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  have hex := ae_exists_ne_top hQ0

  let c : Set Ω → Ω → L.Lvl := fun T ω => if ω ∈ Z then (if ω ∈ A ∩ T then s ω else lam ω) else ρ ω
  have hcF : ∀ T, MeasurableSet T → IsStopLevel F.F (c T) := fun T hT =>
    isStopLevel_paste hZm (Measurable.ite (hAm.inter hT) hsm hlamm) hρ
  have hcopt : ∀ T, MeasurableSet T → T ⊆ Z → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      agentObj S F u φ (c T) = ⊤ := by
    intro T hT hTZ hTr
    refine agentObj_top hfin hφ F hu (hcF T hT) ?_ ?_
    · filter_upwards [hex, hρf] with ω hω hωρ
      by_cases hz : ω ∈ Z
      · by_cases ha : ω ∈ A ∩ T
        · simp only [c, if_pos hz, if_pos ha]
          have : φ (s ω) ω = ⊥ := ha.1
          rw [this]; exact bot_ne_top
        · simp only [c, if_pos hz, if_neg ha]; exact lastNP_ne_top hfin φ hω
      · simp only [c, if_neg hz]
        exact hωρ (not_lt.1 hz)
    · refine fun h0 => hpos T hT hTr (measure_mono_null (fun ω hω => ?_) h0)
      have hz : ω ∈ Z := hTZ hω.2
      simp only [c, mem_setOf_eq, if_pos hz, if_pos hω]
      exact hω.1
  have hZ1Z : Z1 ⊆ Z := fun ω (h : ξ ω < ε / 2) => show ξ ω < ε by linarith
  have hZ2Z : Z2 ⊆ Z := fun ω h => h.2
  have hc1 := hcopt Z1 hZ1m hZ1Z hA1
  have hc2 := hcopt Z2 hZ2m hZ2Z hA2
  have hle : ∀ T, MeasurableSet T → agentObj S F u φ (c T) = ⊤ → ∀ᵐ ω ∂M.P, c T ω ≤ ℓ ω :=
    fun T hT htop => hℓ.2 _ ⟨hcF T hT, fun ℓ' _ => by rw [htop]; exact le_top⟩
  have hl1 := hle Z1 hZ1m hc1
  have hl2 := hle Z2 hZ2m hc2
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hc1 ▸ hℓ.1.2 _ (hcF Z1 hZ1m))
  have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)
  refine ⟨?_, hfin', ?_⟩
  · filter_upwards [hl1, hl2, hfin'] with ω h1 h2 hf hz
    have hzZ : ω ∈ Z := hz
    refine le_antisymm (le_lastNP hfin φ hf) ?_
    by_cases hz1 : ω ∈ Z1
    · have hn : ω ∉ A ∩ Z2 := fun h => by
        have := h.2.1; simp only [hZ1, mem_setOf_eq] at hz1; linarith
      simp only [c, if_pos hzZ, if_neg hn] at h2
      exact h2
    · have hn : ω ∉ A ∩ Z1 := fun h => hz1 h.2
      simp only [c, if_pos hzZ, if_neg hn] at h1
      exact h1
  · filter_upwards [hl1] with ω h1 hz
    have hz' : ω ∉ Z := fun h => absurd h (not_lt.2 hz)
    simp only [c, if_neg hz'] at h1
    exact h1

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

lemma G_le_MgS (S : Setting M L) (l : L.Lvl) : S.G l ≤ MgS S := by
  unfold MgS Filtration.top'
  exact (le_iSup (fun l => S.G l) l).trans le_sup_right

lemma meas_MgS_of_stop {S : Setting M L} {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) :
    Measurable[MgS S] τ :=
  (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

lemma meas_MgS_lastNP {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : Measurable[MgS S] (lastNP hfin φ) :=
  measurable_lastNP hfin fun l => (hφ.1 l).mono (G_le_MgS S l) le_rfl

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

lemma J_paste (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {w : StatePayoff} (hw : ContW L w) {ℓ1 ℓ2 : Ω → L.Lvl} (h1 : Measurable[MgS S] ℓ1)
    (h2 : Measurable[MgS S] ℓ2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    J M w (fun ω => if ξ ω < c then ℓ1 ω else ℓ2 ω) = c * J M w ℓ1 + (1 - c) * J M w ℓ2 := by
  haveI := M.isProb
  have hm1 := measurable_rv_MgS S hw h1
  have hm2 := measurable_rv_MgS S hw h2
  have hi1 : Integrable (rv M w ℓ1) M.P := integrable_rv M hw (h1.mono (MgS_le S) le_rfl)
  have hi2 : Integrable (rv M w ℓ2) M.P := integrable_rv M hw (h2.mono (MgS_le S) le_rfl)
  have hZ : MeasurableSet {ω | ξ ω < c} := hξ measurableSet_Iio
  have e : rv M w (fun ω => if ξ ω < c then ℓ1 ω else ℓ2 ω) = fun ω =>
      {ω | ξ ω < c}.indicator (rv M w ℓ1) ω +
        (rv M w ℓ2 ω - {ω | ξ ω < c}.indicator (rv M w ℓ2) ω) := by
    funext ω; by_cases hω : ξ ω < c <;> simp [rv, Set.indicator, hω]
  unfold J
  rw [e]
  rw [integral_add (f := fun ω => {ω | ξ ω < c}.indicator (rv M w ℓ1) ω)
    (g := fun ω => rv M w ℓ2 ω - {ω | ξ ω < c}.indicator (rv M w ℓ2) ω)
    (hi1.indicator hZ) (hi2.sub (hi2.indicator hZ)),
    integral_sub hi2 (hi2.indicator hZ), integral_xi_ind S hξ hmap hind hm1 hc0 hc1,
    integral_xi_ind S hξ hmap hind hm2 hc0 hc1]
  ring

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

lemma J_congr_ae {w : StatePayoff} {ℓ ℓ' : Ω → L.Lvl} (h : ℓ =ᵐ[M.P] ℓ') :
    J M w ℓ = J M w ℓ' :=
  integral_congr_ae (h.mono fun ω hω => by simp only [rv, hω])

lemma v_prefs (M : Model Ω) : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

lemma sb_lb {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) (F : Learning S)
    {m : Ω → L.Lvl} (hm : IsStopLevel F.F m) (hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) :
    J M M.v m ≤ outcome S F M.v (sandbox ℓbar) := by
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hℓbar
  obtain ⟨hL, he⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F M.v (v_prefs M))
  have h1 := hL.1.2 m hm
  rw [agentObj_sandbox F hvW hτm hm, if_pos hmle, agentObj_sandbox F hvW hτm hL.1.1] at h1
  rw [he, payVal_eq M hL.1.1 hvW]
  split_ifs at h1 with hc
  · exact EReal.coe_le_coe_iff.1 h1
  · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)

noncomputable def firstNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) : Ω → L.Lvl :=
  firstHit hfin (fun l => {ω | φ l ω ≠ ⊤})

lemma firstNP_stop {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : IsStopLevel S.G (firstNP hfin φ) :=
  firstHit_stop hfin fun l => (hφ.1 l (measurableSet_singleton ⊤)).compl

lemma firstNP_fin (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0) : ∀ᵐ ω ∂M.P, φ (firstNP hfin φ ω) ω ≠ ⊤ :=
  (ae_exists_ne_top hQ0).mono fun ω h => firstHit_mem' hfin (fun l => {ω | φ l ω ≠ ⊤}) h

theorem mix_kappa {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ τ, IsStopLevel S.G τ ∧ (∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤) ∧
      (∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ τ ω) ∧
      outcome S (mixL S hfin {ω | ξ ω < ε} ∅ MeasurableSet.empty) M.v φ =
        ε * J M M.v (lastNP hfin φ) + (1 - ε) * J M M.v τ := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set F : Learning S := mixL S hfin {ω | ξ ω < ε} ∅ MeasurableSet.empty with hF
  obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F M.v (v_prefs M))
  set ℓ := lstar S F M.v φ with hℓdef
  have hρ0 := firstNP_stop hfin hφ.1
  have reg := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind hε0 hε1.le MeasurableSet.empty hvW hL
    (isStopLevel_mix_of_G hρ0) ((firstNP_fin hfin hQ0).mono fun ω h _ => h)
  obtain ⟨τ, hτ, hτeq⟩ := cell_rep hfin (Z := {ω | ξ ω < ε}) (P := ∅)
    (hP := MeasurableSet.empty) (K := {ω | ε ≤ ξ ω})
    (fun ω (h : ε ≤ ξ ω) (h' : ξ ω < ε) => absurd h' (not_lt.2 h))
    (Or.inr (disjoint_empty _)) hL.1.1
  have hτMg := meas_MgS_of_stop hτ

  have hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    have hBm : MeasurableSet[MgS S] {ω | φ (τ ω) ω = ⊤} :=
      ((Gtop_le_top' S).trans le_sup_right) _ (phi_stop_meas_G hφ.2.1 hτ (measurableSet_singleton ⊤))
    have h0 : M.P ({ω | φ (τ ω) ω = ⊤} ∩ {ω | ε ≤ ξ ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 reg.2.1)
      simp only [mem_setOf_eq, not_not]
      rw [hτeq ω hω.2]; exact hω.1
    have := null_of_xi_ge S hξ hmap hind hBm hε0.le hε1 h0
    rw [ae_iff]; simpa only [not_not] using this
  refine ⟨τ, hτ, hτf, fun ρ hρ hρf => ?_, ?_⟩
  · have reg' := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind hε0 hε1.le MeasurableSet.empty hvW hL
      (isStopLevel_mix_of_G hρ) (hρf.mono fun ω h _ => h)
    have hBm : MeasurableSet[MgS S] {ω | τ ω < ρ ω} :=
      measurableSet_lt (meas_MgS_of_stop hτ) (meas_MgS_of_stop hρ)
    have h0 : M.P ({ω | τ ω < ρ ω} ∩ {ω | ε ≤ ξ ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 reg'.2.2)
      simp only [mem_setOf_eq, _root_.not_imp]
      refine ⟨hω.2, ?_⟩
      rw [hτeq ω hω.2]; exact not_le.2 hω.1
    have := null_of_xi_ge S hξ hmap hind hBm hε0.le hε1 h0
    rw [ae_iff]; simpa only [not_le] using this
  · rw [he, payVal_eq M hL.1.1 hvW, ← J_paste S hξ hmap hind hvW (meas_MgS_lastNP hfin hφ.1) hτMg
      hε0.le hε1.le]
    refine J_congr_ae ?_
    filter_upwards [reg.1] with ω h1
    by_cases hω : ξ ω < ε
    · simp only [if_pos hω]; exact h1 hω
    · simp only [if_neg hω]; exact hτeq ω (not_lt.1 hω)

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

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma bad_gap (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a < b → m ≤ v.bad a - v.bad b := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set T : Finset (L.Lvl × L.Lvl) := Finset.univ.filter (fun p => p.1 < p.2)
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun p => v.bad p.1 - v.bad p.2) hT
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨v.bad p.1 - v.bad p.2, sub_pos.2 (bad_lt hv hp'), fun a b hab => hmin (a, b) ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩ hT⟩

lemma fin_vals {x y : EReal} {n : ℝ} (h1 : x ≤ (n : EReal)) (h2 : ((-n : ℝ) : EReal) ≤ y)
    (h3 : y ≤ x + (n : EReal)) :
    x = ((x.toReal : ℝ) : EReal) ∧ y = ((y.toReal : ℝ) : EReal) ∧ x.toReal ≤ n ∧ -n ≤ y.toReal ∧
      y.toReal ≤ x.toReal + n := by
  induction x using EReal.rec with
  | bot => exfalso; rw [EReal.bot_add] at h3; exact absurd (h2.trans h3) (by simp)
  | top => exact absurd h1 (by simp)
  | coe x =>
    induction y using EReal.rec with
    | bot => exact absurd h2 (by simp)
    | top => exfalso; exact absurd h3 (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
      rw [EReal.coe_le_coe_iff] at h1 h2
      simp only [EReal.toReal_coe]
      exact ⟨trivial, trivial, h1, h2, h3⟩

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

lemma measurable_rv_Mg (S : Setting M L) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] ℓ) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have hθ := θ_meas_Mg S
  exact (hθ.mul (measurable_comp_lvl hℓ hw.1)).add ((hθ.const_sub 1).mul (measurable_comp_lvl hℓ hw.2))

lemma agent_pt {θ η α κ C0 C1 n gs gσ gτ bs bσ i : ℝ} (hθ : θ = 0 ∨ θ = 1) (hαη : η * α = κ)
    (hκ : 0 ≤ κ) (hη1 : η ≤ 1) (hn : 0 ≤ n) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (k1 : gσ - gs ≤ C1) (k2 : gs - gτ ≤ C1) (k3 : bσ - bs ≤ C0)
    (hH : i = 1 ∨ (i = 0 ∧ gσ = gτ)) :
    κ / 2 * (θ * (gs - gτ)) - κ * C1 * i - (C0 + 3 * n) / 2 * 1 ≤
      ((1 - θ) * (1 / 2) + θ * (η / 2)) *
        (α * (θ * gs) + (1 - θ) * bs - (α * (θ * gσ) + (1 - θ) * bσ) - 3 * n) := by
  subst hαη
  have h1 := mul_le_mul_of_nonneg_left k1 hκ
  have h2 := mul_le_mul_of_nonneg_left k2 hκ
  have h3 : η * n ≤ n := mul_le_of_le_one_left hn hη1
  have h4 := mul_nonneg hκ hC1
  rcases hθ with rfl | rfl <;> rcases hH with rfl | ⟨rfl, h⟩
  · linarith
  · linarith
  · linarith
  · rw [h]; linarith

lemma principal_pt {θ η C1 mg gσ gτ bσ bτ j : ℝ} (hθ : θ = 0 ∨ θ = 1) (hη : 0 ≤ η)
    (hC1 : 0 ≤ C1) (k1 : gσ - gτ ≤ C1)
    (hH : (j = 1 - θ ∧ mg ≤ bτ - bσ) ∨ (j = 0 ∧ gσ = gτ ∧ bσ = bτ)) :
    ((1 - θ) * (1 / 2) + θ * (η / 2)) * (θ * gσ + (1 - θ) * bσ - (θ * gτ + (1 - θ) * bτ)) ≤
      η * C1 / 2 * 1 - mg / 2 * j := by
  have h1 := mul_le_mul_of_nonneg_left k1 hη
  have h2 := mul_nonneg hη hC1
  rcases hθ with rfl | rfl <;> rcases hH with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
  · linarith
  · rw [h, h']; linarith
  · linarith
  · rw [h, h']; linarith

lemma weight_int (M : Model Ω) {h : Ω → ℝ} (hhi : Integrable h M.P) (hhm : Measurable h)
    {A' : Set Ω} (hA' : MeasurableSet A') {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Integrable (A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω)) M.P := by
  refine hhi.abs.mono' (((((M.θ_meas.const_sub 1).mul_const (1 / 2)).add
    (M.θ_meas.mul_const (η / 2))).mul hhm).indicator hA').aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : ω ∈ A'
  · rw [indicator_of_mem hω, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases M.θ_binary ω with e | e <;> rw [e] <;> rw [abs_le] <;> constructor <;> linarith
  · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

lemma neg_le_two {x y : EReal} {n : ℝ} (h1 : ((-n : ℝ) : EReal) ≤ y) (h2 : y ≤ x + (n : EReal)) :
    -x ≤ ((2 * n : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_add] at h2; exact absurd (h1.trans h2) (by simp)
  | top => simp
  | coe x =>
    have := h1.trans h2
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith

theorem core_contra {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {n δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hA' : ∀ ω ∈ A', ℓbar ω < s ω ∧ φ (s ω) ω ≤ (n : EReal) ∧ ((-n : ℝ) : EReal) ≤ φ (ℓbar ω) ω ∧
      ∀ l : L.Lvl, φ (ℓbar ω) ω ≤ φ l ω + (n : EReal))
    (hq : ∀ B : Set Ω, MeasurableSet[S.G ⟨L.top, top_mem L⟩] B → B ⊆ A' →
      δ * M.P.real B ≤ ∫ ω in B, (1 - M.θ ω) ∂M.P) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set τ := ℓbar with hτdef
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hGMg : ∀ {f : Ω → ℝ}, Measurable[S.G topL] f →
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f :=
    fun hf => hf.mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hθMg := θ_meas_Mg S

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  obtain ⟨C0', hC0'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  set C0 : ℝ := 2 * C0' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC0 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C0 := fun a b => by
    have := hC0' a; have := hC0' b; rw [abs_le] at *; simp only [C0]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨mg, hmg, hgap⟩ := bad_gap hfin M.hv

  set ps : Ω → ℝ := fun ω => (φ (s ω) ω).toReal
  set pt : Ω → ℝ := fun ω => (φ (τ ω) ω).toReal
  have hv' : ∀ ω ∈ A', φ (s ω) ω = ((ps ω : ℝ) : EReal) ∧ φ (τ ω) ω = ((pt ω : ℝ) : EReal) ∧
      ps ω ≤ n ∧ -n ≤ pt ω ∧ pt ω ≤ ps ω + n := fun ω hω =>
    fin_vals (hA' ω hω).2.1 (hA' ω hω).2.2.1 ((hA' ω hω).2.2.2 (s ω))
  have hpsm : Measurable[S.G topL] ps := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hs)
  have hptm : Measurable[S.G topL] pt := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hτ)
  set ps' : Ω → ℝ := A'.indicator ps
  have hps'm : Measurable[S.G topL] ps' := hpsm.indicator hA'G
  have hps'b : ∀ ω, |ps' ω| ≤ 2 * n := fun ω => by
    by_cases hω : ω ∈ A'
    · simp only [ps', indicator_of_mem hω]; obtain ⟨_, _, h1, h2, h3⟩ := hv' ω hω
      rw [abs_le]; constructor <;> linarith
    · simp only [ps', indicator_of_notMem hω, abs_zero]; linarith
  have hps'I : Integrable ps' M.P := (integrable_const (2 * n)).mono'
    (hps'm.mono hGm le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hps'b ω)

  have hsm := measurable_stop hs
  have hτm := measurable_stop hτ
  set g1 : ℝ := ∫ ω, A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) ω ∂M.P
  have hg1 : 0 < g1 := by
    have hnn : 0 ≤ᵐ[M.P] A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      ae_of_all _ fun ω => by
        by_cases hω : ω ∈ A'
        · simp only [Pi.zero_apply, indicator_of_mem hω]
          exact mul_nonneg (θ_nonneg M ω) (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))
        · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hmeas : Measurable (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      M.θ_meas.mul ((measurable_comp_lvl hsm hvW.1).sub (measurable_comp_lvl hτm hvW.1))
    have hint : Integrable (A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω)))) M.P := by
      refine ((integrable_const C1).mono' (hmeas.indicator hA'm).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_))
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ A'
      · rw [indicator_of_mem hω, abs_mul, abs_of_nonneg (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))]
        calc |M.θ ω| * _ ≤ 1 * C1 := mul_le_mul (θ_abs_le M ω) (hC1 _ _)
              (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le)) zero_le_one
          _ = C1 := one_mul _
      · rw [indicator_of_notMem hω, abs_zero]; exact hC1pos.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    have hA'top : MeasurableSet[Filtration.top' S.G] A' := Gtop_le_top' S _ hA'G
    have hgood := pos_good (S := S) hp0 hA'top hA'pos
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hgood) (measure_mono fun ω hω => ?_)
    obtain ⟨hωA, hθ⟩ := hω
    simp only [Function.mem_support, indicator_of_mem hωA, mem_setOf_eq.mp hθ, one_mul]
    exact (sub_pos.2 (good_lt M.hv (hA' ω hωA).1)).ne'

  set κ : ℝ := (C0 + 6 * n + 2) / g1
  have hκ : 0 < κ := div_pos (by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith) hg1
  have hκg : κ * g1 = C0 + 6 * n + 2 := div_mul_cancel₀ _ hg1.ne'
  set p0 : ℝ := 1 / (κ * C1)
  have hp0pos : 0 < p0 := div_pos one_pos (mul_pos hκ hC1pos)
  set η : ℝ := min 1 (min κ (mg * δ * p0 / (C1 + 1)))
  have hηpos : 0 < η := lt_min one_pos (lt_min hκ (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηκ : η ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hηC : η * C1 < mg * δ * p0 := by
    have h1 : η ≤ mg * δ * p0 / (C1 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < mg * δ * p0 := by positivity
    calc η * C1 ≤ mg * δ * p0 / (C1 + 1) * C1 := mul_le_mul_of_nonneg_right h1 hC1pos.le
      _ < mg * δ * p0 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set α : ℝ := κ / η
  have hα : 1 ≤ α := by rw [le_div_iff₀ hηpos]; linarith
  have hαη : α * η = κ := div_mul_cancel₀ _ hηpos.ne'
  set u : StatePayoff := M.v.comp (kink α)
  have hu : u ∈ AgentPrefs M.v := kink_mem hα
  have huW : ContW L u := contW_of_prefs L M.hv hu
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω =
      α * (M.θ ω * M.v.good (ℓ ω)) + (1 - M.θ ω) * M.v.bad (ℓ ω) :=
    fun ℓ ω => rv_kink M.hv hα M rfl ℓ ω
  clear_value u α

  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  set C : Set Ω := A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2}) with hCdef
  have hCm : MeasurableSet C := hA'm.inter
    (((M.θ_meas (measurableSet_singleton 0)).inter (hξm measurableSet_Iio)).union
      ((M.θ_meas (measurableSet_singleton 1)).inter (hξm measurableSet_Iio)))
  have hCA : C ⊆ A' := inter_subset_left
  have hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C := by
    rintro ω hω ⟨_, h | h⟩
    · linarith [h.2]
    · linarith [h.2]
  have hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0 := by
    rw [xi_ge M hξm hmap (by norm_num) (by norm_num)]; norm_num
  set F : Learning S := revealL S hfin hτ hCm
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hsF : IsStopLevel F.F s := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hs i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h

  obtain ⟨hL, hout⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓs := lstar S F u φ with hℓs
  have hℓF := hL.1.1
  obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, hminG⟩ := reveal_decomp S hfin hτ hCm hℓF

  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] τ := dualRobust_noInfo_lstar S τ hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u τ : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u τ := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (τ ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1
  have hge : ∀ᵐ ω ∂M.P, τ ω ≤ ℓs ω :=
    ge_of_lstar huW hL hτF hmeasF hτI hτf (hGopt _ hminG)

  have hτc : ∀ᵐ ω ∂M.P, -φ (τ ω) ω = ((-(pt ω) : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hΨτ : eExp M.P (fun ω => -φ (τ ω) ω) = ((∫ ω, -(pt ω) ∂M.P : ℝ) : EReal) :=
    eExp_eq_coe_of_ae M.P hτI.neg hτc
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    have h1 := hL.1.2 τ hτF
    rw [agentObj_eq F huW hτF (hmeasF _ hτF), agentObj_eq F huW hℓF (hmeasF _ hℓF), hbot,
      EReal.add_bot, hΨτ, ← EReal.coe_add] at h1
    exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))

  have hP0 : M.P {ω | τ ω < s' ω} = 0 :=
    offC_null hℓbar huniq hp0 hfin hφ hninf hξm hind hs'G hs'eq hN hhalf hΨℓ
  have hoff : ∀ᵐ ω ∂M.P, ω ∉ C → ℓs ω = τ ω := by
    rw [measure_eq_zero_iff_ae_notMem] at hP0
    filter_upwards [hP0, hge] with ω h1 h2 hω
    have := hs'eq ω hω
    simp only [mem_setOf_eq, not_lt] at h1
    exact le_antisymm (this ▸ h1) h2

  set σ : Ω → L.Lvl := fun ω => max (s'' ω) (τ ω)
  have hσG : IsStopLevel S.G σ := isStopLevel_max hs''G hτ
  have hσm := measurable_stop hσG
  have hon : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = σ ω := by
    filter_upwards [hge] with ω h hω
    have := hs''eq ω hω
    simp only [σ]; rw [this, max_eq_left (this ▸ h)]
  have hσge : ∀ ω, τ ω ≤ σ ω := fun ω => le_max_right _ _
  set H : Set Ω := {ω | τ ω < σ ω}
  have hHG : MeasurableSet[S.G topL] H := measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hσG)
  have hAH : MeasurableSet (A' ∩ H) := hA'm.inter (hGm _ hHG)
  have hℓm := measurable_stop hℓF
  have hC0n : 0 ≤ C0 := by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith
  have hsMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] s :=
    (measurable_stop_G hs).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hτMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] τ :=
    (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hσMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] σ :=
    (measurable_stop_G hσG).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

  set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then s ω else τ ω
  have hP1F : IsStopLevel F.F P1 := by
    refine isStopLevel_iff.2 fun l => ?_
    show RevealSet S τ C l {ω | P1 ω ≤ l}
    refine ⟨{ω | s ω ≤ l}, {ω | τ ω ≤ l}, measurableSet_stop_le hs l, measurableSet_stop_le hτ l,
      fun ω => ?_⟩
    simp only [mem_setOf_eq, P1]
    by_cases hc : ω ∈ C
    · have hlt := (hA' ω (hCA hc)).1
      rw [if_pos hc]
      by_cases ht : τ ω ≤ l
      · tauto
      · constructor
        · intro h; exact absurd (hlt.le.trans h) ht
        · rintro (⟨⟨_, h⟩, _⟩ | ⟨_, h⟩) <;> exact absurd h ht
    · rw [if_neg hc]; tauto
  have hopt := hL.1.2 P1 hP1F
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓF (hmeasF _ hℓF)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
  set b : ℝ := ∫ ω, Cᶜ.indicator (fun ω => -(pt ω)) ω ∂M.P
  have hb : eExp M.P (Cᶜ.indicator (Φ τ)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hCm.compl
  have e1 : C.indicator (Φ P1) = C.indicator (Φ s) := by
    funext ω; by_cases h : ω ∈ C
    · simp only [indicator_of_mem h, Φ, P1, if_pos h]
    · simp only [indicator_of_notMem h]
  have e2 : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ Cᶜ
    · simp only [indicator_of_mem h, Φ, P1, if_neg (show ω ∉ C from h)]
    · simp only [indicator_of_notMem h]
  set x : ℝ := ∫ ω, C.indicator (fun ω => -ps' ω) ω ∂M.P
  have hx : eExp M.P (C.indicator (Φ s)) = (x : EReal) := by
    refine eExp_eq_coe_of_ae M.P (hps'I.neg.indicator hCm) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, ps', indicator_of_mem (hCA h)]
      rw [(hv' ω (hCA h)).1, EReal.coe_neg]
    · rw [indicator_of_notMem h, indicator_of_notMem h, EReal.coe_zero]
  set y : ℝ := ∫ ω, C.indicator (fun _ => 2 * n) ω ∂M.P
  have hy : eExp M.P (C.indicator (Φ ℓs)) ≤ (y : EReal) := by
    rw [← eExp_indicator_coe M.P (integrable_const (2 * n)) (X := fun _ => ((2 * n : ℝ) : EReal))
      (ae_of_all _ fun _ => rfl) hCm]
    refine eExp_mono_ae M.P ?_
    filter_upwards [hon] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ]; rw [hω h]
      exact neg_le_two (hA' ω (hCA h)).2.2.1 ((hA' ω (hCA h)).2.2.2 (σ ω))
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hz : eExp M.P (Cᶜ.indicator (Φ ℓs)) = (b : EReal) := by
    rw [← hb]; refine eExp_congr_ae M.P ?_
    filter_upwards [hoff] with ω hω
    by_cases h : ω ∈ Cᶜ
    · rw [indicator_of_mem h, indicator_of_mem h]; simp only [Φ]; rw [hω h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [eExp_split M.P (Φ P1) hCm, e1, e2, hx, hb, eExp_split M.P (Φ ℓs) hCm, hz] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((x : EReal) + (b : EReal)) ≤
      ((J M u ℓs : ℝ) : EReal) + ((y : EReal) + (b : EReal)) :=
    hopt.trans (add_le_add le_rfl (add_le_add hy le_rfl))
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJu := J_diff_C M huW (measurable_stop hP1F) hℓm (ℓ1' := s) (ℓ2' := σ) (C := C)
    (by filter_upwards [hoff] with ω h hc; simp only [P1, if_neg hc]; exact (h hc).symm)
    (ae_of_all _ fun ω hc => by simp only [P1, if_pos hc]) hon
  set hfun : Ω → ℝ := fun ω => rv M u s ω - rv M u σ ω - 3 * n
  have hhi : Integrable hfun M.P :=
    ((integrable_rv M huW hsm).sub (integrable_rv M huW hσm)).sub (integrable_const (3 * n))
  have hagent : ∫ ω, C.indicator hfun ω ∂M.P ≤ 0 := by
    have hI1 : Integrable (C.indicator (fun ω => rv M u s ω - rv M u σ ω)) M.P :=
      ((integrable_rv M huW hsm).sub (integrable_rv M huW hσm)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -ps' ω)) M.P := hps'I.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun _ : Ω => 2 * n)) M.P := (integrable_const _).indicator hCm
    have hle : ∀ ω, C.indicator hfun ω ≤ C.indicator (fun ω => rv M u s ω - rv M u σ ω) ω +
        C.indicator (fun ω => -ps' ω) ω - C.indicator (fun _ => 2 * n) ω := by
      intro ω; by_cases h : ω ∈ C
      · simp only [indicator_of_mem h, hfun, ps', indicator_of_mem (hCA h)]
        linarith [(hv' ω (hCA h)).2.2.1]
      · simp only [indicator_of_notMem h]; norm_num
    calc ∫ ω, C.indicator hfun ω ∂M.P ≤ ∫ ω, (C.indicator (fun ω => rv M u s ω - rv M u σ ω) ω +
          C.indicator (fun ω => -ps' ω) ω - C.indicator (fun _ => 2 * n) ω) ∂M.P :=
          integral_mono (hhi.indicator hCm) ((hI1.add hI2).sub hI3) hle
      _ = (J M u P1 - J M u ℓs) + x - y := by
          have e1 := integral_sub (hI1.add hI2) hI3
          have e2 := integral_add hI1 hI2
          simp only [Pi.add_apply, Pi.sub_apply] at e1 e2
          rw [e1, e2, hJu]
      _ ≤ 0 := by linarith
  have hhm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] hfun :=
    ((measurable_rv_Mg S huW hsMg).sub (measurable_rv_Mg S huW hσMg)).sub_const (3 * n)
  have hIC := int_C S hξm hmap hind hA'G hηpos.le hη1 hhm hhi
  rw [← hCdef] at hIC
  rw [hIC] at hagent

  set f1 : Ω → ℝ := A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω)))
  set f2 : Ω → ℝ := (A' ∩ H).indicator 1
  set f3 : Ω → ℝ := A'.indicator 1
  have hf1I : Integrable f1 M.P := by
    have hmeas : Measurable (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      M.θ_meas.mul ((measurable_comp_lvl hsm hvW.1).sub (measurable_comp_lvl hτm hvW.1))
    refine ((integrable_const C1).mono' (hmeas.indicator hA'm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_))
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A'
    · simp only [f1, indicator_of_mem hω]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))]
      calc |M.θ ω| * _ ≤ 1 * C1 := mul_le_mul (θ_abs_le M ω) (hC1 _ _)
            (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le)) zero_le_one
        _ = C1 := one_mul _
    · simp only [f1, indicator_of_notMem hω, abs_zero]; exact hC1pos.le
  have hf2I : Integrable f2 M.P := (integrable_const (1 : ℝ)).indicator hAH
  have hf3I : Integrable f3 M.P := (integrable_const (1 : ℝ)).indicator hA'm
  have hσH : ∀ ω, ω ∉ H → σ ω = τ ω := fun ω h => le_antisymm (not_lt.1 h) (hσge ω)
  have hαη' : η * α = κ := by rw [mul_comm]; exact hαη
  have hlow : ∀ ω, (κ / 2) * f1 ω - κ * C1 * f2 ω - (C0 + 3 * n) / 2 * f3 ω ≤
      A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω) ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · simp only [f1, f3, indicator_of_mem hA, hfun, hrvu, Pi.one_apply]
      refine agent_pt (M.θ_binary ω) hαη' hκ.le hη1 hn hC0n hC1pos.le (hC1 _ _) (hC1 _ _) (hC0 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl (by simp only [f2, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩), Pi.one_apply])
      · refine Or.inr ⟨by simp only [f2, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)], ?_⟩
        rw [hσH ω hH]
    · simp only [f1, f2, f3, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hlowI : ∫ ω, ((κ / 2) * f1 ω - κ * C1 * f2 ω - (C0 + 3 * n) / 2 * f3 ω) ∂M.P =
      (κ / 2) * g1 - κ * C1 * M.P.real (A' ∩ H) - (C0 + 3 * n) / 2 * M.P.real A' := by
    have e1 := integral_sub ((hf1I.const_mul (κ / 2)).sub (hf2I.const_mul (κ * C1)))
      (hf3I.const_mul ((C0 + 3 * n) / 2))
    have e2 := integral_sub (hf1I.const_mul (κ / 2)) (hf2I.const_mul (κ * C1))
    simp only [Pi.sub_apply] at e1 e2
    have i2 : ∫ ω, f2 ω ∂M.P = M.P.real (A' ∩ H) := integral_indicator_one hAH
    have i3 : ∫ ω, f3 ω ∂M.P = M.P.real A' := integral_indicator_one hA'm
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, i2, i3]
  have hwI : Integrable (A'.indicator
      (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω)) M.P := by
    exact weight_int M hhi (hhm.mono hMg le_rfl) hA'm hηpos.le hη1
  have hag2 := (integral_mono (((hf1I.const_mul _).sub (hf2I.const_mul _)).sub (hf3I.const_mul _))
    hwI hlow).trans hagent
  simp only [Pi.sub_apply] at hag2
  rw [hlowI] at hag2
  have hPA : M.P.real A' ≤ 1 := measureReal_le_one
  have hc3 : (C0 + 3 * n) / 2 * M.P.real A' ≤ (C0 + 3 * n) / 2 :=
    mul_le_of_le_one_right (by positivity) hPA
  have hkg : κ / 2 * g1 = (C0 + 6 * n + 2) / 2 := by rw [div_mul_eq_mul_div, hκg]
  have hPH : 1 ≤ κ * C1 * M.P.real (A' ∩ H) := by linarith
  have hp0le : p0 ≤ M.P.real (A' ∩ H) := by
    rw [div_le_iff₀ (mul_pos hκ hC1pos)]; linarith

  set gfun : Ω → ℝ := fun ω => rv M M.v σ ω - rv M M.v τ ω
  have hJv := J_diff_C M hvW hℓm hτm (ℓ1' := σ) (ℓ2' := τ) (C := C) hoff hon
    (ae_of_all _ fun _ _ => rfl)
  have hgi : Integrable gfun M.P := (integrable_rv M hvW hσm).sub (integrable_rv M hvW hτm)
  have hgm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] gfun :=
    (measurable_rv_Mg S hvW hσMg).sub (measurable_rv_Mg S hvW hτMg)
  have hIC2 := int_C S hξm hmap hind hA'G hηpos.le hη1 hgm hgi
  rw [← hCdef] at hIC2
  rw [hIC2] at hJv
  set f4 : Ω → ℝ := (A' ∩ H).indicator (fun ω => 1 - M.θ ω)
  have hf4I : Integrable f4 M.P := (integrable_const (1 : ℝ)).sub
    (Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)) |>.indicator hAH
  have hup : ∀ ω, A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * gfun ω) ω ≤
      (η * C1 / 2) * f3 ω - (mg / 2) * f4 ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · simp only [f3, indicator_of_mem hA, gfun, rv, StatePayoff.ind, Pi.one_apply]
      refine principal_pt (M.θ_binary ω) hηpos.le hC1pos.le (hC1 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl ⟨by simp only [f4, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩)],
          hgap (τ ω) (σ ω) hH⟩
      · exact Or.inr ⟨by simp only [f4, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)],
          by rw [hσH ω hH], by rw [hσH ω hH]⟩
    · simp only [f3, f4, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hwI2 : Integrable (A'.indicator
      (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * gfun ω)) M.P := by
    exact weight_int M hgi (hgm.mono hMg le_rfl) hA'm hηpos.le hη1
  have hup2 := integral_mono hwI2 ((hf3I.const_mul _).sub (hf4I.const_mul _)) hup
  have e3 := integral_sub (hf3I.const_mul (η * C1 / 2)) (hf4I.const_mul (mg / 2))
  simp only [Pi.sub_apply] at hup2 e3
  have i3' : ∫ ω, f3 ω ∂M.P = M.P.real A' := integral_indicator_one hA'm
  have i4 : ∫ ω, f4 ω ∂M.P = ∫ ω in A' ∩ H, (1 - M.θ ω) ∂M.P := integral_indicator hAH
  rw [e3, integral_const_mul, integral_const_mul, i3', i4] at hup2
  have hqH := hq (A' ∩ H) (hA'G.inter hHG) inter_subset_left
  have hpv := payVal_le_outcome_of_solvesD hℓbar hφ F hu
  rw [hout, payVal_eq M hτ hvW, payVal_eq M hℓF hvW] at hpv
  have m1 : (mg / 2) * (δ * M.P.real (A' ∩ H)) ≤ (mg / 2) * ∫ ω in A' ∩ H, (1 - M.θ ω) ∂M.P :=
    mul_le_mul_of_nonneg_left hqH (by positivity)
  have m2 : (mg / 2) * δ * p0 ≤ (mg / 2) * δ * M.P.real (A' ∩ H) :=
    mul_le_mul_of_nonneg_left hp0le (by positivity)
  have m3 : η * C1 / 2 * M.P.real A' ≤ η * C1 / 2 :=
    mul_le_of_le_one_right (by positivity) hPA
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

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma fin_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩) :
    ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
  classical
  have hu : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) _ hu
  have hGe := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ _ hu ℓG hLG
  have hGm : IsStopLevel S.G ℓG := hLG.1.1
  have htopG : ∀ᵐ ω ∂M.P, φ (ℓG ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓG ω) ω = ⊤} :=
      phi_stop_measurable hφ.1.2.1 (noInfo S) hGm (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓG ω) ω = ⊤} ≠ 0 := by
      intro h0; apply hcon; rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simpa only [mem_setOf_eq, ne_eq, not_not] using hω
    have hbot : agentObj S (noInfo S) (M.v.comp (kink 1)) φ ℓG = ⊥ := by
      unfold agentObj
      refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
      simp only [mem_setOf_eq] at hω
      rw [hω]; exact EReal.sub_top _
    set cT : Ω → L.Lvl := fun _ => ⟨L.top, top_mem L⟩
    have hcT : IsStopLevel (noInfo S).F cT := isStopLevel_const _ _
    have hopt : IsOpt S (noInfo S) (M.v.comp (kink 1)) φ cT :=
      ⟨hcT, fun ℓ' hℓ' => (hLG.1.2 ℓ' hℓ').trans (by rw [hbot]; exact bot_le)⟩
    apply hnt
    filter_upwards [hLG.2 cT hopt, hGe] with ω h1 h2
    rw [← h2]
    exact le_antisymm (show ℓG ω ≤ ⟨L.top, top_mem L⟩ from le_top' (ℓG ω)) h1
  filter_upwards [htopG, hGe, hninf ℓbar hℓbar.1.1] with ω h1 h2 h3
  exact ⟨h2 ▸ h1, h3⟩

lemma add_const_measurable {m : MeasurableSpace Ω} {f : Ω → EReal} (hf : Measurable[m] f) (c : ℝ) :
    Measurable[m] (fun ω => f ω + (c : EReal)) :=
  (Monotone.measurable (fun a b h => add_le_add h le_rfl) : Measurable (fun x : EReal => x + c)).comp hf

theorem limit_G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ℓbar ω < s ω → φ (s ω) ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_cases hnt : ∀ᵐ ω ∂M.P, ℓbar ω = topL
  · filter_upwards [hnt] with ω h hlt
    rw [h] at hlt
    exact absurd hlt (not_lt.2 (le_top' (s ω)))
  have hτf := fin_bar hℓbar huniq hφ hninf hnt
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hℓbar.1.1⟩)
  by_contra hcon
  set B : Set Ω := {ω | ℓbar ω < s ω ∧ φ (s ω) ω ≠ ⊤}
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, _root_.not_imp] at hω
    exact hω
  have hτG := measurable_stop_G hℓbar.1.1
  have hsG := measurable_stop_G hs
  have hφs := phi_stop_meas_G hφ.1.2.1 hs
  have hφτ := phi_stop_meas_G hφ.1.2.1 hℓbar.1.1
  have hφl : ∀ l : L.Lvl, Measurable[S.G topL] (fun ω => φ l ω) := fun l =>
    phi_stop_meas_G hφ.1.2.1 (isStopLevel_const S.G l)
  set q : Ω → ℝ := M.P[M.θ | S.G topL]
  have hqm : Measurable[S.G topL] q := stronglyMeasurable_condExp.measurable
  have hθI : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hGle : S.G topL ≤ m0 := S.G.le topL
  have hsetq : ∀ E : Set Ω, MeasurableSet[S.G topL] E →
      ∫ ω in E, (1 - M.θ ω) ∂M.P = ∫ ω in E, (1 - q ω) ∂M.P := by
    intro E hE
    rw [integral_sub (integrable_const _) hθI.integrableOn,
      integral_sub (integrable_const _) integrable_condExp.integrableOn,
      setIntegral_condExp hGle hθI hE]

  have hq1 : ∀ᵐ ω ∂M.P, q ω < 1 := by
    set E : Set Ω := {ω | 1 ≤ q ω}
    have hE : MeasurableSet[S.G topL] E := measurableSet_le measurable_const hqm
    by_contra hc
    have hEpos : M.P E ≠ 0 := by
      intro h0; apply hc; rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simp only [mem_setOf_eq, not_lt] at hω ⊢; exact hω
    have h1 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hE) hEpos
    have hle : ∫ ω in E, (1 - q ω) ∂M.P ≤ 0 :=
      setIntegral_nonpos (hGle _ hE) (fun ω hω => by simp only [E, mem_setOf_eq] at hω; linarith)
    have hge : 0 < ∫ ω in E, (1 - M.θ ω) ∂M.P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun ω => sub_nonneg.2 (θ_le_one M ω)) ((integrable_const 1).sub hθI).integrableOn]
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 h1) (measure_mono fun ω hω => ⟨?_, hω.1⟩)
      have : M.θ ω = 0 := hω.2
      simp [Function.mem_support, this]
    rw [hsetq E hE] at hge
    linarith

  set A : ℕ → Set Ω := fun k => B ∩ {ω | φ (s ω) ω ≤ (((k : ℝ)) : EReal)} ∩
    {ω | ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω} ∩
    (⋂ l : L.Lvl, {ω | φ (ℓbar ω) ω ≤ φ l ω + (((k : ℝ)) : EReal)}) ∩
    {ω | q ω ≤ 1 - 1 / ((k : ℝ) + 1)}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    refine (((((measurableSet_lt hτG hsG).inter (hφs (measurableSet_singleton ⊤).compl)).inter
      (measurableSet_le hφs measurable_const)).inter (measurableSet_le measurable_const hφτ)).inter
      (MeasurableSet.iInter fun l => measurableSet_le hφτ (add_const_measurable (hφl l) _))).inter
      (measurableSet_le hqm measurable_const)
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ k, ω ∈ A k := by
    have hl : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
      ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
    filter_upwards [hτf, hl, hq1] with ω hτ hl hq hB
    obtain ⟨hlt, hst⟩ := hB
    set a := (φ (s ω) ω).toReal
    set t := (φ (ℓbar ω) ω).toReal
    obtain ⟨k, hk⟩ := exists_nat_ge (|a| + |t| + ∑ l : L.Lvl, |t - (φ l ω).toReal| + 1 / (1 - q ω))
    have h1q : 0 < 1 - q ω := by linarith
    have hS : 0 ≤ ∑ l : L.Lvl, |t - (φ l ω).toReal| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdq : 0 ≤ 1 / (1 - q ω) := by positivity
    have ha := le_abs_self a
    have ht := neg_abs_le t
    have hτe : φ (ℓbar ω) ω = (t : EReal) := (EReal.coe_toReal hτ.1 hτ.2).symm
    refine ⟨k, ⟨⟨⟨⟨⟨hlt, hst⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · show φ (s ω) ω ≤ (((k : ℝ)) : EReal)
      refine (EReal.le_coe_toReal hst).trans ?_
      rw [EReal.coe_le_coe_iff]; linarith [abs_nonneg t]
    · show ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
      rw [hτe, EReal.coe_le_coe_iff]; linarith [abs_nonneg a]
    · refine mem_iInter.2 fun l => ?_
      show φ (ℓbar ω) ω ≤ φ l ω + (((k : ℝ)) : EReal)
      by_cases htl : φ l ω = ⊤
      · rw [htl, EReal.top_add_coe]; exact le_top
      · rw [hτe, ← EReal.coe_toReal htl (hl l), ← EReal.coe_add, EReal.coe_le_coe_iff]
        have h1 := Finset.single_le_sum (f := fun l : L.Lvl => |t - (φ l ω).toReal|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ l)
        have h2 := le_abs_self (t - (φ l ω).toReal)
        linarith [abs_nonneg a, abs_nonneg t]
    · show q ω ≤ 1 - 1 / ((k : ℝ) + 1)
      have hk1 : 1 / (1 - q ω) ≤ k := by linarith [abs_nonneg a, abs_nonneg t]
      rw [div_le_iff₀ h1q] at hk1
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : 1 / ((k : ℝ) + 1) ≤ 1 - q ω := by
        rw [div_le_iff₀ hk0]; nlinarith
      linarith
  have hex : ∃ k, M.P (A k) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hBpos
    have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hall
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hAsub) hU)
    by_cases h : ∃ k, ω ∈ A k
    · exact Or.inr (mem_iUnion.2 h)
    · exact Or.inl fun h' => h (h' hω)
  obtain ⟨k, hk⟩ := hex
  refine core_contra hℓbar huniq hp0 hfin hφ hninf hs hτI hτf (hAG k) hk (n := (k : ℝ))
    (δ := 1 / ((k : ℝ) + 1)) (Nat.cast_nonneg k) (by positivity) ?_ ?_
  · intro ω hω
    obtain ⟨⟨⟨⟨⟨hlt, _⟩, h1⟩, h2⟩, h3⟩, _⟩ := hω
    exact ⟨hlt, h1, h2, fun l => mem_iInter.1 h3 l⟩
  · intro B' hB' hsub
    rw [hsetq B' hB']
    have h := setIntegral_mono_on (integrable_const (1 / ((k : ℝ) + 1))).integrableOn
      ((integrable_const 1).sub integrable_condExp).integrableOn (hGle _ hB')
      (fun ω hω => by
        have := (hsub hω).2
        simp only [mem_setOf_eq] at this
        show 1 / ((k : ℝ) + 1) ≤ 1 - q ω
        linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

theorem corollary1_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) :
    (∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
      ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
        ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
    refine ae_all_iff.2 fun l => ?_
    have hsl := isStopLevel_max hℓbar.1.1 (isStopLevel_const S.G l)
    filter_upwards [limit_G hℓbar huniq hp0 hp1 hfin hφ hninf hsl] with ω h hlt
    have e : max (ℓbar ω) l = l := max_eq_right hlt.le
    rw [e] at h
    exact h hlt
  refine ⟨hpath, fun F u hu => ?_⟩
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  by_cases hnt : ∀ᵐ ω ∂M.P, ℓbar ω = topL
  · filter_upwards [hnt] with ω h
    rw [h]; exact le_top' _
  have hτf := fin_bar hℓbar huniq hφ hninf hnt
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hℓbar.1.1⟩)
  by_contra hcon
  set ℓs := lstar S F u φ
  set B : Set Ω := {ω | ℓbar ω < ℓs ω}
  have hBm : MeasurableSet B := measurableSet_lt (measurable_stop hℓbar.1.1) (measurable_stop hL.1.1)
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, not_le] at hω ⊢; exact hω
  have hbot : agentObj S F u φ ℓs = ⊥ := by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hBm hBpos ?_
    filter_upwards [hpath] with ω h hω
    rw [h _ hω]; exact EReal.sub_top _
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar.1.1 i)
  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hne : agentObj S F u φ ℓbar ≠ ⊥ := by
    rw [agentObj_eq F (contW_of_prefs L M.hv hu) hτF (phi_stop_measurable hφ.1.2.1 F hτF),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have h := hL.1.2 ℓbar hτF
  rw [hbot] at h
  exact hne (le_bot_iff.1 h)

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

open PathAux in

theorem stop_section_closed {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (E : Set (L.Lvl × Ω)) (hE : ProgMeasurableSet E G)
    (hclosed : ∀ ω, IsClosed {l : L.Lvl | (l, ω) ∈ E})
    (hstop : ∀ s : Ω → L.Lvl, IsStopLevel G s → ∀ᵐ ω ∂P, (s ω, ω) ∉ E) :
    ∀ᵐ ω ∂P, ∀ l : L.Lvl, (l, ω) ∉ E := by
  classical
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  haveI : L.carrier.OrdConnected := by rw [hL]; exact ordConnected_Icc
  haveI : Inhabited L.carrier := ⟨L.bot⟩
  haveI : PolishSpace L.Lvl := L.isCompact.isClosed.polishSpace
  haveI : G.IsRightContinuous := isRightContinuous_mathlib G hG
  set topL : L.Lvl := ⟨L.top, topMem L⟩ with htopL
  set Sec : Ω → Set L.Lvl := fun ω => {j | L.bot ≤ j ∧ (j, ω) ∈ E} with hSec
  have hSecc : ∀ ω, IsClosed (Sec ω) := fun ω =>
    (isClosed_le continuous_const continuous_id).inter (hclosed ω)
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
      exact debut_ae_measurableSet P G E hE L.bot l
  obtain ⟨s', hs'stop, hs'eq⟩ := stopLevel_ae_modification G hG P s hτ
  filter_upwards [hs'eq, hstop s' hs'stop] with ω heq hω l hl
  have hne : (Sec ω).Nonempty := ⟨l, bot_le' l, hl⟩
  obtain ⟨-, h2⟩ := hsmem ω hne
  rw [heq] at hω
  exact hω h2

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

open PathAux in

theorem debut_stop (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl m0) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (E : Set (L.Lvl × Ω)) (hE : ProgMeasurableSet E G)
    (hclosed : ∀ ω, IsClosed {l : L.Lvl | (l, ω) ∈ E}) :
    ∃ s : Ω → L.Lvl, IsStopLevel G s ∧ ∀ᵐ ω ∂P,
      (∀ l, (l, ω) ∈ E → (s ω, ω) ∈ E ∧ s ω ≤ l) := by
  classical
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  haveI : L.carrier.OrdConnected := by rw [hL]; exact ordConnected_Icc
  haveI : Inhabited L.carrier := ⟨L.bot⟩
  haveI : PolishSpace L.Lvl := L.isCompact.isClosed.polishSpace
  haveI : G.IsRightContinuous := isRightContinuous_mathlib G hG
  set topL : L.Lvl := ⟨L.top, PathAux.topMem L⟩ with htopL
  set Sec : Ω → Set L.Lvl := fun ω => {j | L.bot ≤ j ∧ (j, ω) ∈ E} with hSec
  have hSecc : ∀ ω, IsClosed (Sec ω) := fun ω =>
    (isClosed_le continuous_const continuous_id).inter (hclosed ω)
  have hSecb : ∀ ω, BddBelow (Sec ω) := fun ω => ⟨L.bot, fun j hj => hj.1⟩
  set s : Ω → L.Lvl := fun ω => if (Sec ω).Nonempty then sInf (Sec ω) else topL with hs
  have hsmem : ∀ ω, (Sec ω).Nonempty → s ω ∈ Sec ω := fun ω hne => by
    simp only [hs, if_pos hne]
    exact (hSecc ω).csInf_mem hne (hSecb ω)
  have hsle : ∀ ω l, l ∈ Sec ω → s ω ≤ l := fun ω l hl => by
    have hne : (Sec ω).Nonempty := ⟨l, hl⟩
    simp only [hs, if_pos hne]
    exact csInf_le (hSecb ω) hl
  have hdeb : ∀ (l : L.Lvl), l ≠ topL →
      {ω | s ω ≤ l} = {ω | debut E L.bot ω ≤ (l : WithTop L.Lvl)} := by
    intro l hl
    have hlt : (l : ℝ) < L.top := lt_of_le_of_ne (PathAux.le_top' l.2)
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
        rw [hl]; exact PathAux.le_top' (s ω).2
      rw [this]
      exact EventuallyEq.rfl
    · rw [hdeb l hl]
      exact debut_ae_measurableSet P G E hE L.bot l
  obtain ⟨s', hs'stop, hs'eq⟩ := stopLevel_ae_modification G hG P s hτ
  refine ⟨s', hs'stop, ?_⟩
  filter_upwards [hs'eq] with ω heq l hl
  have hlS : l ∈ Sec ω := ⟨PathAux.bot_le' l, hl⟩
  rw [heq]
  exact ⟨(hsmem ω ⟨l, hlS⟩).2, hsle ω l hlS⟩

lemma le_prog {G : Filtration L.Lvl m0} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) (c : EReal) :
    ProgMeasurableSet {p : L.Lvl × Ω | φ p.1 p.2 ≤ c} G := by
  intro t
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G t)]
      (fun p : Set.Iic t × Ω => φ p.1 p.2) := (hprog t).measurable
  have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      ((fun p : Set.Iic t × Ω => φ p.1 p.2) ⁻¹' Iic c) := hφm measurableSet_Iic
  convert ((stronglyMeasurable_const (b := (1 : ℕ))).indicator hm) using 1
  ext p
  simp only [Function.curry, Set.indicator, mem_setOf_eq, mem_preimage, mem_Iic]

lemma le_closed {φ : L.Lvl → Ω → EReal} (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (c : EReal) (ω : Ω) : IsClosed {l : L.Lvl | ((l, ω) : L.Lvl × Ω) ∈
      {p : L.Lvl × Ω | φ p.1 p.2 ≤ c}} :=
  (hlsc ω).isClosed_preimage c

lemma noBot_path (hinf : ¬ L.carrier.Finite) {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive S.G φ) (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (hninf : NoInfSubsidy S φ) : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ := by
  haveI := M.isProb
  have h := stop_section_closed hinf S.G S.G_rc M.P {p : L.Lvl × Ω | φ p.1 p.2 ≤ ⊥}
    (le_prog hprog ⊥) (le_closed hlsc ⊥) (fun s hs => by
      filter_upwards [hninf s hs] with ω hω
      simp only [mem_setOf_eq, le_bot_iff]; exact hω)
  filter_upwards [h] with ω hω l
  have := hω l
  simp only [mem_setOf_eq, le_bot_iff] at this
  exact this

lemma lsc_bdd_below {f : L.Lvl → EReal} (hf : LowerSemicontinuous f) (hne : ∀ l, f l ≠ ⊥) :
    ∃ k : ℕ, ∀ l, ((-((k : ℝ) + 1) : ℝ) : EReal) < f l := by
  haveI := compactSpace L
  obtain ⟨l0, -, hl0⟩ := (hf.lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty
    isCompact_univ
  have hb := hne l0
  by_cases ht : f l0 = ⊤
  · refine ⟨0, fun l => ?_⟩
    have : f l0 ≤ f l := hl0 (mem_univ l)
    rw [ht] at this
    rw [top_le_iff.1 this]; exact EReal.coe_lt_top _
  · set x := (f l0).toReal
    have hx : f l0 = (x : EReal) := (EReal.coe_toReal ht hb).symm
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    refine ⟨k, fun l => ?_⟩
    refine lt_of_lt_of_le ?_ (hl0 (mem_univ l))
    rw [hx, EReal.coe_lt_coe_iff]; linarith

def revealLG (S : Setting M L) {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) {C : Set Ω}
    (hC : MeasurableSet C) : Learning S where
  F := revealF S hτ hC
  rc := reveal_rightCont S.G S.G_rc τ C (revealF S hτ hC) (fun _ _ => Iff.rfl)
  finer := G_le_reveal S τ C

lemma reveal_decompG (S : Setting M L) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (revealF S hτ hC) ℓ) :
    (∃ s', IsStopLevel S.G s' ∧ ∀ ω, ω ∉ C → s' ω = ℓ ω) ∧
      (∃ s'', IsStopLevel S.G s'' ∧ ∀ ω, ω ∈ C → s'' ω = ℓ ω) ∧
      IsStopLevel S.G (fun ω => min (ℓ ω) (τ ω)) :=
  reveal_stop_decomp S.G S.G_rc τ hτ C (revealF S hτ hC) (fun _ _ => Iff.rfl) ℓ hℓ

lemma offC_null_gen {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {C : Set Ω} {ℓ s' : Ω → L.Lvl} (hs' : IsStopLevel S.G s') (heq : ∀ ω, ω ∉ C → s' ω = ℓ ω)
    (hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C) (hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0)
    (hΨ : eExp M.P (fun ω => -φ (ℓ ω) ω) ≠ ⊥) :
    M.P {ω | ℓbar ω < s' ω} = 0 := by
  classical
  by_contra hpos
  have hτ := hℓbar.1.1
  set A : Set Ω := {ω | ℓbar ω < s' ω}
  have hAσ := RobustTechReg.lt_mem_stopSigma S.G ℓbar s' hτ hs'
  have h4 := lemma4 hℓbar huniq hprior hφ hninf hs' hAσ (fun ω h => h) hpos
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hs')
  set f : Ω → ℝ≥0∞ := A.indicator (fun ω => (φ (s' ω) ω).toENNReal)
  have hfG : Measurable[S.G ⟨L.top, top_mem L⟩] f :=
    (measurable_ereal_toENNReal.comp (phi_stop_meas_G hφ.1.2.1 hs')).indicator hAG
  have hprod := lintegral_mul_xi S hξ hind (le_Mg S hfG) (1 / 2)
  have hfA : ∫⁻ ω, f ω ∂M.P = ⊤ := by
    rw [lintegral_indicator (S.G.le _ _ hAG)]; exact h4
  rw [hfA, ENNReal.top_mul hhalf] at hprod
  apply hΨ
  unfold eExp
  rw [if_pos]
  refine top_le_iff.1 (hprod ▸ lintegral_mono fun ω => ?_)
  by_cases h : ω ∈ A ∧ 1 / 2 ≤ ξ ω
  · have hl : s' ω = ℓ ω := heq ω (hN ω h.2)
    simp only [f, indicator_of_mem h.1, indicator_of_mem (show ω ∈ {ω | 1 / 2 ≤ ξ ω} from h.2),
      Pi.one_apply, mul_one, neg_neg, hl, le_refl]
  · by_cases hA : ω ∈ A
    · have : ω ∉ {ω | 1 / 2 ≤ ξ ω} := fun h' => h ⟨hA, h'⟩
      simp only [indicator_of_notMem this, mul_zero, zero_le]
    · simp only [f, indicator_of_notMem hA, zero_mul, zero_le]

lemma bad_modulus {v : StatePayoff} (hv : IsPrincipalPayoff v) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a ≤ b → ε ≤ v.good b - v.good a → m ≤ v.bad a - v.bad b := by
  have hgc : ContinuousOn v.good L.carrier := hv.good_C1.continuousOn.mono L.nonneg
  have hbc : ContinuousOn v.bad (Ici 0) := hv.bad_C1.continuousOn
  have huc := L.isCompact.uniformContinuousOn_of_continuous hgc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  set f : ℝ → ℝ := fun x => v.bad x - v.bad (x + δ)
  have hfc : ContinuousOn f L.carrier := by
    refine (hbc.mono L.nonneg).sub ?_
    refine hbc.comp (continuous_add_right δ).continuousOn fun x hx => ?_
    have : 0 ≤ x := L.nonneg hx
    show 0 ≤ x + δ; linarith
  obtain ⟨x0, hx0, hmin⟩ := L.isCompact.exists_isMinOn L.nonempty hfc
  have hx00 : (0 : ℝ) ≤ x0 := L.nonneg hx0
  refine ⟨f x0, sub_pos.2 (hv.bad_strictAnti (show (0:ℝ) ≤ x0 from hx00)
    (show (0:ℝ) ≤ x0 + δ by linarith) (by linarith)), fun a b hab hgab => ?_⟩
  have ha0 : (0 : ℝ) ≤ a := L.nonneg a.2
  have hb0 : (0 : ℝ) ≤ b := L.nonneg b.2
  have hfar : (a : ℝ) + δ ≤ b := by
    by_contra hcon
    push_neg at hcon
    have hab' : (a : ℝ) ≤ b := hab
    have hd : dist (a : ℝ) b < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have := hδε a a.2 b b.2 hd
    rw [Real.dist_eq, abs_sub_comm] at this
    have h2 := le_abs_self (v.good b - v.good a)
    linarith
  have h1 : f x0 ≤ f a := hmin a.2
  have h2 : v.bad b ≤ v.bad (a + δ) :=
    hv.bad_strictAnti.antitoneOn (show (0:ℝ) ≤ a + δ by linarith) hb0 hfar
  simp only [f] at h1
  linarith

lemma agent_pt2 {θ η α κ C0 C1 n gs gσ gτ bs bσ i ε : ℝ} (hθ : θ = 0 ∨ θ = 1)
    (hαη : η * α = κ) (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hn : 0 ≤ n) (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1) (hi : 0 ≤ i) (hε : 0 ≤ ε)
    (k1 : gσ - gτ ≤ ε + C1 * i) (k3 : bσ - bs ≤ C0) :
    κ / 2 * (θ * (gs - gτ)) - κ * C1 / 2 * i - (κ * ε + C0 + 3 * n) / 2 * 1 ≤
      ((1 - θ) * (1 / 2) + θ * (η / 2)) *
        (α * (θ * gs) + (1 - θ) * bs - (α * (θ * gσ) + (1 - θ) * bσ) - 3 * n) := by
  subst hαη
  have h1 := mul_le_mul_of_nonneg_left k1 hκ
  have h3 : η * n ≤ n := mul_le_of_le_one_left hn hη1
  have h4 := mul_nonneg hκ hC1
  have h5 := mul_nonneg h4 hi
  have h6 := mul_nonneg hκ hε
  rcases hθ with rfl | rfl
  · nlinarith
  · nlinarith

lemma principal_pt2 {θ η C1 mg gσ gτ bσ bτ j : ℝ} (hθ : θ = 0 ∨ θ = 1) (hη : 0 ≤ η)
    (hC1 : 0 ≤ C1) (k1 : gσ - gτ ≤ C1)
    (hH : (j = 1 - θ ∧ mg ≤ bτ - bσ) ∨ (j = 0 ∧ bσ ≤ bτ)) :
    ((1 - θ) * (1 / 2) + θ * (η / 2)) * (θ * gσ + (1 - θ) * bσ - (θ * gτ + (1 - θ) * bτ)) ≤
      η * C1 / 2 * 1 - mg / 2 * j := by
  have h1 := mul_le_mul_of_nonneg_left k1 hη
  have h2 := mul_nonneg hη hC1
  rcases hθ with rfl | rfl <;> rcases hH with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · linarith
  · linarith
  · linarith
  · linarith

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

noncomputable def locPhi (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) : L.Lvl → Ω → EReal :=
  fun l ω => if h ω ≤ l then φ l ω else ⊤

noncomputable abbrev topLvJ (L : TechSpace) : L.Lvl := ⟨L.top, top_mem L⟩

lemma le_topLvJ (l : L.Lvl) : l ≤ topLvJ L := (lvl_le_iff _ _).2 (le_top' l)

lemma agentObj_loc {S : Setting M L} (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    {h ℓ : Ω → L.Lvl} (hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) :
    agentObj S F u (locPhi φ h) ℓ = agentObj S F u φ ℓ := by
  unfold agentObj
  apply eExp_congr_ae
  filter_upwards [hle] with ω hω
  simp only [locPhi, if_pos hω]

lemma agentObj_loc_bot {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) {h ℓ : Ω → L.Lvl} (hhm : Measurable h) (hℓm : Measurable ℓ)
    (hle : ¬ ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) :
    agentObj S F u (locPhi φ h) ℓ = ⊥ := by
  unfold agentObj
  refine eExp_eq_bot M.P (B := {ω | ℓ ω < h ω}) (measurableSet_lt hℓm hhm) ?_ ?_
  · rw [ae_iff] at hle; simpa only [not_le] using hle
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [locPhi, if_neg (not_le.mpr hω)]
    exact EReal.sub_top _

lemma isContOpt_loc_iff {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h ℓ : Ω → L.Lvl) :
    IsContOpt S F u (locPhi φ h) h ℓ ↔ IsContOpt S F u φ h ℓ := by
  unfold IsContOpt
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h' hle => ?_⟩
    rw [← agentObj_loc F u φ hle, ← agentObj_loc F u φ h2]; exact h3 ℓ' h' hle
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h' hle => ?_⟩
    rw [agentObj_loc F u φ hle, agentObj_loc F u φ h2]; exact h3 ℓ' h' hle

lemma isContLStar_loc_eq {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    IsContLStar S F u (locPhi φ h) h = IsContLStar S F u φ h := by
  funext ℓ; apply propext; unfold IsContLStar; simp only [isContOpt_loc_iff]

lemma contLStar_loc {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    contLStar S F u (locPhi φ h) h = contLStar S F u φ h := by
  unfold contLStar; rw [isContLStar_loc_eq]

lemma condDom_loc {S : Setting M L} (φ0 φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl)
    (E : Learning S → StatePayoff → Set Ω) :
    CondDom S φ0 (locPhi φ h) h E ↔ CondDom S φ0 φ h E := by
  unfold CondDom CondWeakDom; simp only [contLStar_loc]

lemma contWellPosed_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : ContWellPosed S (locPhi φ h) := by
  intro F u hu h2 hh2
  have hhm : Measurable h := measurable_stop hh
  have hk : IsStopLevel S.G (fun ω => max (h ω) (h2 ω)) := isStopLevel_max hh hh2
  obtain ⟨ℓ2, ⟨hℓ2s, hℓ2k, hℓ2opt⟩, hℓ2larg⟩ := hwp F u hu _ hk
  have hℓ2h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ2 ω := hℓ2k.mono fun ω hω => le_trans (le_max_left _ _) hω
  have hℓ2h2 : ∀ᵐ ω ∂M.P, h2 ω ≤ ℓ2 ω := hℓ2k.mono fun ω hω => le_trans (le_max_right _ _) hω
  have hopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h2 ω ≤ ℓ' ω) →
      agentObj S F u (locPhi φ h) ℓ' ≤ agentObj S F u (locPhi φ h) ℓ2 := by
    intro ℓ' h' hle2
    by_cases hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω
    · rw [agentObj_loc F u φ hle, agentObj_loc F u φ hℓ2h]
      exact hℓ2opt ℓ' h' (by filter_upwards [hle, hle2] with ω a b; exact max_le a b)
    · rw [agentObj_loc_bot F u φ hhm (measurable_stop h') hle]; exact bot_le
  by_cases hbot : agentObj S F u φ ℓ2 = ⊥
  · refine ⟨fun _ => topLvJ L, ⟨isStopLevel_const _ _, ae_of_all _ (fun ω => le_topLvJ _),
      fun ℓ' h' hle2 => ?_⟩, fun ℓ' _ => ae_of_all _ fun ω => le_topLvJ _⟩
    have := hopt ℓ' h' hle2
    rw [agentObj_loc F u φ hℓ2h, hbot] at this
    rw [le_bot_iff.mp this]; exact bot_le
  · refine ⟨ℓ2, ⟨hℓ2s, hℓ2h2, hopt⟩, fun ℓ' hℓ' => ?_⟩
    obtain ⟨h's, h'le2, h'opt⟩ := hℓ'
    have hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := by
      by_contra hc
      have h1 := h'opt ℓ2 hℓ2s hℓ2h2
      rw [agentObj_loc_bot F u φ hhm (measurable_stop h's) hc, agentObj_loc F u φ hℓ2h] at h1
      exact hbot (le_bot_iff.mp h1)
    refine hℓ2larg ℓ' ⟨h's, by filter_upwards [hle, h'le2] with ω a b; exact max_le a b,
      fun ℓ'' h'' hle'' => ?_⟩
    have hle''h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ'' ω :=
      hle''.mono fun ω hω => le_trans (le_max_left _ _) hω
    have hle''h2 : ∀ᵐ ω ∂M.P, h2 ω ≤ ℓ'' ω :=
      hle''.mono fun ω hω => le_trans (le_max_right _ _) hω
    have := h'opt ℓ'' h'' hle''h2
    rwa [agentObj_loc F u φ hle''h, agentObj_loc F u φ hle] at this

lemma wellPosed_of_cont {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ) :
    WellPosed S φ := by
  intro F u hu
  obtain ⟨ℓ, ⟨hs, -, hopt⟩, hlarg⟩ := hwp F u hu (fun _ => L.bot) (isStopLevel_const _ _)
  exact ⟨ℓ, ⟨hs, fun ℓ' h' => hopt ℓ' h' (ae_of_all _ fun ω => bot_le' _)⟩,
    fun ℓ' hℓ' => hlarg ℓ' ⟨hℓ'.1, ae_of_all _ fun ω => bot_le' _, fun ℓ'' h'' _ => hℓ'.2 ℓ'' h''⟩⟩

lemma ui_of_abs_le {ι : Type*} {P : Measure Ω} {f g : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) (hg : ∀ i, AEStronglyMeasurable (g i) P)
    (hle : ∀ i ω, |g i ω| ≤ |f i ω|) : UniformIntegrable g 1 P := by
  obtain ⟨-, hfu, C, hC⟩ := hf
  refine ⟨hg, fun ε hε => ?_, C, fun i => le_trans (eLpNorm_mono fun ω => ?_) (hC i)⟩
  · obtain ⟨δ, hδ, hδ'⟩ := hfu hε
    refine ⟨δ, hδ, fun i s hs hμ => le_trans (eLpNorm_mono fun ω => ?_) (hδ' i s hs hμ)⟩
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hle i ω
    · simp [Set.indicator_of_notMem hω]
  · simp only [Real.norm_eq_abs]; exact hle i ω

lemma meas_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφm : ∀ l, Measurable[S.G l] (φ l))
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (l : L.Lvl) :
    Measurable[S.G l] (locPhi φ h l) := by
  exact Measurable.ite (m := S.G l) (measurableSet_stop_le hh l) (hφm l) measurable_const

lemma inPhi_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : InPhi S (locPhi φ h) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  refine ⟨meas_loc hφ.1 hh, fun ω => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  refine ui_of_abs_le hφ.2.2 (fun ℓ => ?_) (fun ℓ ω => ?_)
  · have he : (fun ω => (locPhi φ h (ℓ.1 ω) ω).toReal) =
        {ω | h ω ≤ ℓ.1 ω}.indicator (fun ω => (φ (ℓ.1 ω) ω).toReal) := by
      funext ω; by_cases hω : h ω ≤ ℓ.1 ω <;> simp [locPhi, Set.indicator, hω]
    rw [he]
    exact (hφ.2.2.1 ℓ).indicator (measurableSet_le (measurable_stop hh) (measurable_stop ℓ.2))
  · by_cases hω : h ω ≤ ℓ.1 ω
    · simp [locPhi, hω]
    · simp [locPhi, hω]

lemma prog_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    IsStronglyProgressive S.G (locPhi φ h) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  intro i
  have hm : Measurable[Subtype.instMeasurableSpace.prod (S.G i)]
      (fun p : Set.Iic i × Ω => locPhi φ h p.1 p.2) := by
    refine measurable_from_prod_countable_right (mβ := S.G i) (fun x => ?_)
    exact (meas_loc hφ.1 hh x.1).mono (S.G.mono x.2) le_rfl
  exact hm.stronglyMeasurable

lemma inPhi_v2_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    InPhi_v2 S (locPhi φ h) :=
  ⟨inPhi_loc hfin hφ.1 hh, prog_loc hfin hφ.1 hh, wellPosed_of_cont (contWellPosed_loc hwp hh)⟩

lemma noInf_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl}
    (hun : ∀ t, IsStopLevel S.G t → M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} = 0) :
    NoInfSubsidy S (locPhi φ h) := by
  intro t ht
  have h0 : ∀ᵐ ω ∂M.P, ¬ (h ω ≤ t ω ∧ φ (t ω) ω = ⊥) := ae_iff.2 (by simpa only [not_not] using hun t ht)
  filter_upwards [h0] with ω hω
  by_cases hle : h ω ≤ t ω
  · simp only [locPhi, if_pos hle]; exact fun e => hω ⟨hle, e⟩
  · simp only [locPhi, if_neg hle]; exact top_ne_bot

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

lemma lsc_loc {φ : L.Lvl → Ω → EReal} (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (h : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => locPhi φ h l ω) := by
  intro l0 a ha
  by_cases hl0 : h ω ≤ l0
  · simp only [locPhi, if_pos hl0] at ha
    have h1 := hlsc ω l0 a ha
    filter_upwards [h1] with l hl
    simp only [locPhi]
    split_ifs
    · exact hl
    · exact lt_of_lt_of_le ha le_top
  · have hlt : l0 < h ω := lt_of_not_ge hl0
    simp only [locPhi, if_neg hl0] at ha
    filter_upwards [Iio_mem_nhds hlt] with l hl
    have hl' : l < h ω := hl
    simp only [locPhi, if_neg (not_le.2 hl')]
    exact ha

lemma ge_prog (G : Filtration L.Lvl m0) {h : Ω → L.Lvl} (hh : IsStopLevel G h) (t : L.Lvl) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      {p : Set.Iic t × Ω | h p.2 ≤ (p.1 : L.Lvl)} := by
  obtain ⟨D, hDc, hD⟩ := PathAux.exists_rightDense L
  haveI : Countable D := hDc.to_subtype
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεlim : ∀ η : ℝ, 0 < η → ∃ n, ε n < η := fun η hη => by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    refine ⟨n, ?_⟩
    rw [hε, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  have heq : {p : Set.Iic t × Ω | h p.2 ≤ (p.1 : L.Lvl)} =
      ⋂ n : ℕ, ((⋃ d : D, ⋃ (_ : (d : L.Lvl) ≤ t),
        ({x : Set.Iic t | ((d : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) + ε n} ×ˢ
          {ω | h ω ≤ (d : L.Lvl)})) ∪
        ({x : Set.Iic t | ((t : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) + ε n} ×ˢ
          {ω | h ω ≤ t})) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_union, mem_iUnion, mem_prod, exists_prop]
    constructor
    · intro hp n
      have hpt : ((p.1 : L.Lvl) : ℝ) ≤ t := p.1.2
      have hp' : (h p.2 : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) := hp
      by_cases hc : ((t : L.Lvl) : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) + ε n
      · exact Or.inr ⟨hc, hp.trans p.1.2⟩
      · push_neg at hc
        obtain ⟨d, hdD, hld, hdε⟩ := hD (h p.2) (ε n) (hεpos n)
        refine Or.inl ⟨⟨d, hdD⟩, ?_, ?_, hld⟩
        · show (d : ℝ) ≤ t
          linarith
        · show (d : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) + ε n
          linarith
    · intro H
      by_contra hcon
      push_neg at hcon
      have hlt : ((p.1 : L.Lvl) : ℝ) < (h p.2 : ℝ) := hcon
      obtain ⟨n, hn⟩ := hεlim _ (sub_pos.2 hlt)
      rcases H n with ⟨d, -, h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : (h p.2 : ℝ) ≤ ((d : L.Lvl) : ℝ) := h2
        linarith
      · have h2' : (h p.2 : ℝ) ≤ ((t : L.Lvl) : ℝ) := h2
        linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.union
    (MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun hdt => ?_) ?_
  · refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
    · exact measurableSet_le measurable_const
        ((measurable_subtype_coe.comp measurable_subtype_coe).add_const _)
    · exact G.mono hdt _ (PathAux.stop_le G hh d)
  · refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
    · exact measurableSet_le measurable_const
        ((measurable_subtype_coe.comp measurable_subtype_coe).add_const _)
    · exact PathAux.stop_le G hh t

lemma prog_loc_gen {G : Filtration L.Lvl m0} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) {h : Ω → L.Lvl} (hh : IsStopLevel G h) :
    IsStronglyProgressive G (locPhi φ h) := by
  intro i
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G i)]
      (fun p : Set.Iic i × Ω => φ p.1 p.2) := (hprog i).measurable
  have hm : Measurable[Subtype.instMeasurableSpace.prod (G i)]
      (fun p : Set.Iic i × Ω => locPhi φ h p.1 p.2) :=
    Measurable.ite (m := Subtype.instMeasurableSpace.prod (G i)) (ge_prog G hh i) hφm
      (measurable_const (a := (⊤ : EReal)))
  exact hm.stronglyMeasurable

lemma inPhi_loc_gen {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : InPhi S (locPhi φ h) := by
  refine ⟨meas_loc hφ.1 hh, fun ω => lsc_loc hφ.2.1 h ω, ?_⟩
  refine ui_of_abs_le hφ.2.2 (fun ℓ => ?_) (fun ℓ ω => ?_)
  · have he : (fun ω => (locPhi φ h (ℓ.1 ω) ω).toReal) =
        {ω | h ω ≤ ℓ.1 ω}.indicator (fun ω => (φ (ℓ.1 ω) ω).toReal) := by
      funext ω; by_cases hω : h ω ≤ ℓ.1 ω <;> simp [locPhi, Set.indicator, hω]
    rw [he]
    exact (hφ.2.2.1 ℓ).indicator (measurableSet_le (measurable_stop hh) (measurable_stop ℓ.2))
  · by_cases hω : h ω ≤ ℓ.1 ω
    · simp [locPhi, hω]
    · simp [locPhi, hω]

lemma inPhi_v2_loc_gen {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    InPhi_v2 S (locPhi φ h) :=
  ⟨inPhi_loc_gen hφ.1 hh, prog_loc_gen hφ.2.1 hh, wellPosed_of_cont (contWellPosed_loc hwp hh)⟩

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

namespace U3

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

end U3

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

namespace U3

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

end U3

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

namespace U3

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma isContLStar_bot {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ : L.Lvl → Ω → EReal} {ℓ : Ω → L.Lvl} (h : IsLStar S F u φ ℓ) :
    IsContLStar S F u φ (fun _ => L.bot) ℓ :=
  ⟨⟨h.1.1, ae_of_all _ fun ω => bot_le' _, fun ℓ' hℓ' _ => h.1.2 ℓ' hℓ'⟩,
    fun ℓ' hℓ' => h.2 ℓ' ⟨hℓ'.1, fun ℓ'' h'' => hℓ'.2.2 ℓ'' h'' (ae_of_all _ fun ω => bot_le' _)⟩⟩

lemma J_le_lbar {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) : J M M.v τ ≤ J M M.v ℓbar := by
  have hvW := contW_of_principal L M.hv
  have := hℓbar.1.2 τ hτ
  rwa [payVal_eq M hτ hvW, payVal_eq M hℓbar.1.1 hvW] at this

lemma eq_lbar_of_J {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ)
    (hJ : J M M.v ℓbar ≤ J M M.v τ) : τ =ᵐ[M.P] ℓbar := by
  have hvW := contW_of_principal L M.hv
  refine huniq _ _ ⟨hτ, fun ℓ' hℓ' => ?_⟩ hℓbar.1
  have := hℓbar.1.2 ℓ' hℓ'
  rw [payVal_eq M hℓ' hvW, payVal_eq M hτ hvW]
  rw [payVal_eq M hℓ' hvW, payVal_eq M hℓbar.1.1 hvW] at this
  linarith

lemma lint_pos_ne_top {P : Measure Ω} {X : Ω → EReal} {B : Ω → ℝ} (hB : Integrable B P)
    (hXB : ∀ᵐ ω ∂P, X ω ≤ ((B ω : ℝ) : EReal)) :
    ∫⁻ ω, (-(-X ω)).toENNReal ∂P ≠ ⊤ := by
  refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono_ae ?_)
  filter_upwards [hXB] with ω hω
  simp only [neg_neg]
  calc (X ω).toENNReal ≤ ((B ω : ℝ) : EReal).toENNReal := EReal.toENNReal_le_toENNReal hω
    _ = ENNReal.ofReal (B ω) := EReal.real_coe_toENNReal _

lemma ennr_sub_ne_bot (a b : ℝ≥0∞) (hb : b ≠ ⊤) : ((a : EReal) - (b : EReal)) ≠ ⊥ := by
  rw [← EReal.coe_ennreal_toReal hb]
  rcases eq_or_ne a ⊤ with h | h
  · rw [h, EReal.coe_ennreal_top, EReal.top_sub_coe]; exact top_ne_bot
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub]; exact EReal.coe_ne_bot _

lemma eExp_neg_ne_bot {P : Measure Ω} {X : Ω → EReal} {B : Ω → ℝ} (hB : Integrable B P)
    (hXB : ∀ᵐ ω ∂P, X ω ≤ ((B ω : ℝ) : EReal)) : eExp P (fun ω => -X ω) ≠ ⊥ := by
  have hneg := lint_pos_ne_top hB hXB
  unfold eExp
  rw [if_neg hneg]
  exact ennr_sub_ne_bot _ _ hneg

lemma eExp_negphi_top_bd {P : Measure Ω} {X : Ω → EReal} (hXm : Measurable X) {B : Ω → ℝ}
    (hB : Integrable B P) (hXB : ∀ᵐ ω ∂P, X ω ≤ ((B ω : ℝ) : EReal))
    (hbot : P {ω | X ω = ⊥} ≠ 0) : eExp P (fun ω => -X ω) = ⊤ := by
  classical
  have hneg := lint_pos_ne_top hB hXB
  have hpos : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤ := by
    have hDm : MeasurableSet {ω | X ω = ⊥} := hXm (measurableSet_singleton ⊥)
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * P {ω | X ω = ⊥} := (ENNReal.top_mul hbot).symm
      _ = ∫⁻ ω, {ω | X ω = ⊥}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P :=
          (lintegral_indicator_const hDm _).symm
      _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | X ω = ⊥}
        · rw [Set.indicator_of_mem hω]; simp only [mem_setOf_eq] at hω; rw [hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  unfold eExp
  rw [if_neg hneg, hpos, ← EReal.coe_ennreal_toReal hneg, EReal.coe_ennreal_top, EReal.top_sub_coe]

lemma agentObj_top_bd {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) {B : Ω → ℝ} (hB : Integrable B M.P)
    (hcB : ∀ᵐ ω ∂M.P, φ (c ω) ω ≤ ((B ω : ℝ) : EReal))
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) : agentObj S F u φ c = ⊤ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm, eExp_negphi_top_bd hcm hB hcB hbot, EReal.coe_add_top]

lemma agentObj_ne_bot_bd {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) {B : Ω → ℝ} (hB : Integrable B M.P)
    (hcB : ∀ᵐ ω ∂M.P, φ (c ω) ω ≤ ((B ω : ℝ) : EReal)) : agentObj S F u φ c ≠ ⊥ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm]
  intro h
  rcases EReal.add_eq_bot_iff.1 h with h1 | h1
  · exact EReal.coe_ne_bot _ h1
  · exact eExp_neg_ne_bot hB hcB h1

lemma bd_of_G {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi S φ) {ρ : Ω → L.Lvl}
    (hρ : IsStopLevel S.G ρ) (hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) :
    Integrable (fun ω => |(φ (ρ ω) ω).toReal|) M.P ∧
      ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≤ ((|(φ (ρ ω) ω).toReal| : ℝ) : EReal) := by
  refine ⟨(memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨ρ, hρ⟩)).abs, ?_⟩
  filter_upwards [hρf] with ω hω
  induction h : φ (ρ ω) ω using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd h hω
  | coe x => simp only [EReal.toReal_coe]; exact EReal.coe_le_coe_iff.2 (le_abs_self x)

lemma lstar_ge_of_top {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    {F : Learning S} {u : StatePayoff} {ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ) {c : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) (htop : agentObj S F u φ c = ⊤) :
    (∀ᵐ ω ∂M.P, c ω ≤ ℓ ω) ∧ (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) := by
  refine ⟨hℓ.2 c ⟨hc, fun ℓ' _ => htop ▸ le_top⟩, ?_⟩
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (htop ▸ hℓ.1.2 c hc)
  exact ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)

theorem regime {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Learning S}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ)
    {c' : Ω → L.Lvl} (hc' : IsStopLevel F.F c') {B : Ω → ℝ} (hB : Integrable B M.P)
    (hcB : ∀ᵐ ω ∂M.P, φ (c' ω) ω ≤ ((B ω : ℝ) : EReal)) :
    (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧ (∀ᵐ ω ∂M.P, ε ≤ ξ ω → c' ω ≤ ℓ ω) := by
  classical
  haveI := M.isProb
  set A : Set Ω := {ω | φ (t ω) ω = ⊥} with hAdef
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    phi_stop_meas_G hφ.2.1 ht (measurableSet_singleton ⊥)
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos htb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind (set_Mg S hAG) (by linarith) (by linarith)
  have hA1pos : M.P (A ∩ Z1) ≠ 0 := by
    intro h0
    have : M.P.real (A ∩ Z1) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hA1] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  let c : Ω → L.Lvl := fun ω => @ite _ (ω ∈ A ∩ Z1) (Classical.propDecidable _) (t ω) (c' ω)
  have hcF : IsStopLevel F.F c := by
    exact isStopLevel_pasteZ (Z := A ∩ Z1) (fun l B hB hBs => hZF l B hB (fun ω hω => by
        have := (hBs hω).2; show ξ ω < ε; simp only [hZ1, mem_setOf_eq] at this; linarith))
      (hAm.inter hZ1m) (measurable_stop ht) hc'
  have hctop : agentObj S F u φ c = ⊤ := by
    refine agentObj_top_bd hφ F hu hcF hB ?_ ?_
    · filter_upwards [hcB] with ω hω
      simp only [c]; split_ifs with ha
      · rw [ha.1]; exact bot_le
      · exact hω
    · refine fun h0 => hA1pos (measure_mono_null (fun ω hω => ?_) h0)
      simp only [c, mem_setOf_eq, if_pos hω]
      exact hω.1
  obtain ⟨hl1, hfin'⟩ := lstar_ge_of_top hφ hℓ hcF hctop
  refine ⟨hfin', ?_⟩
  filter_upwards [hl1] with ω h1 hz
  have hz' : ω ∉ A ∩ Z1 := fun h' => by
    have := h'.2; simp only [hZ1, mem_setOf_eq] at this; linarith
  simp only [c, if_neg hz'] at h1
  exact h1

noncomputable def mixB (S : Setting M L) {P0 : Set Ω} (hP0 : MeasurableSet P0) {Z : Set Ω}
    (hZ : MeasurableSet Z) : Learning S :=
  mixRLG S (isStopLevel_const S.G L.bot) hP0 hZ

section mixB
variable {S : Setting M L} {P0 : Set Ω} {hP0 : MeasurableSet P0} {Z : Set Ω}
  {hZ : MeasurableSet Z}

lemma mixB_Z (l : L.Lvl) (B : Set Ω) (hB : MeasurableSet B) (hBZ : B ⊆ Z) :
    MeasurableSet[(mixB S hP0 hZ).F l] B :=
  mixR_sub (S := S) (hσ := isStopLevel_const S.G L.bot) (hP0 := hP0) l hB hBZ

lemma mixB_P0 (l : L.Lvl) : MeasurableSet[(mixB S hP0 hZ).F l] P0 := by
  have h := mixR_P0 (S := S) (hσ := isStopLevel_const S.G L.bot) (hP0 := hP0) (Z := Z) l
  have e : P0 ∩ {ω | (fun _ : Ω => L.bot) ω ≤ l} = P0 := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]; exact fun _ => bot_le' l
  rw [e] at h; exact h

lemma mixB_G (l : L.Lvl) {B : Set Ω} (hB : MeasurableSet[S.G l] B) :
    MeasurableSet[(mixB S hP0 hZ).F l] B :=
  mixR_G (S := S) (hσ := isStopLevel_const S.G L.bot) (hP0 := hP0) l hB

lemma mixB_cell {K : Set Ω} (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P0 ∨ Disjoint K P0) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (mixB S hP0 hZ).F ℓ) : ∃ τ, IsStopLevel S.G τ ∧ ∀ ω ∈ K, ℓ ω = τ ω :=
  cell_repG (S := S) (hσ := isStopLevel_const S.G L.bot) (hP0 := hP0) (Z := Z) hKZ hKP hℓ

open Classical in

lemma mixB_ite {ρ1 ρ2 : Ω → L.Lvl} (h1 : IsStopLevel S.G ρ1) (h2 : IsStopLevel S.G ρ2) :
    IsStopLevel (mixB S hP0 hZ).F (fun ω => if ω ∈ P0 then ρ1 ω else ρ2 ω) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | (if ω ∈ P0 then ρ1 ω else ρ2 ω) ≤ i} =
      (P0 ∩ {ω | ρ1 ω ≤ i}) ∪ (P0ᶜ ∩ {ω | ρ2 ω ≤ i}) := by
    ext ω; by_cases hω : ω ∈ P0 <;> simp [hω]
  rw [e]
  exact ((mixB_P0 i).inter (mixB_G i (measurableSet_stop_le h1 i))).union
    ((mixB_P0 i).compl.inter (mixB_G i (measurableSet_stop_le h2 i)))

end mixB

lemma J_le_off_Z (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) {g : Ω → ℝ} (hg : Measurable[MgS S] g)
    (hgi : Integrable g M.P) (hle : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → rv M M.v ℓ ω ≤ g ω) :
    J M M.v ℓ ≤ ε * C + (1 - ε) * ∫ ω, g ω ∂M.P := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
  have hle' : ∀ᵐ ω ∂M.P, rv M M.v ℓ ω ≤
      {ω | ξ ω < ε}.indicator (fun _ => C) ω + {ω | ξ ω < ε}ᶜ.indicator g ω := by
    filter_upwards [hle] with ω hω
    by_cases hz : ω ∈ {ω | ξ ω < ε}
    · rw [indicator_of_mem hz, indicator_of_notMem (fun h : ω ∈ {ω | ξ ω < ε}ᶜ => h hz), add_zero]
      exact (le_abs_self _).trans (hC ℓ ω)
    · rw [indicator_of_notMem hz, indicator_of_mem hz, zero_add]
      exact hω (not_lt.1 hz)
  have hi1 : Integrable ({ω | ξ ω < ε}.indicator (fun _ => C)) M.P :=
    (integrable_const C).indicator hZ
  have hi2 : Integrable ({ω | ξ ω < ε}ᶜ.indicator g) M.P := hgi.indicator hZ.compl
  have h := integral_mono_ae (integrable_rv M hvW hℓ) (hi1.add hi2) hle'
  rw [integral_add' hi1 hi2, integral_indicator_const _ hZ,
    integral_compl_xi S hξ hmap hind hg hgi h0 h1, realMeas_xi M hξ hmap h0 h1] at h
  unfold J
  simpa [smul_eq_mul, mul_comm] using h

lemma J_le_C {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : J M M.v ℓ ≤ C := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  unfold J
  calc ∫ ω, rv M M.v ℓ ω ∂M.P ≤ ∫ _ω, C ∂M.P :=
        integral_mono_ae (integrable_rv M hvW hℓ) (integrable_const C)
          (ae_of_all _ fun ω => (le_abs_self _).trans (hC ℓ ω))
    _ = C := by simp

end U3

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

namespace U3

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma bad_anti {a b : L.Lvl} (h : a ≤ b) : M.v.bad b ≤ M.v.bad a :=
  M.hv.bad_strictAnti.antitoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma null_of_bad_off_Z (S : Setting M L) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {A : Set Ω} (hA : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A)
    (hn : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 0 → ω ∉ A) : M.P A = 0 := by
  by_contra hne
  apply pos_bad hp0 hp1 (Gtop_le_top' S _ hA) hne
  refine null_of_off_Z S hξ hmap hind
    ((set_Mg S hA).inter (θ_meas_Mg S (measurableSet_singleton 0))) h0.le h1 ?_
  filter_upwards [hn] with ω hω hz hc
  exact hω hz hc.2 hc.1

lemma outcome_v {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (F : Learning S) :
    IsLStar S F M.v φ (lstar S F M.v φ) ∧ outcome S F M.v φ = J M M.v (lstar S F M.v φ) := by
  obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F M.v (v_prefs M))
  exact ⟨hL, by rw [he, payVal_eq M hL.1.1 (contW_of_principal L M.hv)]⟩

theorem case_NF {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hbt : L.bot < (⟨L.top, top_mem L⟩ : L.Lvl))
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    (hNF : ∀ ρ, IsStopLevel S.G ρ → ¬ ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) : False := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  have hZ : MeasurableSet {ω | ξ ω < (1 / 2 : ℝ)} := hξ measurableSet_Iio
  set F : Learning S := mixB S MeasurableSet.empty hZ with hF
  obtain ⟨hL, he⟩ := outcome_v hφ F
  have htopℓ := contLStar_top_of_NF hφ hp0 (isStopLevel_const S.G L.bot)
    (fun ρ hρ _ => hNF ρ hρ) hξ hmap hind (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (isStopLevel_const S.G L.bot) MeasurableSet.empty (fun ω h => h.elim) (u := M.v)
    (isContLStar_bot hL)
  have hout : outcome S F M.v φ = J M M.v (fun _ => topL) := by
    rw [he]; exact J_congr_ae htopℓ
  have h1 := sb_lb hℓbar.1.1 F (stop_of_G F hℓbar.1.1) (ae_of_all _ fun ω => le_rfl)
  have h2 := hdom F M.v (v_prefs M)
  have htop_eq : (fun _ => topL) =ᵐ[M.P] ℓbar :=
    eq_lbar_of_J hℓbar huniq (isStopLevel_const _ _) (by rw [← hout]; exact h1.trans h2)

  set K : Set Ω := {ω | ξ ω < (1 / 2 : ℝ)} ∩ {ω | M.θ ω = 0} with hK
  have hKm : MeasurableSet K := hZ.inter (M.θ_meas (measurableSet_singleton 0))
  let m : Ω → L.Lvl := fun ω => @ite _ (ω ∈ K) (Classical.propDecidable _) L.bot topL
  have hmF : IsStopLevel F.F m :=
    isStopLevel_pasteZ (Z := K) (fun l B hB hBs => mixB_Z l B hB (fun ω hω => (hBs hω).1))
      hKm measurable_const (isStopLevel_const _ topL)
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [htop_eq] with ω h
    rw [← h]; exact le_topLvV _
  have h3 := sb_lb hℓbar.1.1 F hmF hmle
  set d : ℝ := M.v.bad L.bot - M.v.bad topL with hd
  have hdpos : 0 < d := sub_pos.2 (bad_lt M.hv hbt)
  have hrv : rv M M.v m = fun ω => rv M M.v (fun _ => topL) ω + K.indicator (fun _ => d) ω := by
    funext ω
    by_cases hω : ω ∈ K
    · have hθ : M.θ ω = 0 := hω.2
      simp only [m, if_pos hω, indicator_of_mem hω, rv_zero (M := M) M.v hθ, hd]
      ring
    · simp only [rv, m, if_neg hω, indicator_of_notMem hω, add_zero]
  have hJm : J M M.v m = J M M.v (fun _ => topL) + M.P.real K * d := by
    unfold J
    rw [hrv, integral_add (integrable_rv M hvW measurable_const)
      ((integrable_const d).indicator hKm), integral_indicator_const _ hKm, smul_eq_mul]
  have hK0 : M.P.real K = M.P.real {ω | M.θ ω = 0} * (1 / 2) := by
    rw [hK, inter_comm]
    exact realMeas_inter_xi S hξ hmap hind (θ_meas_Mg S (measurableSet_singleton 0))
      (by norm_num) (by norm_num)
  have hθ0 : 0 < M.P.real {ω | M.θ ω = 0} := by
    have := pos_bad (S := S) hp0 hp1 (A := univ) MeasurableSet.univ (by simp)
    rw [univ_inter] at this
    rw [measureReal_def]; exact ENNReal.toReal_pos this (measure_ne_top _ _)
  have : 0 < M.P.real K * d := by rw [hK0]; positivity
  have := h3.trans h2
  rw [hJm, hout] at this
  linarith

theorem kappa_eps {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    {ρ0 : Ω → L.Lvl} (hρ0 : IsStopLevel S.G ρ0) (hρ0f : ∀ᵐ ω ∂M.P, φ (ρ0 ω) ω ≠ ⊤)
    {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ τ, IsStopLevel S.G τ ∧ (∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤) ∧
      (∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ τ ω) ∧
      J M M.v ℓbar ≤ ε * C + (1 - ε) * J M M.v τ := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
  set F : Learning S := mixB S MeasurableSet.empty hZ with hF
  obtain ⟨hL, he⟩ := outcome_v hφ F
  set ℓ := lstar S F M.v φ with hℓdef
  have hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B :=
    fun l B hB hBZ => mixB_Z l B hB hBZ
  have hreg : ∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) →
      (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧ (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
    intro ρ hρ hρf
    obtain ⟨hBi, hBle⟩ := bd_of_G hφ.1 hρ hρf
    exact regime hφ ht htb hξ hmap hind h0 h1.le hZF hvW hL (stop_of_G F hρ) hBi hBle
  obtain ⟨τ, hτ, hτe⟩ := mixB_cell (S := S) (hP0 := MeasurableSet.empty) (hZ := hZ)
    (K := {ω | ξ ω < ε}ᶜ) subset_rfl (Or.inr (disjoint_empty _)) hL.1.1
  have hfinℓ := (hreg ρ0 hρ0 hρ0f).1
  have hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    have hB : MeasurableSet[MgS S] {ω | φ (τ ω) ω = ⊤} :=
      set_Mg S (phi_stop_meas_G hφ.2.1 hτ (measurableSet_singleton ⊤))
    have h00 := null_of_off_Z S hξ hmap hind hB h0.le h1 (by
      filter_upwards [hfinℓ] with ω hω hz hc
      have hK : ω ∈ {ω | ξ ω < ε}ᶜ := fun h' => (not_lt.2 hz) h'
      apply hω; rw [hτe ω hK]; exact hc)
    rw [ae_iff]; simpa only [not_not] using h00
  refine ⟨τ, hτ, hτf, fun ρ hρ hρf => ?_, ?_⟩
  · have hB : MeasurableSet[MgS S] {ω | τ ω < ρ ω} :=
      set_Mg S (measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hρ))
    have h00 := null_of_off_Z S hξ hmap hind hB h0.le h1 (by
      filter_upwards [(hreg ρ hρ hρf).2] with ω hω hz hc
      have hK : ω ∈ {ω | ξ ω < ε}ᶜ := fun h' => (not_lt.2 hz) h'
      have := hω hz; rw [hτe ω hK] at this
      exact absurd hc (not_lt.2 this))
    rw [measure_eq_zero_iff_ae_notMem] at h00
    filter_upwards [h00] with ω hω
    exact not_lt.1 hω
  · have hJ := J_le_off_Z S hξ hmap hind h0.le h1.le hC (measurable_stop hL.1.1)
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)) (integrable_rv M hvW (measurable_stop hτ))
      (ae_of_all _ fun ω hz => by
        have hK : ω ∈ {ω | ξ ω < ε}ᶜ := fun h' => (not_lt.2 hz) h'
        simp only [rv, hτe ω hK]; exact le_rfl)
    have h1' := sb_lb hℓbar.1.1 F (stop_of_G F hℓbar.1.1) (ae_of_all _ fun ω => le_rfl)
    have h2 := hdom F M.v (v_prefs M)
    rw [he] at h2
    unfold J at hJ h1' h2 ⊢
    linarith

theorem step1G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    {ρ0 : Ω → L.Lvl} (hρ0 : IsStopLevel S.G ρ0) (hρ0f : ∀ᵐ ω ∂M.P, φ (ρ0 ω) ω ≠ ⊤) :
    (∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω) ∧
      (∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) := by
  have hvW := contW_of_principal L M.hv
  obtain ⟨C, hC⟩ := rv_bound M hvW
  obtain ⟨κ, hκ, hκf, hκmax, -⟩ := kappa_eps hℓbar hφ ht htb hξ hmap hind hdom hρ0 hρ0f hC
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hJκ := J_le_lbar hℓbar hκ
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * (J M M.v ℓbar - J M M.v κ) ≤ ε * (C - J M M.v κ) := by
    intro ε h0 h1
    obtain ⟨τ, hτ, hτf, hτmax, hJ⟩ := kappa_eps hℓbar hφ ht htb hξ hmap hind hdom hρ0 hρ0f hC h0 h1
    have e : τ =ᵐ[M.P] κ := by
      filter_upwards [hτmax κ hκ hκf, hκmax τ hτ hτf] with ω a b
      exact le_antisymm b a
    rw [J_congr_ae e] at hJ
    nlinarith
  have hb := nonpos_of_eps hineq
  have heq := eq_lbar_of_J hℓbar huniq hκ (by linarith)
  refine ⟨fun ρ hρ hρf => ?_, ?_⟩
  · filter_upwards [hκmax ρ hρ hρf, heq] with ω a b
    rwa [b] at a
  · filter_upwards [hκf, heq] with ω a b
    rwa [b] at a

end U3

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

namespace U3

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem step2G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    (hmax : ∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω)
    (hℓf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) :
    ∀ᵐ ω ∂M.P, ℓbar ω = L.bot := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set P0 : Set Ω := {ω | M.θ ω = 1} with hP0def
  have hP0 : MeasurableSet P0 := M.θ_meas (measurableSet_singleton 1)
  let m : Ω → L.Lvl := fun ω => @ite _ (ω ∈ P0) (Classical.propDecidable _) (ℓbar ω) L.bot
  have hZh : MeasurableSet {ω | ξ ω < (1 / 2 : ℝ)} := hξ measurableSet_Iio
  have hmm : Measurable m :=
    measurable_stop (mixB_ite (S := S) (hP0 := hP0) (hZ := hZh) hℓbar.1.1 (isStopLevel_const _ L.bot))
  have hmle : ∀ ω, m ω ≤ ℓbar ω := fun ω => by
    simp only [m]; split_ifs
    · exact le_rfl
    · exact bot_le' _
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 → J M M.v m ≤ ε * C + (1 - ε) * J M M.v ℓbar := by
    intro ε h0 h1
    have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
    set F : Learning S := mixB S hP0 hZ with hF
    obtain ⟨hL, he⟩ := outcome_v hφ F
    set ℓ := lstar S F M.v φ with hℓdef
    have hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B :=
      fun l B hB hBZ => mixB_Z l B hB hBZ
    obtain ⟨hBi, hBle⟩ := bd_of_G hφ.1 hℓbar.1.1 hℓf
    have reg := regime hφ ht htb hξ hmap hind h0 h1.le hZF hvW hL (stop_of_G F hℓbar.1.1) hBi hBle
    obtain ⟨τ1, hτ1, hτ1e⟩ := mixB_cell (S := S) (hP0 := hP0) (hZ := hZ)
      (K := {ω | ξ ω < ε}ᶜ ∩ P0) inter_subset_left (Or.inl inter_subset_right) hL.1.1
    obtain ⟨τ0, hτ0, hτ0e⟩ := mixB_cell (S := S) (hP0 := hP0) (hZ := hZ)
      (K := {ω | ξ ω < ε}ᶜ ∩ P0ᶜ) inter_subset_left
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hL.1.1
    have hτ1f : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ := by
      have h00 := null_of_good_off_Z S hp0 hξ hmap hind h0 h1 (A := {ω | φ (τ1 ω) ω = ⊤})
        (phi_stop_meas_G hφ.2.1 hτ1 (measurableSet_singleton ⊤)) (by
          filter_upwards [reg.1] with ω hω hz hθ hc
          have hK : ω ∈ {ω | ξ ω < ε}ᶜ ∩ P0 := ⟨fun h' => (not_lt.2 hz) h', hθ⟩
          apply hω; rw [hτ1e ω hK]; exact hc)
      rw [ae_iff]; simpa only [not_not] using h00
    have hτ0f : ∀ᵐ ω ∂M.P, φ (τ0 ω) ω ≠ ⊤ := by
      have h00 := null_of_bad_off_Z S hp0 hp1 hξ hmap hind h0 h1 (A := {ω | φ (τ0 ω) ω = ⊤})
        (phi_stop_meas_G hφ.2.1 hτ0 (measurableSet_singleton ⊤)) (by
          filter_upwards [reg.1] with ω hω hz hθ hc
          have hK : ω ∈ {ω | ξ ω < ε}ᶜ ∩ P0ᶜ := ⟨fun h' => (not_lt.2 hz) h', fun h' => by
            have : M.θ ω = 1 := h'; rw [hθ] at this; exact zero_ne_one this⟩
          apply hω; rw [hτ0e ω hK]; exact hc)
      rw [ae_iff]; simpa only [not_not] using h00
    have hoff : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ℓ ω = ℓbar ω := by
      filter_upwards [reg.2, hmax τ1 hτ1 hτ1f, hmax τ0 hτ0 hτ0f] with ω h2 a1 a0 hz
      have hz' : ω ∈ {ω | ξ ω < ε}ᶜ := fun h' => (not_lt.2 hz) h'
      refine le_antisymm ?_ (h2 hz)
      by_cases hθ : ω ∈ P0
      · rw [hτ1e ω ⟨hz', hθ⟩]; exact a1
      · rw [hτ0e ω ⟨hz', hθ⟩]; exact a0
    have hJ := J_le_off_Z S hξ hmap hind h0.le h1.le hC (measurable_stop hL.1.1)
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hℓbar.1.1))
      (integrable_rv M hvW (measurable_stop hℓbar.1.1))
      (by filter_upwards [hoff] with ω hω hz; simp only [rv, hω hz]; exact le_rfl)
    have hmF : IsStopLevel F.F m := mixB_ite hℓbar.1.1 (isStopLevel_const _ L.bot)
    have h3 := sb_lb hℓbar.1.1 F hmF (ae_of_all _ hmle)
    have h2 := hdom F M.v (v_prefs M)
    rw [he] at h2
    unfold J at hJ h3 h2 ⊢
    linarith

  set k : Ω → ℝ := fun ω => rv M M.v m ω - rv M M.v ℓbar ω with hk
  have hknn : ∀ ω, 0 ≤ k ω := fun ω => by
    simp only [hk, rv, m]
    split_ifs with h
    · simp
    · have hθ : M.θ ω = 0 := by
        rcases M.θ_binary ω with e | e
        · exact e
        · exact absurd e h
      simp only [StatePayoff.ind, hθ]
      have := bad_anti (M := M) (bot_le' (ℓbar ω))
      linarith
  have hki : Integrable k M.P :=
    (integrable_rv M hvW hmm).sub (integrable_rv M hvW (measurable_stop hℓbar.1.1))
  have hkint : ∫ ω, k ω ∂M.P = J M M.v m - J M M.v ℓbar := by
    unfold J; rw [hk, integral_sub (integrable_rv M hvW hmm)
      (integrable_rv M hvW (measurable_stop hℓbar.1.1))]
  have hJl := J_le_C hC (measurable_stop hℓbar.1.1)
  have hk0 : ∫ ω, k ω ∂M.P ≤ 0 := by
    refine nonpos_of_eps (a := C - J M M.v ℓbar) fun ε h0 h1 => ?_
    have := hineq ε h0 h1
    have hpos : 0 ≤ ∫ ω, k ω ∂M.P := integral_nonneg hknn
    rw [hkint] at hpos ⊢
    nlinarith
  have hkae : k =ᵐ[M.P] 0 :=
    (integral_eq_zero_iff_of_nonneg hknn hki).1 (le_antisymm hk0 (integral_nonneg hknn))
  have hD : MeasurableSet[Filtration.top' S.G] {ω | L.bot < ℓbar ω} :=
    Gtop_le_top' S _ (measurableSet_lt measurable_const (measurable_stop_G hℓbar.1.1))
  have hD0 : M.P {ω | L.bot < ℓbar ω} = 0 := by
    by_contra hne
    apply pos_bad hp0 hp1 hD hne
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hkae)
    simp only [mem_setOf_eq, Pi.zero_apply]
    have hθ : M.θ ω = 0 := hω.2
    have hn1 : ω ∉ P0 := fun h => by
      have : M.θ ω = 1 := h; rw [hθ] at this; exact zero_ne_one this
    simp only [hk, rv, m, if_neg hn1, StatePayoff.ind, hθ]
    have := bad_lt M.hv hω.1
    intro h; linarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD0] with ω hω
  exact le_antisymm (not_lt.1 hω) (bot_le' _)

end U3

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

namespace U3

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem step3_one (hinf : ¬ L.carrier.Finite) {S : Setting M L} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsLBar S ℓbar) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | φ (t ω) ω = ⊥} ≠ 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    (hmax : ∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω)
    (hℓf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) (hbot : ∀ᵐ ω ∂M.P, ℓbar ω = L.bot)
    (h0l : L.Lvl) (hlt : L.bot < h0l) (n : ℕ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, h0l ≤ l → ¬ φ l ω ≤ (n : EReal) := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  obtain ⟨Cb, hC⟩ := rv_bound M hvW
  set ψ : L.Lvl → Ω → EReal := locPhi φ (fun _ => h0l) with hψ
  have hψprog : IsStronglyProgressive S.G ψ := prog_loc_gen hφ.2.1 (isStopLevel_const S.G h0l)
  have hψlsc : ∀ ω, LowerSemicontinuous (fun l => ψ l ω) := lsc_loc hφ.1.2.1 _
  set E : Set (L.Lvl × Ω) := {p | ψ p.1 p.2 ≤ (n : EReal)} with hE
  obtain ⟨d, hd, hdE⟩ := debut_stop hinf S.G S.G_rc M.P E (le_prog hψprog _) (le_closed hψlsc _)
  set Pi0 : Set Ω := {ω | ψ (d ω) ω ≤ (n : EReal)} with hPi
  have hPiG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] Pi0 :=
    phi_stop_meas_G hψprog hd measurableSet_Iic
  set C : Set Ω := Pi0 ∩ {ω | M.θ ω = 0} with hCdef
  have hCMg : MeasurableSet[MgS S] C := (set_Mg S hPiG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hCm : MeasurableSet C := MgS_le S _ hCMg
  have hCd : ∀ ω ∈ C, h0l ≤ d ω ∧ φ (d ω) ω ≤ (n : EReal) := by
    intro ω hω
    have h1 : ψ (d ω) ω ≤ (n : EReal) := hω.1
    by_cases hle : h0l ≤ d ω
    · simp only [hψ, locPhi, if_pos hle] at h1; exact ⟨hle, h1⟩
    · simp only [hψ, locPhi, if_neg hle, top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)

  have hφbot : ∀ᵐ ω ∂M.P, φ L.bot ω ≠ ⊤ := by
    filter_upwards [hℓf, hbot] with ω h1 h2; rwa [h2] at h1
  obtain ⟨hB0i, hB0le⟩ := bd_of_G (ρ := fun _ => L.bot) hφ.1 (isStopLevel_const S.G L.bot) hφbot
  set B0 : Ω → ℝ := fun ω => |(φ L.bot ω).toReal| with hB0

  set k : Ω → ℝ := C.indicator (fun ω => M.v.bad L.bot - M.v.bad (d ω)) with hk
  have hkMg : Measurable[MgS S] k :=
    Measurable.indicator (m := MgS S)
      (measurable_const.sub (measurable_comp_lvl (meas_MgS_of_stop hd) hvW.2)) hCMg
  have hknn : ∀ ω, 0 ≤ k ω := fun ω => by
    simp only [hk, Set.indicator]; split_ifs
    · exact sub_nonneg.2 (bad_anti (M := M) (bot_le' _))
    · exact le_rfl
  have hki : Integrable k M.P := by
    obtain ⟨Cbb, hCbb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (hkMg.mono (MgS_le S) le_rfl).aestronglyMeasurable
      (Cbb + Cbb) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        simp only [hk, Set.indicator]; split_ifs
        · exact le_trans (abs_sub _ _) (add_le_add (hCbb _) (hCbb _))
        · simp only [abs_zero]; linarith [(abs_nonneg _).trans (hCbb L.bot)])
  have hJb := J_le_C hC (measurable_const (a := L.bot))
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, k ω ∂M.P ≤ ε * (Cb - J M M.v (fun _ => L.bot)) := by
    intro ε h0 h1
    have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
    set F : Learning S := mixB S hCm hZ with hF
    obtain ⟨hL, he⟩ := outcome_v hφ F
    set ℓ := lstar S F M.v φ with hℓdef
    have hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B :=
      fun l B hB hBZ => mixB_Z l B hB hBZ
    let c' : Ω → L.Lvl := fun ω => @ite _ (ω ∈ C) (Classical.propDecidable _) (d ω) L.bot
    have hc' : IsStopLevel F.F c' := mixB_ite hd (isStopLevel_const _ L.bot)
    have hBi : Integrable (fun ω => (n : ℝ) + B0 ω) M.P := (integrable_const _).add hB0i
    have hcB : ∀ᵐ ω ∂M.P, φ (c' ω) ω ≤ (((n : ℝ) + B0 ω : ℝ) : EReal) := by
      filter_upwards [hB0le] with ω hω
      have hB0n : 0 ≤ B0 ω := abs_nonneg _
      simp only [c']
      split_ifs with hc
      · refine (hCd ω hc).2.trans ?_
        exact EReal.coe_le_coe_iff.2 (by linarith)
      · refine hω.trans (EReal.coe_le_coe_iff.2 ?_)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp only [hB0]; linarith
    have reg := regime hφ ht htb hξ hmap hind h0 h1.le hZF hvW hL hc' hBi hcB
    obtain ⟨τ0, hτ0, hτ0e⟩ := mixB_cell (S := S) (hP0 := hCm) (hZ := hZ)
      (K := {ω | ξ ω < ε}ᶜ ∩ Cᶜ) inter_subset_left
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hL.1.1
    have hτ0f : ∀ᵐ ω ∂M.P, φ (τ0 ω) ω ≠ ⊤ := by
      have h00 := null_of_good_off_Z S hp0 hξ hmap hind h0 h1 (A := {ω | φ (τ0 ω) ω = ⊤})
        (phi_stop_meas_G hφ.2.1 hτ0 (measurableSet_singleton ⊤)) (by
          filter_upwards [reg.1] with ω hω hz hθ hc
          have hK : ω ∈ {ω | ξ ω < ε}ᶜ ∩ Cᶜ := ⟨fun h' => (not_lt.2 hz) h', fun h' => by
            have : M.θ ω = 0 := h'.2; rw [hθ] at this; exact one_ne_zero this⟩
          apply hω; rw [hτ0e ω hK]; exact hc)
      rw [ae_iff]; simpa only [not_not] using h00
    have hle : ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
        rv M M.v ℓ ω ≤ rv M M.v (fun _ => L.bot) ω - k ω := by
      filter_upwards [reg.2, hmax τ0 hτ0 hτ0f, hbot] with ω h2 a0 hb hz
      have hz' : ω ∈ {ω | ξ ω < ε}ᶜ := fun h' => (not_lt.2 hz) h'
      by_cases hcω : ω ∈ C
      · have hθ : M.θ ω = 0 := hcω.2
        have hge : d ω ≤ ℓ ω := by
          have := h2 hz; simp only [c', if_pos hcω] at this; exact this
        rw [rv_zero (M := M) M.v hθ, rv_zero (M := M) M.v hθ]
        simp only [hk, indicator_of_mem hcω]
        linarith [bad_anti (M := M) hge]
      · have heq : ℓ ω = L.bot := by
          rw [hτ0e ω ⟨hz', hcω⟩]; exact le_antisymm (hb ▸ a0) (bot_le' _)
        simp only [rv, heq, hk, indicator_of_notMem hcω, sub_zero]
        exact le_rfl
    have hgMg : Measurable[MgS S] (fun ω => rv M M.v (fun _ => L.bot) ω - k ω) :=
      (measurable_rv_MgS S hvW measurable_const).sub hkMg
    have hgi : Integrable (fun ω => rv M M.v (fun _ => L.bot) ω - k ω) M.P :=
      (integrable_rv M hvW measurable_const).sub hki
    have hJ := J_le_off_Z S hξ hmap hind h0.le h1.le hC (measurable_stop hL.1.1) hgMg hgi hle
    rw [integral_sub (integrable_rv M hvW measurable_const) hki] at hJ
    have h3 := sb_lb hℓbar.1.1 F (isStopLevel_const _ L.bot) (ae_of_all _ fun ω => bot_le' _)
    have h2 := hdom F M.v (v_prefs M)
    rw [he] at h2
    unfold J at hJ h3 h2 hJb ⊢
    nlinarith
  have hk0 : ∫ ω, k ω ∂M.P ≤ 0 := nonpos_of_eps hineq
  have hkae : k =ᵐ[M.P] 0 :=
    (integral_eq_zero_iff_of_nonneg hknn hki).1 (le_antisymm hk0 (integral_nonneg hknn))
  have hC0 : M.P C = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hkae)
    simp only [mem_setOf_eq, Pi.zero_apply, hk, indicator_of_mem hω]
    have := bad_lt M.hv (lt_of_lt_of_le hlt (hCd ω hω).1)
    intro h; linarith
  have hPi0 : M.P Pi0 = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 (Gtop_le_top' S _ hPiG) hne hC0
  filter_upwards [hdE, measure_eq_zero_iff_ae_notMem.1 hPi0] with ω hE' hPiω l hl hφl
  have hlE : (l, ω) ∈ E := by
    show ψ l ω ≤ (n : EReal)
    simp only [hψ, locPhi, if_pos hl]; exact hφl
  exact hPiω (hE' l hlE).1

end U3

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

namespace U3

open RobustTechReg.Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma interval_levels (hinf : ¬ L.carrier.Finite) :
    (∃ lv : ℕ → L.Lvl, (∀ k, L.bot < lv k) ∧ ∀ l : L.Lvl, L.bot < l → ∃ k, lv k ≤ l) ∧
      L.bot < (⟨L.top, top_mem L⟩ : L.Lvl) := by
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  have hlt : a < b := by
    rcases eq_or_lt_of_le hab with h | h
    · exfalso; apply hinf; rw [hL, h, Icc_self]; exact finite_singleton b
    · exact h
  have hbot : ((L.bot : L.Lvl) : ℝ) = a := by
    show sInf L.carrier = a; rw [hL]; exact csInf_Icc hab
  have htop : L.top = b := by
    show sSup L.carrier = b; rw [hL]; exact csSup_Icc hab
  have hmem : ∀ k : ℕ, a + (b - a) / ((k : ℝ) + 2) ∈ L.carrier := fun k => by
    rw [hL]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 0 < (b - a) / ((k : ℝ) + 2) := div_pos (by linarith) hk
    have h2 : (b - a) / ((k : ℝ) + 2) ≤ b - a :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    constructor <;> linarith
  refine ⟨⟨fun k => ⟨_, hmem k⟩, fun k => ?_, fun l hl => ?_⟩, ?_⟩
  · show ((L.bot : L.Lvl) : ℝ) < a + (b - a) / ((k : ℝ) + 2)
    rw [hbot]
    have : 0 < (b - a) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  · have hl' : a < (l : ℝ) := by rw [← hbot]; exact hl
    obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / ((l : ℝ) - a))
    refine ⟨k, ?_⟩
    show a + (b - a) / ((k : ℝ) + 2) ≤ (l : ℝ)
    have hla : 0 < (l : ℝ) - a := by linarith
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : (b - a) / ((k : ℝ) + 2) ≤ (l : ℝ) - a := by
      rw [div_le_iff₀ hk2]
      rw [div_le_iff₀ hla] at hk
      nlinarith
    linarith
  · show ((L.bot : L.Lvl) : ℝ) < L.top
    rw [hbot, htop]; exact hlt

theorem undom_infsub_G (hinf : ¬ L.carrier.Finite) {S : Setting M L} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hninf : ¬ NoInfSubsidy S φ) (hdom : Dominates S φ (sandbox ℓbar)) : False := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  obtain ⟨⟨lv, hlv, hlvd⟩, hbt⟩ := interval_levels hinf
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨t, ht, htb⟩ : ∃ t, IsStopLevel S.G t ∧ M.P {ω | φ (t ω) ω = ⊥} ≠ 0 := by
    unfold NoInfSubsidy at hninf
    push_neg at hninf
    obtain ⟨s, hs, hne⟩ := hninf
    refine ⟨s, hs, fun h0 => hne ?_⟩
    rw [ae_iff]; simpa only [not_not] using h0
  by_cases hex : ∃ ρ, IsStopLevel S.G ρ ∧ ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤
  swap
  · push_neg at hex
    exact case_NF hℓbar huniq hp0 hp1 hbt hφ hξ hmap hind hdom.1 hex
  obtain ⟨ρ0, hρ0, hρ0f⟩ := hex
  obtain ⟨hmax, hℓf⟩ := step1G hℓbar huniq hφ ht htb hξ hmap hind hdom.1 hρ0 hρ0f
  have hbot := step2G hℓbar hp0 hp1 hφ ht htb hξ hmap hind hdom.1 hmax hℓf
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, L.bot < l → φ l ω = ⊤ := by
    have h := fun k n => step3_one hinf hℓbar hp0 hp1 hφ ht htb hξ hmap hind hdom.1 hmax hℓf
      hbot (lv k) (hlv k) n
    have h' : ∀ᵐ ω ∂M.P, ∀ k n, ∀ l : L.Lvl, lv k ≤ l → ¬ φ l ω ≤ ((n : ℕ) : EReal) := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro n; exact h k n
    filter_upwards [h'] with ω hω l hl
    by_contra hne
    obtain ⟨k, hk⟩ := hlvd l hl
    induction hφl : φ l ω using EReal.rec with
    | bot => exact hω k 0 l hk (by rw [hφl]; exact bot_le)
    | top => exact hne hφl
    | coe x =>
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact hω k n l hk (by rw [hφl]; exact_mod_cast hn)

  obtain ⟨F1, u1, hu1, hlt⟩ := hdom.2
  have hu1W := contW_of_prefs L M.hv hu1
  have hsb := sandbox_inPhi_v2 hℓbar.1.1
  obtain ⟨hLs, hes⟩ := outcome_spec (hsb.2.2 F1 u1 hu1)
  obtain ⟨hLp, hep⟩ := outcome_spec (hφ.2.2 F1 u1 hu1)
  have hbF : IsStopLevel F1.F (fun _ => L.bot) := isStopLevel_const _ _

  have hs_obj : agentObj S F1 u1 (sandbox ℓbar) (lstar S F1 u1 (sandbox ℓbar)) ≠ ⊥ := by
    have h1 := hLs.1.2 _ hbF
    rw [agentObj_sandbox F1 hu1W (measurable_stop hℓbar.1.1) hbF,
      if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact fun h => EReal.coe_ne_bot _ (le_bot_iff.1 (h ▸ h1))
  have hs_bot : ∀ᵐ ω ∂M.P, lstar S F1 u1 (sandbox ℓbar) ω = L.bot := by
    filter_upwards [ae_ne_top_of_obj hsb F1 u1 hLs.1.1 hs_obj, hbot] with ω h1 h2
    simp only [sandbox] at h1
    split_ifs at h1 with hle
    · exact le_antisymm (h2 ▸ hle) (bot_le' _)
    · exact absurd rfl h1

  have hφbot : ∀ᵐ ω ∂M.P, φ L.bot ω ≠ ⊤ := by
    filter_upwards [hℓf, hbot] with ω h1 h2; rwa [h2] at h1
  obtain ⟨hB0i, hB0le⟩ := bd_of_G (ρ := fun _ => L.bot) hφ.1 (isStopLevel_const S.G L.bot) hφbot
  have hp_obj : agentObj S F1 u1 φ (lstar S F1 u1 φ) ≠ ⊥ := by
    have h1 := hLp.1.2 _ hbF
    have h2 := agentObj_ne_bot_bd hφ F1 hu1W hbF hB0i hB0le
    exact fun h => h2 (le_bot_iff.1 (h ▸ h1))
  have hp_bot : ∀ᵐ ω ∂M.P, lstar S F1 u1 φ ω = L.bot := by
    filter_upwards [ae_ne_top_of_obj hφ F1 u1 hLp.1.1 hp_obj, hall] with ω h1 h2
    by_contra hne
    exact h1 (h2 _ (lt_of_le_of_ne (bot_le' _) (Ne.symm hne)))
  rw [hes, hep, payVal_eq M hLs.1.1 hvW, payVal_eq M hLp.1.1 hvW, J_congr_ae hs_bot,
    J_congr_ae hp_bot] at hlt
  exact lt_irrefl _ hlt

end U3

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ ¬ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hn, hd⟩
  exact RobustTechReg.U3.undom_infsub_G hinf hℓbar huniq hp0 hp1 hφ hn hd
