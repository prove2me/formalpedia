-- Prove2me | solution 1 for RobustTechReg.theorem3_cont_case_top_interval_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:49:02.150079+00:00
-- url     : https://prove2.me/submissions/2e0253d2-cb8f-4d16-aa00-7d02740cb872

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Theorems.hex_a0.hex_ea.Thm_RobustTechReg_debut_ae_measurableSet
import Theorems.hex_58.hex_1c.Thm_RobustTechReg_isRightContinuous_mathlib
import Theorems.hex_fa.hex_33.Thm_RobustTechReg_stopLevel_ae_modification
import Theorems.hex_ce.hex_81.Thm_RobustTechReg_reveal_rightCont
import Theorems.hex_f1.hex_f9.Thm_RobustTechReg_reveal_stop_decomp
import Theorems.hex_ee.hex_92.Thm_RobustTechReg_lt_mem_stopSigma
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_5f.hex_ae.Thm_RobustTechReg_pathwise_le_of_stopLevels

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

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma neg_le_two_of {y : EReal} {n : ℝ} (hn : 0 ≤ n) (h : ((-n : ℝ) : EReal) ≤ y) :
    -y ≤ ((2 * n : ℝ) : EReal) := by
  induction y using EReal.rec with
  | bot => exact absurd h (by simp)
  | top => simp
  | coe y =>
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at h
    linarith

theorem core_contra_gen {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {n δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hA' : ∀ ω ∈ A', ℓbar ω < s ω ∧ φ (s ω) ω ≤ (n : EReal) ∧ ((-n : ℝ) : EReal) ≤ φ (s ω) ω)
    (hlowA : ∀ᵐ ω ∂M.P, ω ∈ A' → ∀ l : L.Lvl, ((-n : ℝ) : EReal) ≤ φ l ω)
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

  set ps : Ω → ℝ := fun ω => (φ (s ω) ω).toReal
  set pt : Ω → ℝ := fun ω => (φ (τ ω) ω).toReal
  have hv' : ∀ ω ∈ A', φ (s ω) ω = ((ps ω : ℝ) : EReal) ∧ ps ω ≤ n ∧ -n ≤ ps ω := fun ω hω => by
    obtain ⟨_, h1, h2⟩ := hA' ω hω
    have hne1 : φ (s ω) ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
    have hne2 : φ (s ω) ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2
    have he : φ (s ω) ω = ((ps ω : ℝ) : EReal) := (EReal.coe_toReal hne1 hne2).symm
    refine ⟨he, ?_, ?_⟩
    · rw [he] at h1; exact EReal.coe_le_coe_iff.1 h1
    · rw [he] at h2; exact EReal.coe_le_coe_iff.1 h2
  have hpsm : Measurable[S.G topL] ps := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hs)
  have hptm : Measurable[S.G topL] pt := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hτ)
  set ps' : Ω → ℝ := A'.indicator ps
  have hps'm : Measurable[S.G topL] ps' := hpsm.indicator hA'G
  have hps'b : ∀ ω, |ps' ω| ≤ 2 * n := fun ω => by
    by_cases hω : ω ∈ A'
    · simp only [ps', indicator_of_mem hω]; obtain ⟨_, h1, h2⟩ := hv' ω hω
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

  obtain ⟨mg, hmg, hgap⟩ := bad_modulus (L := L) M.hv (ε := g1 / 2) (by positivity)
  set κ : ℝ := (2 * C0 + 6 * n + 8) / g1
  have hκ : 0 < κ := div_pos (by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith) hg1
  have hκg : κ * g1 = 2 * C0 + 6 * n + 8 := div_mul_cancel₀ _ hg1.ne'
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
  set F : Learning S := revealLG S hτ hCm
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hsF : IsStopLevel F.F s := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hs i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h

  obtain ⟨hL, hout⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓs := lstar S F u φ with hℓs
  have hℓF := hL.1.1
  obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, hminG⟩ := reveal_decompG S hτ hCm hℓF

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
    offC_null_gen hℓbar huniq hp0 hφ hninf hξm hind hs'G hs'eq hN hhalf hΨℓ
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
  set H : Set Ω := {ω | g1 / 2 ≤ M.v.good (σ ω) - M.v.good (τ ω)}
  have hHG : MeasurableSet[S.G topL] H := measurableSet_le measurable_const
    ((measurable_comp_lvl (measurable_stop_G hσG) hvW.1).sub
      (measurable_comp_lvl (measurable_stop_G hτ) hvW.1))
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
    filter_upwards [hon, hlowA] with ω hω hlo
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ]; rw [hω h]
      exact neg_le_two_of hn (hlo (hCA h) (σ ω))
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
        linarith [(hv' ω (hCA h)).2.1]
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
  have hαη' : η * α = κ := by rw [mul_comm]; exact hαη
  have hlow : ∀ ω, (κ / 2) * f1 ω - κ * C1 / 2 * f2 ω - (κ * (g1 / 2) + C0 + 3 * n) / 2 * f3 ω ≤
      A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω) ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · have hi0 : 0 ≤ f2 ω := by
        by_cases hH : ω ∈ A' ∩ H
        · simp only [f2, indicator_of_mem hH, Pi.one_apply, zero_le_one]
        · simp only [f2, indicator_of_notMem hH, le_refl]
      have hk1 : M.v.good (σ ω) - M.v.good (τ ω) ≤ g1 / 2 + C1 * f2 ω := by
        by_cases hH : ω ∈ H
        · simp only [f2, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩), Pi.one_apply, mul_one]
          have := hC1 (σ ω) (τ ω); linarith [hg1]
        · simp only [f2, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2), mul_zero,
            add_zero]
          simp only [H, mem_setOf_eq, not_le] at hH; linarith
      simp only [f1, f3, indicator_of_mem hA, hfun, hrvu, Pi.one_apply]
      exact agent_pt2 (M.θ_binary ω) hαη' hκ.le hηpos.le hη1 hn hC0n hC1pos.le hi0
        (by linarith [hg1]) hk1 (hC0 _ _)
    · simp only [f1, f2, f3, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hlowI : ∫ ω, ((κ / 2) * f1 ω - κ * C1 / 2 * f2 ω - (κ * (g1 / 2) + C0 + 3 * n) / 2 * f3 ω) ∂M.P =
      (κ / 2) * g1 - κ * C1 / 2 * M.P.real (A' ∩ H) - (κ * (g1 / 2) + C0 + 3 * n) / 2 * M.P.real A' := by
    have e1 := integral_sub ((hf1I.const_mul (κ / 2)).sub (hf2I.const_mul (κ * C1 / 2)))
      (hf3I.const_mul ((κ * (g1 / 2) + C0 + 3 * n) / 2))
    have e2 := integral_sub (hf1I.const_mul (κ / 2)) (hf2I.const_mul (κ * C1 / 2))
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
  have hkg : κ / 2 * g1 = C0 + 3 * n + 4 := by
    have : κ / 2 * g1 = κ * g1 / 2 := by ring
    rw [this, hκg]; ring
  have hkg2 : κ * (g1 / 2) = C0 + 3 * n + 4 := by
    have : κ * (g1 / 2) = κ * g1 / 2 := by ring
    rw [this, hκg]; ring
  have hc3 : (κ * (g1 / 2) + C0 + 3 * n) / 2 * M.P.real A' ≤ (κ * (g1 / 2) + C0 + 3 * n) / 2 :=
    mul_le_of_le_one_right (by rw [hkg2]; linarith) hPA
  have hPH : 1 ≤ κ * C1 * M.P.real (A' ∩ H) := by
    have : κ * C1 / 2 * M.P.real (A' ∩ H) = κ * C1 * M.P.real (A' ∩ H) / 2 := by ring
    rw [hkg2] at hc3 hag2
    linarith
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
      refine principal_pt2 (M.θ_binary ω) hηpos.le hC1pos.le (hC1 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl ⟨by simp only [f4, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩)],
          hgap (τ ω) (σ ω) (hσge ω) hH⟩
      · exact Or.inr ⟨by simp only [f4, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)],
          bad_le M.hv (hσge ω)⟩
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

theorem limit_G_gen {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hinf : ¬ L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ℓbar ω < s ω → φ (s ω) ω = ⊤ := by
  classical
  haveI := M.isProb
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

  have hprog := hφ.1.2.1
  have hlsc := hφ.1.1.2.1
  set c : ℕ → EReal := fun k => ((-((k : ℝ) + 1) : ℝ) : EReal) with hc
  have hdeb : ∀ k : ℕ, ∃ sk : Ω → L.Lvl, IsStopLevel S.G sk ∧ ∀ᵐ ω ∂M.P,
      (∀ l, (l, ω) ∈ {p : L.Lvl × Ω | φ p.1 p.2 ≤ c k} →
        (sk ω, ω) ∈ {p : L.Lvl × Ω | φ p.1 p.2 ≤ c k} ∧ sk ω ≤ l) := fun k =>
    debut_stop hinf S.G S.G_rc M.P _ (le_prog hprog (c k)) (le_closed hlsc (c k))
  choose sk hsk hskp using hdeb
  have hskm : ∀ k, Measurable[S.G topL] (fun ω => φ (sk k ω) ω) := fun k =>
    phi_stop_meas_G hφ.1.2.1 (hsk k)
  set A : ℕ → Set Ω := fun k => B ∩ {ω | φ (s ω) ω ≤ ((((k : ℝ) + 1 : ℝ)) : EReal)} ∩
    {ω | c k ≤ φ (s ω) ω} ∩ {ω | ¬ φ (sk k ω) ω ≤ c k} ∩
    {ω | q ω ≤ 1 - 1 / ((k : ℝ) + 1)}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    refine ((((measurableSet_lt hτG hsG).inter (hφs (measurableSet_singleton ⊤).compl)).inter
      (measurableSet_le hφs measurable_const)).inter (measurableSet_le measurable_const hφs)).inter
      ((measurableSet_le (hskm k) measurable_const).compl) |>.inter
      (measurableSet_le hqm measurable_const)
  have hnb := noBot_path hinf hprog hlsc hninf
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ k, ω ∈ A k := by
    filter_upwards [hnb, hq1] with ω hl hq hB
    obtain ⟨hlt, hst⟩ := hB
    obtain ⟨k0, hk0⟩ := lsc_bdd_below (hlsc ω) hl
    have hsb : φ (s ω) ω ≠ ⊥ := hl (s ω)
    set a := (φ (s ω) ω).toReal
    have hae : φ (s ω) ω = (a : EReal) := (EReal.coe_toReal hst hsb).symm
    obtain ⟨k, hk⟩ := exists_nat_ge (|a| + (k0 : ℝ) + 1 / (1 - q ω))
    have h1q : 0 < 1 - q ω := by linarith
    have hdq : 0 ≤ 1 / (1 - q ω) := by positivity
    have ha := le_abs_self a
    have hk0' : (k0 : ℝ) ≤ k := by linarith [abs_nonneg a]
    have hlow : ∀ l, c k < φ l ω := fun l => by
      refine lt_of_le_of_lt ?_ (hk0 l)
      simp only [c, EReal.coe_le_coe_iff]; linarith
    refine ⟨k, ⟨⟨⟨⟨⟨hlt, hst⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · show φ (s ω) ω ≤ ((((k : ℝ) + 1 : ℝ)) : EReal)
      rw [hae, EReal.coe_le_coe_iff]; linarith [abs_nonneg a]
    · exact (hlow (s ω)).le
    · exact not_le.2 (hlow (sk k ω))
    · show q ω ≤ 1 - 1 / ((k : ℝ) + 1)
      have hk1 : 1 / (1 - q ω) ≤ k := by linarith [abs_nonneg a, (Nat.cast_nonneg k0 : (0:ℝ) ≤ k0)]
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
  refine core_contra_gen hℓbar huniq hp0 hφ hninf hs hτI hτf (hAG k) hk (n := (k : ℝ) + 1)
    (δ := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity) ?_ ?_ ?_
  · intro ω hω
    obtain ⟨⟨⟨⟨⟨hlt, _⟩, h1⟩, h2⟩, _⟩, _⟩ := hω
    exact ⟨hlt, h1, h2⟩
  · filter_upwards [hskp k] with ω hω hA l
    by_contra hcon
    have hle : φ l ω ≤ c k := (not_le.1 hcon).le
    exact hA.1.2 (hω l hle).1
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

end Aux

open Aux in
theorem corollary1_stop_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (s : Ω → L.Lvl) (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ℓbar ω < s ω → φ (s ω) ω = ⊤ :=
  limit_G_gen hℓbar huniq hp0 hp1 hinf hφ hninf hs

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

lemma J_le_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) : J M M.v t ≤ J M M.v ℓbar := by
  have hvW := contW_of_principal L M.hv
  have h := hℓbar.1.2 t ht
  rwa [payVal_eq M ht hvW, payVal_eq M hℓbar.1.1 hvW] at h

lemma eq_bar_of_opt {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {t : Ω → L.Lvl} (ht : IsStopLevel S.G t)
    (hJ : J M M.v ℓbar ≤ J M M.v t) : t =ᵐ[M.P] ℓbar := by
  have hvW := contW_of_principal L M.hv
  refine huniq t ℓbar ⟨ht, fun ℓ' hℓ' => ?_⟩ hℓbar.1
  rw [payVal_eq M hℓ' hvW, payVal_eq M ht hvW]
  exact (J_le_bar hℓbar hℓ').trans hJ

lemma isMin_or_cover (hfin : L.carrier.Finite) (l : L.Lvl) :
    IsMin l ∨ ∃ j < l, Set.Ioo j l = ∅ := by
  haveI : Finite L.Lvl := hfin.to_subtype
  by_cases h : IsMin l
  · exact Or.inl h
  · right
    rw [not_isMin_iff] at h
    obtain ⟨j, hj, hmax⟩ := (Set.toFinite {x : L.Lvl | x < l}).exists_maximal h
    refine ⟨j, hj, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
    exact absurd (hmax hx.2 hx.1.le) (not_le.2 hx.1)

lemma lt_linf (hfin : L.carrier.Finite) {ℓs : ℕ → Ω → L.Lvl} {x : L.Lvl} {ω : Ω}
    (h : ∀ m, x < ℓs m ω) : x < linf ℓs ω := by
  rcases isMax_or_cover hfin x with hx | ⟨j, hj, hIoo⟩
  · exact absurd (hx (h 0).le) (not_le.2 (h 0))
  · have hjle : ∀ m, j ≤ ℓs m ω := fun m => by
      by_contra hc
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) (ℓs m ω) ⟨h m, not_le.1 hc⟩
    refine lt_of_lt_of_le hj ?_
    rw [lvl_le_iff, linf_val]
    exact le_ciInf fun m => (lvl_le_iff _ _).1 (hjle m)

lemma lsup_lt (hfin : L.carrier.Finite) {ℓs : ℕ → Ω → L.Lvl} {x : L.Lvl} {ω : Ω}
    (h : ∀ m, ℓs m ω < x) : lsup ℓs ω < x := by
  rcases isMin_or_cover hfin x with hx | ⟨j, hj, hIoo⟩
  · exact absurd (hx (h 0).le) (not_le.2 (h 0))
  · have hjle : ∀ m, ℓs m ω ≤ j := fun m => by
      by_contra hc
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) (ℓs m ω) ⟨not_le.1 hc, h m⟩
    refine lt_of_le_of_lt ?_ hj
    rw [lvl_le_iff, lsup_val]
    exact ciSup_le fun m => (lvl_le_iff _ _).1 (hjle m)

noncomputable def rmin (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => min (rmin ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmin_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmin ℓs m (n + 1) ω = min (rmin ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmin_anti (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Antitone fun n => rmin ℓs m n ω :=
  antitone_nat_of_succ_le fun n => by rw [rmin_succ]; exact min_le_left _ _

lemma rmin_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → rmin ℓs m n ω ≤ ℓs (m + k) ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmin_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (min_le_left _ _) (ih k (Nat.lt_succ_iff.mp h))
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact min_le_right _ _

lemma le_rmin (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → x ≤ ℓs (m + k) ω) → x ≤ rmin ℓs m n ω := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmin_succ]
    exact le_min (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmin_stop {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, IsStopLevel F (ℓs n))
    (m : ℕ) : ∀ n, IsStopLevel F (rmin ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact isStopLevel_min ih (h _)

lemma rmax_stop {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, IsStopLevel F (ℓs n))
    (m : ℕ) : ∀ n, IsStopLevel F (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact isStopLevel_max ih (h _)

lemma half_lim : Tendsto (fun m : ℕ => (2 : ℝ) * (1/2:ℝ)^m) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul 2
  simpa using this

lemma near_opt_above {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {a : ℕ → Ω → L.Lvl}
    (ha : ∀ n, IsStopLevel S.G (a n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (a n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → a n ω ≤ ℓbar ω := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set V := J M M.v ℓbar
  have hle : ∀ t, IsStopLevel S.G t → J M M.v t ≤ V := fun t ht => J_le_bar hℓbar ht
  have hmax : ∀ x y, IsStopLevel S.G x → IsStopLevel S.G y →
      J M M.v x + J M M.v y - V ≤ J M M.v (fun ω => max (x ω) (y ω)) := by
    intro x y hx hy
    have h1 := J_max_min M hvW (measurable_stop hx) (measurable_stop hy)
    have h2 := hle _ (isStopLevel_min hx hy)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M M.v (rmax a m n) := by
    intro m n
    induction n with
    | zero =>
      have := hJ m
      show _ ≤ J M M.v (a m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_stop ha m n) (ha (m + n + 1))
      have h2 := hJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M M.v (fun ω => max (rmax a m n ω) (a (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax a m) with hσ
  have hσG : ∀ m, IsStopLevel S.G (σ m) := fun m => isStopLevel_lsup (rmax_stop ha m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M M.v (σ m) := by
    intro m
    have ht := J_tendsto M hvW (fun n => measurable_stop (rmax_stop ha m n))
      (tendsto_lsup_of_monotone (rmax_mono a m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax a (m+1)) ω ≤ lsup (rmax a m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le a (m+1) ω (lsup (rmax a m) ω) n fun k _ => ?_)
    have h1 := le_rmax a m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  set t := linf σ
  have htG : IsStopLevel S.G t := isStopLevel_linf S.G_rc hσG
  have htJ : V ≤ J M M.v t := by
    have ht := J_tendsto M hvW (fun m => measurable_stop (hσG m)) (tendsto_linf_of_antitone hσanti)
    have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.sub half_lim
    exact le_of_tendsto_of_tendsto' hlim ht hσJ
  have heq := eq_bar_of_opt hℓbar huniq htG htJ
  filter_upwards [heq] with ω hω
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, ℓbar ω < σ m ω := fun m => by
    obtain ⟨n, hmn, hlt⟩ := hcon m
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact lt_of_lt_of_le hlt ((le_rmax a m ω k k le_rfl).trans (le_lsup _ k ω))
  have h2 := lt_linf hfin hall
  change ℓbar ω < t ω at h2
  rw [hω] at h2
  exact lt_irrefl _ h2

lemma near_opt_below {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {b : ℕ → Ω → L.Lvl}
    (hb : ∀ n, IsStopLevel S.G (b n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (b n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → ℓbar ω ≤ b n ω := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set V := J M M.v ℓbar
  have hle : ∀ t, IsStopLevel S.G t → J M M.v t ≤ V := fun t ht => J_le_bar hℓbar ht
  have hmin : ∀ x y, IsStopLevel S.G x → IsStopLevel S.G y →
      J M M.v x + J M M.v y - V ≤ J M M.v (fun ω => min (x ω) (y ω)) := by
    intro x y hx hy
    have h1 := J_max_min M hvW (measurable_stop hx) (measurable_stop hy)
    have h2 := hle _ (isStopLevel_max hx hy)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M M.v (rmin b m n) := by
    intro m n
    induction n with
    | zero =>
      have := hJ m
      show _ ≤ J M M.v (b m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmin _ _ (rmin_stop hb m n) (hb (m + n + 1))
      have h2 := hJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M M.v (fun ω => min (rmin b m n ω) (b (m + n + 1) ω))
      rw [e]; linarith
  set τ : ℕ → Ω → L.Lvl := fun m => linf (rmin b m) with hτ
  have hτG : ∀ m, IsStopLevel S.G (τ m) := fun m => isStopLevel_linf S.G_rc (rmin_stop hb m)
  have hτJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M M.v (τ m) := by
    intro m
    have ht := J_tendsto M hvW (fun n => measurable_stop (rmin_stop hb m n))
      (tendsto_linf_of_antitone (rmin_anti b m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hτmono : ∀ ω, Monotone fun m => τ m ω := by
    intro ω
    refine monotone_nat_of_le_succ fun m => ?_
    show linf (rmin b m) ω ≤ linf (rmin b (m+1)) ω
    rw [lvl_le_iff, linf_val, linf_val]
    refine le_ciInf fun n => ?_
    refine (lvl_le_iff _ _).1 (le_rmin b (m+1) ω (linf (rmin b m) ω) n fun k _ => ?_)
    have h1 := rmin_le b m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans (linf_le _ (k+1) ω) h1
  set t := lsup τ
  have htG : IsStopLevel S.G t := isStopLevel_lsup hτG
  have htJ : V ≤ J M M.v t := by
    have ht := J_tendsto M hvW (fun m => measurable_stop (hτG m)) (tendsto_lsup_of_monotone hτmono)
    have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.sub half_lim
    exact le_of_tendsto_of_tendsto' hlim ht hτJ
  have heq := eq_bar_of_opt hℓbar huniq htG htJ
  filter_upwards [heq] with ω hω
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, τ m ω < ℓbar ω := fun m => by
    obtain ⟨n, hmn, hlt⟩ := hcon m
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact lt_of_le_of_lt ((linf_le _ k ω).trans (rmin_le b m ω k k le_rfl)) hlt
  have h2 := lsup_lt hfin hall
  change t ω < ℓbar ω at h2
  rw [hω] at h2
  exact lt_irrefl _ h2

lemma near_opt {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {s : ℕ → Ω → L.Lvl}
    (hs : ∀ n, IsStopLevel S.G (s n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (s n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → s n ω = ℓbar ω := by
  have hvW := contW_of_principal L M.hv
  have hbarG := hℓbar.1.1
  have hJa : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (fun ω => max (s n ω) (ℓbar ω)) := by
    intro n
    have h1 := J_max_min M hvW (measurable_stop (hs n)) (measurable_stop hbarG)
    have h2 := J_le_bar hℓbar (isStopLevel_min (hs n) hbarG)
    linarith [hJ n]
  have hJb : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (fun ω => min (s n ω) (ℓbar ω)) := by
    intro n
    have h1 := J_max_min M hvW (measurable_stop (hs n)) (measurable_stop hbarG)
    have h2 := J_le_bar hℓbar (isStopLevel_max (hs n) hbarG)
    linarith [hJ n]
  have hA := near_opt_above hℓbar huniq hfin (fun n => isStopLevel_max (hs n) hbarG) hJa
  have hB := near_opt_below hℓbar huniq hfin (fun n => isStopLevel_min (hs n) hbarG) hJb
  filter_upwards [hA, hB] with ω ⟨m1, h1⟩ ⟨m2, h2⟩
  refine ⟨max m1 m2, fun n hn => le_antisymm ?_ ?_⟩
  · exact (le_max_left _ _).trans (h1 n ((le_max_left _ _).trans hn))
  · exact (h2 n ((le_max_right _ _).trans hn)).trans (min_le_left _ _)

theorem envelope {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {B : Set Ω} (hB : MeasurableSet B)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ η0 > 0, ∀ η, 0 < η → η < η0 → ∀ s, IsStopLevel S.G s →
      J M M.v s - η * ∫ ω, B.indicator (fun ω => M.v.good (s ω)) ω ∂M.P ≤
        J M M.v ℓbar - η * ∫ ω, B.indicator (fun ω => M.v.good (ℓbar ω)) ω ∂M.P + γ * η := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  obtain ⟨Cg, hCg⟩ := exists_bound _ hvW.1
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg ⟨L.top, top_mem L⟩)
  set K : (Ω → L.Lvl) → ℝ := fun s => ∫ ω, B.indicator (fun ω => M.v.good (s ω)) ω ∂M.P with hKdef
  have hbd : ∀ (s : Ω → L.Lvl) ω, |B.indicator (fun ω => M.v.good (s ω)) ω| ≤ Cg := by
    intro s ω
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h]; exact hCg _
    · rw [indicator_of_notMem h, abs_zero]; exact hCg0
  have hKb : ∀ s, |K s| ≤ Cg := by
    intro s
    calc |K s| ≤ ∫ ω, |B.indicator (fun ω => M.v.good (s ω)) ω| ∂M.P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, Cg ∂M.P := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun ω => hbd s ω)
      _ = Cg := by simp
  by_contra hcon
  push Not at hcon
  have hpick : ∀ n : ℕ, ∃ η, 0 < η ∧ η < (1/2:ℝ)^n / (2 * Cg + 1) ∧ ∃ s, IsStopLevel S.G s ∧
      J M M.v ℓbar - η * K ℓbar + γ * η < J M M.v s - η * K s := fun n =>
    hcon _ (by positivity)
  choose η hη0 hηlt s hs hgt using hpick
  have hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (s n) := by
    intro n
    have k1 := hKb (s n); have k2 := hKb ℓbar
    rw [abs_le] at k1 k2
    have h1 : η n * (K ℓbar - K (s n)) ≤ η n * (2 * Cg) :=
      mul_le_mul_of_nonneg_left (by linarith) (hη0 n).le
    have h2 : η n * (2 * Cg) ≤ (1/2:ℝ)^n := by
      have := hηlt n
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith [hη0 n]
    have h3 := mul_pos hγ (hη0 n)
    have := hgt n
    nlinarith
  have hK : ∀ n, γ ≤ K ℓbar - K (s n) := by
    intro n
    by_contra hc
    push Not at hc
    have h1 : η n * (K ℓbar - K (s n)) ≤ η n * γ := mul_le_mul_of_nonneg_left hc.le (hη0 n).le
    have h2 := J_le_bar hℓbar (hs n)
    have := hgt n
    nlinarith
  have hev := near_opt hℓbar huniq hfin hs hJ
  have hKt : Tendsto (fun n => K (s n)) atTop (𝓝 (K ℓbar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Cg)
      (fun n => ((measurable_comp_lvl (measurable_stop (hs n)) hvW.1).indicator hB).aestronglyMeasurable)
      (integrable_const Cg) (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd _ ω) ?_
    filter_upwards [hev] with ω ⟨m, hm⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
    simp only [Set.indicator_apply, hm n hn]
  have hlim := (tendsto_const_nhds (x := K ℓbar)).sub hKt
  rw [sub_self] at hlim
  have := ge_of_tendsto' hlim hK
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

lemma good_gap (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a < b → m ≤ v.good b - v.good a := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set T : Finset (L.Lvl × L.Lvl) := Finset.univ.filter (fun p => p.1 < p.2)
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun p => v.good p.2 - v.good p.1) hT
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨v.good p.2 - v.good p.1, sub_pos.2 (good_lt hv hp'), fun a b hab => hmin (a, b) ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩ hT⟩

open Classical in

lemma ge_of_lstar2 {S : Setting M L} {F : Learning S} {u : StatePayoff} (hu : ContW L u)
    (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} {τ0 τ1 ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ)
    (hτ0F : IsStopLevel F.F τ0) (hτ1F : IsStopLevel F.F τ1) (h01 : ∀ ω, τ0 ω ≤ τ1 ω)
    (hmeas : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω))
    (hτI : Integrable (fun ω => (φ (τ1 ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ ∧ φ (τ1 ω) ω ≠ ⊥)
    (hopt : ∀ B : Set Ω, B = {ω | ℓ ω < τ0 ω} →
      ((J M u (fun ω => if ω ∈ B then ℓ ω else τ1 ω) : ℝ) : EReal) +
        eExp M.P (fun ω => -φ ((fun ω => if ω ∈ B then ℓ ω else τ1 ω) ω) ω) ≤
      ((J M u τ1 : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ1 ω) ω)) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ ℓ ω := by
  classical
  haveI := M.isProb
  have hℓF := hℓ.1.1
  have hℓm := measurable_stop hℓF
  have hτm := measurable_stop hτ1F
  set B : Set Ω := {ω | ℓ ω < τ0 ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt hℓm (measurable_stop hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ1 ω else ℓ ω
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ ω else τ1 ω
  have h1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece hℓF hτ1F (lt_mem_stopSigma hfin hℓF hτ0F)
      (fun ω hω => (le_of_lt hω).trans (h01 ω))
  have h'm : Measurable ℓ' := Measurable.ite hBm hℓm hτm
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hτc : ∀ᵐ ω ∂M.P, Φ τ1 ω = ((-(φ (τ1 ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h
    simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  set a : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  set b : ℝ := ∫ ω, Bᶜ.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  have ha : eExp M.P (B.indicator (Φ τ1)) = (a : EReal) := eExp_indicator_coe M.P hτI.neg hτc hBm
  have hb : eExp M.P (Bᶜ.indicator (Φ τ1)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hBm.compl
  have e1 : B.indicator (Φ ℓ') = B.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ', if_pos h]
    · simp only [indicator_of_notMem h]
  have e2 : Bᶜ.indicator (Φ ℓ') = Bᶜ.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ', if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  have e3 : B.indicator (Φ ℓ1) = B.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ1, if_pos h]
    · simp only [indicator_of_notMem h]
  have e4 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ1, if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  set x := eExp M.P (B.indicator (Φ ℓ))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓ))
  have s' : eExp M.P (Φ ℓ') = x + (b : EReal) := by rw [eExp_split M.P _ hBm, e1, e2, hb]
  have sτ : eExp M.P (Φ τ1) = (a : EReal) + (b : EReal) := by rw [eExp_split M.P _ hBm, ha, hb]
  have s1 : eExp M.P (Φ ℓ1) = (a : EReal) + y := by rw [eExp_split M.P _ hBm, e3, e4, ha]
  have sℓ : eExp M.P (Φ ℓ) = x + y := eExp_split M.P _ hBm
  have hJ : J M u ℓ + J M u τ1 = J M u ℓ1 + J M u ℓ' := by
    unfold J
    rw [← integral_add (integrable_rv M hu hℓm) (integrable_rv M hu hτm),
      ← integral_add (integrable_rv M hu (measurable_stop h1F)) (integrable_rv M hu h'm)]
    congr 1; funext ω
    by_cases h : ω ∈ B
    · simp only [rv, ℓ1, ℓ', if_pos h]; try ring
    · simp only [rv, ℓ1, ℓ', if_neg h]; try ring
  have hopt' := hopt B rfl
  change ((J M u ℓ' : ℝ) : EReal) + eExp M.P (Φ ℓ') ≤ ((J M u τ1 : ℝ) : EReal) + eExp M.P (Φ τ1)
    at hopt'
  rw [s', sτ, ← add_assoc, ← add_assoc, ereal_add_coe_le_iff] at hopt'
  have hbetter : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F hu hℓF (hmeas _ hℓF), agentObj_eq F hu h1F (hmeas _ h1F)]
    change ((J M u ℓ : ℝ) : EReal) + eExp M.P (Φ ℓ) ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [sℓ, s1, ← add_assoc, ← add_assoc]
    refine add_le_add_left ?_ y
    have := add_le_add_right hopt' (((J M u ℓ - J M u ℓ' : ℝ)) : EReal)
    rw [← add_assoc, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add] at this
    have e5 : J M u ℓ - J M u ℓ' + J M u ℓ' = J M u ℓ := by ring
    have e6 : J M u ℓ - J M u ℓ' + J M u τ1 = J M u ℓ1 := by linarith
    rwa [e5, e6] at this
  have hopt1 : IsOpt S F u φ ℓ1 := ⟨h1F, fun ℓ'' hℓ'' => (hℓ.1.2 ℓ'' hℓ'').trans hbetter⟩
  filter_upwards [hℓ.2 ℓ1 hopt1] with ω hω
  by_cases h : ω ∈ B
  · have : ℓ1 ω = τ1 ω := if_pos h
    exact (h01 ω).trans (this ▸ hω)
  · exact not_lt.1 h

lemma neg_le_coe_neg_toReal {x : EReal} (hx : x ≠ ⊥) : -x ≤ ((-x.toReal : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top => simp
  | coe x => simp

open Classical in

theorem option_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ)
    (hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {ℓ0 : Ω → L.Lvl} (hℓ0 : IsStopLevel S.G ℓ0) (h0b : ∀ ω, ℓ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {n d : ℝ} (hn : 0 ≤ n) (hd : 0 < d)
    (hA' : ∀ ω ∈ A', ℓ0 ω < ℓbar ω ∧ φ (ℓ0 ω) ω = (((φ (ℓ0 ω) ω).toReal : ℝ) : EReal) ∧
      (φ (ℓ0 ω) ω).toReal ≤ n ∧ (φ (ℓ0 ω) ω).toReal + d ≤ (φ (ℓbar ω) ω).toReal ∧
      φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ∀ l : L.Lvl, ((-n : ℝ) : EReal) ≤ φ l ω) :
    False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hθMg := θ_meas_Mg S
  have hGMg : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t →
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] t :=
    fun ht => (measurable_stop_G ht).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

  set A1 : Set Ω := A' ∩ {ω | M.θ ω = 1}
  have hA1Mg : MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] A1 :=
    (set_Mg S hA'G).inter (hθMg (measurableSet_singleton 1))
  have hA1m : MeasurableSet A1 := hMg _ hA1Mg
  have hA1pos : 0 < M.P.real A1 := by
    have := pos_good (S := S) hp0 (Gtop_le_top' S _ hA'G) hA'pos
    rw [measureReal_def]; exact ENNReal.toReal_pos this (measure_ne_top _ _)

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m1, hm1, hgap⟩ := good_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hug : ∀ l, u.good l = ε * M.v.good l := fun _ => rfl
  set c0 : ℝ := d / (2 * (d + 2 * n))
  have hc0 : 0 < c0 := by positivity
  set γ : ℝ := m1 * c0 * M.P.real A1 / 2
  have hγ : 0 < γ := by positivity
  obtain ⟨η0, hη0, henv⟩ := envelope hℓbar huniq hfin hA1m hγ
  set η : ℝ := min (η0 / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηlt : η < η0 := (min_le_left _ _).trans_lt (by linarith)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)

  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  set C : Set Ω := A1 ∩ {ω | ξ ω < η} with hCdef
  have hCm : MeasurableSet C := hA1m.inter (hξm measurableSet_Iio)
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 1 := fun ω h => h.1.2
  have hKC : ∀ t : Ω → L.Lvl,
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] t →
      ∫ ω, C.indicator (fun ω => M.v.good (t ω)) ω ∂M.P =
        η * ∫ ω, A1.indicator (fun ω => M.v.good (t ω)) ω ∂M.P := by
    intro t ht
    have hm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G]
        (A1.indicator (fun ω => M.v.good (t ω))) := (measurable_comp_lvl ht hvW.1).indicator hA1Mg
    have e : C.indicator (fun ω => M.v.good (t ω)) =
        fun ω => A1.indicator (fun ω => M.v.good (t ω)) ω * {ω | ξ ω < η}.indicator 1 ω := by
      funext ω
      by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ {ω | ξ ω < η} <;>
        simp [Set.indicator_apply, h1, h2, hCdef]
    rw [e, integral_mul_xi S hξm hind hm η, realMeas_xi M hξm hmap hηpos.le hη1]; ring
  have hPC : M.P.real C = η * M.P.real A1 := by
    have hm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G]
        (A1.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA1Mg
    have e : C.indicator (fun _ => (1 : ℝ)) =
        fun ω => A1.indicator (fun _ => (1 : ℝ)) ω * {ω | ξ ω < η}.indicator 1 ω := by
      funext ω
      by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ {ω | ξ ω < η} <;>
        simp [Set.indicator_apply, h1, h2, hCdef]
    have h1 := integral_mul_xi S hξm hind hm η
    rw [← e, realMeas_xi M hξm hmap hηpos.le hη1, integral_indicator_const _ hCm,
      integral_indicator_const _ hA1m] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1]; ring

  set F : Learning S := revealL S hfin hℓ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  obtain ⟨hL, hout⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓs := lstar S F u φ with hℓs
  have hℓF := hL.1.1
  have hℓm := measurable_stop hℓF
  obtain ⟨⟨s', hs'G, hs'eq⟩, -, hminG⟩ := reveal_decomp S hfin hℓ0 hCm hℓF

  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1

  have hge : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓs ω := by
    refine ge_of_lstar2 huW hfin hL (hFG hℓ0) (hFG hbarG) h0b hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓs ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hℓ0).compl)
        (fun ω _ => (min_le_right _ _).trans (h0b ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h : ℓs ω < ℓ0 ω
      · have hmm : min (ℓs ω) (ℓ0 ω) = ℓs ω := min_eq_left h.le
        simp [h, hmm]
      · have hmm : min (ℓs ω) (ℓ0 ω) = ℓ0 ω := min_eq_right (not_lt.1 h)
        simp [h, hmm]
    exact hGopt _ hstop

  have hle : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2 F u hu

  set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then min (ℓ0 ω) (ℓs ω) else ℓs ω
  have hP1F : IsStopLevel F.F P1 := by
    refine isStopLevel_iff.2 fun l => ?_
    have e : {ω | P1 ω ≤ l} = {ω | ℓs ω ≤ l} ∪ (C ∩ {ω | ℓ0 ω ≤ l}) := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, P1]
      by_cases h : ω ∈ C
      · rw [if_pos h, min_le_iff]; tauto
      · rw [if_neg h]; tauto
    rw [e]; exact (measurableSet_stop_le hℓF l).union (reveal_C S (τ := ℓ0) C l)
  have hP1m := measurable_stop hP1F
  have hopt := hL.1.2 P1 hP1F
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓF (hmeasF _ hℓF)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
  set p0 : Ω → ℝ := fun ω => (φ (ℓ0 ω) ω).toReal
  set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
  have hp0m : Measurable p0 :=
    measurable_ereal_toReal.comp (phi_stop_measurable hφ.1.2.1 (noInfo S) hℓ0)
  have hp0b : ∀ ω ∈ A', |p0 ω| ≤ n := by
    intro ω hω
    obtain ⟨_, he, h1, _, _, hl⟩ := hA' ω hω
    have h2 := hl (ℓ0 ω)
    rw [he, EReal.coe_le_coe_iff] at h2
    rw [abs_le]; exact ⟨h2, h1⟩
  have hp0I : Integrable (C.indicator (fun ω => -p0 ω)) M.P := by
    refine Integrable.of_bound (hp0m.neg.indicator hCm).aestronglyMeasurable n
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, abs_neg]; exact hp0b ω (hCA ω h)
    · rw [indicator_of_notMem h, abs_zero]; exact hn

  have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
    funext ω; by_cases h : ω ∈ Cᶜ
    · simp only [indicator_of_mem h, Φ, P1, if_neg (show ω ∉ C from h)]
    · simp only [indicator_of_notMem h]
  set y := eExp M.P (Cᶜ.indicator (Φ ℓs))
  have hs'I : Integrable (fun ω => (φ (s' ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨s', hs'G⟩)
  set yr : ℝ := ∫ ω, Cᶜ.indicator (fun ω => -(φ (s' ω) ω).toReal) ω ∂M.P
  have hytop : y ≤ (yr : EReal) := by
    refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_indicator_coe M.P
      (f := fun ω => -(φ (s' ω) ω).toReal) hs'I.neg
      (X := fun ω => ((-(φ (s' ω) ω).toReal : ℝ) : EReal)) (ae_of_all _ fun _ => rfl) hCm.compl))
    filter_upwards [hninf s' hs'G] with ω hω
    by_cases h : ω ∈ Cᶜ
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ]; rw [← hs'eq ω h]
      exact neg_le_coe_neg_toReal hω
    · rw [indicator_of_notMem h, indicator_of_notMem h]

  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(pb ω) : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hobjbar : agentObj S F u φ ℓbar ≠ ⊥ := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have hybot : y ≠ ⊥ := by
    intro hy
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [agentObj_eq F huW hℓF (hmeasF _ hℓF), eExp_split M.P (Φ ℓs) hCm] at h1
    change _ ≤ ((J M u ℓs : ℝ) : EReal) + (eExp M.P (C.indicator (Φ ℓs)) + y) at h1
    rw [hy, EReal.add_bot, EReal.add_bot] at h1
    exact hobjbar (le_bot_iff.1 h1)
  have hyc : y = ((y.toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hytop) hybot).symm

  set x1 : ℝ := ∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P
  have hx1 : eExp M.P (C.indicator (Φ P1)) = (x1 : EReal) := by
    refine eExp_eq_coe_of_ae M.P hp0I ?_
    filter_upwards [hge] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, P1, if_pos h, min_eq_left hω]
      rw [(hA' ω (hCA ω h)).2.1, EReal.coe_neg]
    · rw [indicator_of_notMem h, indicator_of_notMem h, EReal.coe_zero]
  set E : Set Ω := {ω | ℓbar ω ≤ ℓs ω}
  have hEm : MeasurableSet E := measurableSet_le (measurable_stop hbarG) hℓm
  set hh : Ω → ℝ := fun ω => E.indicator (fun ω => -(pb ω)) ω + Eᶜ.indicator (fun _ => n) ω
  have hhI : Integrable hh M.P :=
    (hτI.neg.indicator hEm).add ((integrable_const n).indicator hEm.compl)
  set x2 : ℝ := ∫ ω, C.indicator hh ω ∂M.P
  have hx2 : eExp M.P (C.indicator (Φ ℓs)) ≤ (x2 : EReal) := by
    rw [← eExp_indicator_coe M.P hhI (X := fun ω => ((hh ω : ℝ) : EReal)) (ae_of_all _ fun _ => rfl) hCm]
    refine eExp_mono_ae M.P ?_
    filter_upwards [hle] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, hh]
      by_cases hE : ω ∈ E
      · have heq : ℓs ω = ℓbar ω := le_antisymm hω hE
        rw [indicator_of_mem hE, indicator_of_notMem (show ω ∉ Eᶜ from fun h' => h' hE), add_zero,
          heq, (hA' ω (hCA ω h)).2.2.2.2.1, EReal.coe_neg]
      · rw [indicator_of_notMem hE, indicator_of_mem (show ω ∈ Eᶜ from hE), zero_add]
        have h2 := (hA' ω (hCA ω h)).2.2.2.2.2 (ℓs ω)
        rw [EReal.coe_neg] at h2
        exact EReal.neg_le.2 h2
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((x1 : EReal) + y) ≤
      ((J M u ℓs : ℝ) : EReal) + ((x2 : EReal) + y) :=
    hopt.trans (add_le_add le_rfl (add_le_add hx2 le_rfl))
  rw [hyc, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJu := J_diff_C M huW hP1m hℓm (ℓ1' := ℓ0) (ℓ2' := ℓs) (C := C)
    (ae_of_all _ fun ω hc => by simp only [P1, if_neg hc])
    (by filter_upwards [hge] with ω hω hc; simp only [P1, if_pos hc, min_eq_left hω])
    (ae_of_all _ fun _ _ => rfl)

  set Xm : ℝ := M.P.real (C ∩ Eᶜ)
  have hCE : MeasurableSet (C ∩ Eᶜ) := hCm.inter hEm.compl
  have hstar : d / 2 * M.P.real C - (d + 2 * n) * Xm ≤ 0 := by
    have hI1 : Integrable (C.indicator (fun ω => rv M u ℓ0 ω - rv M u ℓs ω)) M.P :=
      ((integrable_rv M huW (measurable_stop hℓ0)).sub (integrable_rv M huW hℓm)).indicator hCm
    have hI2 : Integrable (C.indicator hh) M.P := hhI.indicator hCm
    have hlo : ∀ᵐ ω ∂M.P, d / 2 * C.indicator (fun _ => (1:ℝ)) ω -
        (d + 2 * n) * (C ∩ Eᶜ).indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u ℓ0 ω - rv M u ℓs ω) ω + C.indicator (fun ω => -p0 ω) ω -
          C.indicator hh ω := by
      filter_upwards [hle] with ω hω
      by_cases h : ω ∈ C
      · have hθ := hCθ ω h
        obtain ⟨_, _, h1, h2, _, _⟩ := hA' ω (hCA ω h)
        simp only [indicator_of_mem h, rv, StatePayoff.ind, hθ, hug, hh]
        by_cases hE : ω ∈ E
        · rw [indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h'.2 hE), indicator_of_mem hE,
            indicator_of_notMem (show ω ∉ Eᶜ from fun h' => h' hE)]
          have k := mul_le_mul_of_nonneg_left (hC1 (ℓs ω) (ℓ0 ω)) hεpos.le
          have heq : ℓs ω = ℓbar ω := le_antisymm hω hE
          rw [heq] at k ⊢
          simp only [pb, p0] at h2 ⊢
          linarith
        · rw [indicator_of_mem (show ω ∈ C ∩ Eᶜ from ⟨h, hE⟩), indicator_of_notMem hE,
            indicator_of_mem (show ω ∈ Eᶜ from hE)]
          have k := mul_le_mul_of_nonneg_left (hC1 (ℓs ω) (ℓ0 ω)) hεpos.le
          simp only [p0] at h1 ⊢
          linarith
      · simp only [indicator_of_notMem h,
          indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h h'.1)]
        norm_num
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hc2 : Integrable ((C ∩ Eᶜ).indicator (fun _ => (1:ℝ))) M.P :=
      (integrable_const _).indicator hCE
    have hint := integral_mono_ae ((hc1.const_mul (d / 2)).sub (hc2.const_mul (d + 2 * n)))
      ((hI1.add hp0I).sub hI2) hlo
    have e1 := integral_sub (hc1.const_mul (d / 2)) (hc2.const_mul (d + 2 * n))
    have e2 := integral_sub (hI1.add hp0I) hI2
    have e3 := integral_add hI1 hp0I
    simp only [Pi.sub_apply, Pi.add_apply] at hint e1 e2 e3
    rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_indicator_const _ hCm,
      integral_indicator_const _ hCE, ← hJu] at hint
    simp only [smul_eq_mul, mul_one] at hint
    linarith

  have hpv := payVal_le_outcome_of_solvesD hℓbar hφ F hu
  rw [hout, payVal_eq M hbarG hvW, payVal_eq M hℓF hvW] at hpv
  have hs'm := measurable_stop hs'G
  have hbm := measurable_stop hbarG
  have hrvC : ∀ (t : Ω → L.Lvl), C.indicator (rv M M.v t) = C.indicator (fun ω => M.v.good (t ω)) := by
    intro t; funext ω
    by_cases h : ω ∈ C
    · simp only [indicator_of_mem h, rv, StatePayoff.ind, hCθ ω h]; ring
    · simp only [indicator_of_notMem h]
  have hsplit : ∀ (f : Ω → ℝ), Integrable f M.P →
      ∫ ω, f ω ∂M.P = ∫ ω, C.indicator f ω ∂M.P + ∫ ω, Cᶜ.indicator f ω ∂M.P := by
    intro f hf
    rw [← integral_add (hf.indicator hCm) (hf.indicator hCm.compl)]
    congr 1; funext ω; exact (indicator_self_add_compl_apply C f ω).symm
  have hJs : J M M.v ℓs = ∫ ω, C.indicator (fun ω => M.v.good (ℓs ω)) ω ∂M.P +
      (J M M.v s' - ∫ ω, C.indicator (fun ω => M.v.good (s' ω)) ω ∂M.P) := by
    have h1 := hsplit _ (integrable_rv M hvW hℓm)
    have h2 := hsplit _ (integrable_rv M hvW hs'm)
    have e : Cᶜ.indicator (rv M M.v ℓs) = Cᶜ.indicator (rv M M.v s') := by
      funext ω; by_cases h : ω ∈ Cᶜ
      · simp only [indicator_of_mem h, rv, hs'eq ω h]
      · simp only [indicator_of_notMem h]
    unfold J
    rw [h1, e, h2, hrvC, hrvC]; ring

  have hgC : ∫ ω, C.indicator (fun ω => M.v.good (ℓs ω)) ω ∂M.P ≤
      ∫ ω, C.indicator (fun ω => M.v.good (ℓbar ω)) ω ∂M.P - m1 * Xm := by
    have hg1 : Integrable (C.indicator (fun ω => M.v.good (ℓs ω))) M.P := by
      have := (integrable_rv M hvW hℓm).indicator hCm; rwa [hrvC] at this
    have hg2 : Integrable (C.indicator (fun ω => M.v.good (ℓbar ω))) M.P := by
      have := (integrable_rv M hvW hbm).indicator hCm; rwa [hrvC] at this
    have hc2 : Integrable ((C ∩ Eᶜ).indicator (fun _ => (1:ℝ))) M.P :=
      (integrable_const _).indicator hCE
    have hpt : ∀ᵐ ω ∂M.P, C.indicator (fun ω => M.v.good (ℓs ω)) ω ≤
        C.indicator (fun ω => M.v.good (ℓbar ω)) ω - m1 * (C ∩ Eᶜ).indicator (fun _ => (1:ℝ)) ω := by
      filter_upwards [hle] with ω hω
      by_cases h : ω ∈ C
      · simp only [indicator_of_mem h]
        by_cases hE : ω ∈ E
        · rw [indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h'.2 hE),
            le_antisymm hω hE]; simp
        · rw [indicator_of_mem (show ω ∈ C ∩ Eᶜ from ⟨h, hE⟩)]
          have := hgap (ℓs ω) (ℓbar ω) (lt_of_le_of_ne hω (fun h' => hE (le_of_eq h'.symm)))
          linarith
      · simp only [indicator_of_notMem h,
          indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h h'.1)]
        norm_num
    have := integral_mono_ae hg1 (hg2.sub (hc2.const_mul m1)) hpt
    have e := integral_sub hg2 (hc2.const_mul m1)
    simp only [Pi.sub_apply] at this e
    rw [e, integral_const_mul, integral_indicator_const _ hCE] at this
    simp only [smul_eq_mul, mul_one] at this
    exact this
  have hK1 := hKC s' (hGMg hs'G)
  have hK2 := hKC ℓbar (hGMg hbarG)
  have hen := henv η hηpos hηlt s' hs'G
  have hXm : c0 * M.P.real C ≤ Xm := by
    have hd2 : 0 < d + 2 * n := by positivity
    have : c0 * M.P.real C = (d / 2 * M.P.real C) / (d + 2 * n) := by
      simp only [c0]; field_simp
    rw [this, div_le_iff₀ hd2]; linarith
  rw [hPC] at hXm
  have hpos : 0 < m1 * c0 * M.P.real A1 * η := by positivity
  have hγη : γ * η = m1 * c0 * M.P.real A1 * η / 2 := by simp only [γ]; ring
  have hmX : m1 * (c0 * (η * M.P.real A1)) ≤ m1 * Xm := mul_le_mul_of_nonneg_left hXm hm1.le
  nlinarith [hpv, hJs, hgC, hK1, hK2, hen, hγη, hmX, hpos]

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

lemma measurable_top_of_stop' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[F ⟨L.top, top_mem L⟩] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
  · rw [heq]; exact F.mono (le_top' j) _ (measurableSet_stop_le hℓ j)
  · rw [heq]; exact @MeasurableSet.empty _ (F _)

lemma phi_stop_measG {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[S.G topL, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ measurable_id
    exact (measurable_top_of_stop' hℓ).subtype_mk
  exact h.comp hg

theorem option_G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {ℓ0 : Ω → L.Lvl} (hℓ0 : IsStopLevel S.G ℓ0) :
    ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ (ℓ0 ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  set m : Ω → L.Lvl := fun ω => min (ℓ0 ω) (ℓbar ω) with hmdef
  have hmG : IsStopLevel S.G m := isStopLevel_min hℓ0 hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hφp : IsStronglyProgressive S.G φ := hφ.1.2.1
  have hfm := phi_stop_measG hφp hmG
  have hfb := phi_stop_measG hφp hbarG
  have hfl : ∀ l : L.Lvl, Measurable[S.G topL] (φ l) := fun l =>
    (hφ.1.1.1 l).mono (S.G.mono (le_top' l)) le_rfl

  set A : ℕ → Set Ω := fun k => {ω | φ (m ω) ω < φ (ℓbar ω) ω} ∩
    {ω | φ (m ω) ω ≠ ⊤ ∧ φ (m ω) ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
    {ω | (φ (m ω) ω).toReal ≤ k} ∩
    {ω | (φ (m ω) ω).toReal + 1 / ((k : ℝ) + 1) ≤ (φ (ℓbar ω) ω).toReal} ∩
    ⋂ l : L.Lvl, {ω | (((-(k : ℝ)) : ℝ) : EReal) ≤ φ l ω} with hAdef
  have hfin2 : ∀ {f : Ω → EReal}, Measurable[S.G topL] f →
      MeasurableSet[S.G topL] {ω | f ω ≠ ⊤ ∧ f ω ≠ ⊥} := fun {f} hf =>
    (hf (measurableSet_singleton ⊤).compl).inter (hf (measurableSet_singleton ⊥).compl)
  have hAm : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    refine ((((measurableSet_lt hfm hfb).inter (hfin2 hfm)).inter (hfin2 hfb)).inter ?_).inter
      ?_ |>.inter (MeasurableSet.iInter fun l => measurableSet_le measurable_const (hfl l))
    · exact measurableSet_le hfm.ereal_toReal measurable_const
    · exact measurableSet_le (hfm.ereal_toReal.add measurable_const) hfb.ereal_toReal
  have hA0 : ∀ k, M.P (A k) = 0 := by
    intro k
    by_contra hpos
    refine option_core hℓbar huniq hp0 hp1 hfin hφ hninf hτI hτf hmG (fun ω => min_le_right _ _)
      (hAm k) hpos (n := k) (d := 1 / ((k : ℝ) + 1)) (Nat.cast_nonneg k) (by positivity) ?_
    rintro ω ⟨⟨⟨⟨⟨hlt, hmf⟩, hbf⟩, hk⟩, hd⟩, hall⟩
    refine ⟨?_, (EReal.coe_toReal hmf.1 hmf.2).symm, hk, hd,
      (EReal.coe_toReal hbf.1 hbf.2).symm, fun l => mem_iInter.1 hall l⟩
    refine lt_of_le_of_ne (min_le_right _ _) fun h => ?_
    simp only [mem_setOf_eq] at hlt
    rw [h] at hlt; exact lt_irrefl _ hlt

  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
    ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
  have hcov : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (m ω) ω ∨ ω ∈ ⋃ k, A k := by
    filter_upwards [hall, hτf] with ω hω hb
    by_cases hle : φ (ℓbar ω) ω ≤ φ (m ω) ω
    · exact Or.inl hle
    right
    push Not at hle
    have hmt : φ (m ω) ω ≠ ⊤ := ne_top_of_lt hle
    have hmb := hω (m ω)
    set x := (φ (m ω) ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ (m ω) ω = (x : EReal) := (EReal.coe_toReal hmt hmb).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hb.1 hb.2).symm
    have hxy : x < y := by rw [hx, hy] at hle; exact EReal.coe_lt_coe_iff.1 hle
    obtain ⟨b, hbd⟩ := (Set.finite_range fun l : L.Lvl => (φ l ω).toReal).bddBelow
    obtain ⟨k, hk⟩ := exists_nat_gt (max x (max (-b) (1 / (y - x))))
    have hk1 := (le_max_left _ _).trans_lt hk
    have hk2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
    have hk3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨⟨⟨hle, hmt, hmb⟩, hb⟩, hk1.le⟩, ?_⟩, ?_⟩⟩
    · show x + 1 / ((k : ℝ) + 1) ≤ y
      have hyx : 0 < y - x := sub_pos.2 hxy
      have : 1 / ((k : ℝ) + 1) ≤ y - x := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hyx] at hk3
        nlinarith
      linarith
    · refine mem_iInter.2 fun l => ?_
      show (((-(k : ℝ)) : ℝ) : EReal) ≤ φ l ω
      have hbl : b ≤ (φ l ω).toReal := hbd ⟨l, rfl⟩
      induction h : φ l ω using EReal.rec with
      | bot => exact absurd h (hω l)
      | top => exact le_top
      | coe z =>
        rw [h, EReal.toReal_coe] at hbl
        exact EReal.coe_le_coe_iff.2 (by linarith)
  have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hA0
  have hU' : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, A k := measure_eq_zero_iff_ae_notMem.1 hU
  filter_upwards [hcov, hU'] with ω h1 h2 hle
  have hm : m ω = ℓ0 ω := min_eq_left hle
  rcases h1 with h | h
  · rwa [hm] at h
  · exact absurd h h2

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

def FeasC (M : Model Ω) (F : Filtration L.Lvl m0) (h τ ℓ : Ω → L.Lvl) : Prop :=
  Feas M F τ ℓ ∧ ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω

lemma feasC_max {F : Filtration L.Lvl m0} {h τ a b : Ω → L.Lvl} (ha : FeasC M F h τ a)
    (hb : FeasC M F h τ b) : FeasC M F h τ (fun ω => max (a ω) (b ω)) :=
  ⟨feas_max ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact h1.trans (le_max_left _ _)⟩

lemma feasC_min {F : Filtration L.Lvl m0} {h τ a b : Ω → L.Lvl} (ha : FeasC M F h τ a)
    (hb : FeasC M F h τ b) : FeasC M F h τ (fun ω => min (a ω) (b ω)) :=
  ⟨feas_min ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact le_min h1 h2⟩

lemma feasC_lsup {F : Filtration L.Lvl m0} {h τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (hs : ∀ n, FeasC M F h τ (ℓs n)) : FeasC M F h τ (lsup ℓs) :=
  ⟨feas_lsup fun n => (hs n).1, by
    filter_upwards [(hs 0).2] with ω h1; exact h1.trans (le_lsup _ 0 ω)⟩

lemma feasC_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {h τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (hs : ∀ n, FeasC M F h τ (ℓs n)) : FeasC M F h τ (linf ℓs) := by
  refine ⟨feas_linf hrc fun n => (hs n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, h ω ≤ ℓs n ω := ae_all_iff.mpr fun n => (hs n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, linf_val]
  exact le_ciInf fun n => hω n

lemma rmax_feasC {F : Filtration L.Lvl m0} {h τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (hs : ∀ n, FeasC M F h τ (ℓs n)) (m : ℕ) : ∀ n, FeasC M F h τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact hs m
  | succ n ih => exact feasC_max ih (hs _)

theorem exists_optC (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {h τ : Ω → L.Lvl} (hh : IsStopLevel F h) (hhτ : ∀ᵐ ω ∂M.P, h ω ≤ τ ω) {w : StatePayoff}
    (hw : ContW L w) :
    ∃ ℓ, FeasC M F h τ ℓ ∧ ∀ ℓ', FeasC M F h τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, FeasC M F h τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : FeasC M F h τ h := ⟨⟨hh, hhτ⟩, ae_of_all _ fun ω => le_rfl⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, FeasC M F h τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, FeasC M F h τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, FeasC M F h τ ℓ → Measurable ℓ := fun hf => measurable_stop hf.1.1
  have hmax : ∀ a b, FeasC M F h τ a → FeasC M F h τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feasC_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feasC hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, FeasC M F h τ (σ m) := fun m => feasC_lsup (rmax_feasC hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feasC hℓsF m n))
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
  refine ⟨linf σ, feasC_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ

theorem exists_largestC (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {h τ : Ω → L.Lvl} (hh : IsStopLevel F h) (hhτ : ∀ᵐ ω ∂M.P, h ω ≤ τ ω) {w : StatePayoff}
    (hw : ContW L w) :
    ∃ ρ, (FeasC M F h τ ρ ∧ ∀ ℓ', FeasC M F h τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (FeasC M F h τ ℓ' ∧ ∀ ℓ'', FeasC M F h τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_optC M hrc hh hhτ hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, FeasC M F h τ ℓ → Measurable ℓ := fun hf => measurable_stop hf.1.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => FeasC M F h τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feasC_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feasC_min ha.1 hb.1)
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
  have hρF : FeasC M F h τ (lsup (rmax ρs 0)) := feasC_lsup fun n => (hRO n).1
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

open Classical in

theorem sandbox_contWellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel S.G ℓbar) : ContWellPosed S (sandbox ℓbar) := by
  intro F u hu h hh
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  by_cases hhτ : ∀ᵐ ω ∂M.P, h ω ≤ ℓbar ω
  · obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largestC M F.rc hhF hhτ huW
    refine ⟨ρ, ⟨hρF.1.1, hρF.2, fun ℓ' h' hh' => ?_⟩, fun ℓ' h' => ?_⟩
    · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1.1, if_pos hρF.1.2]
      split_ifs with hc
      · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨⟨h', hc⟩, hh'⟩)
      · exact bot_le
    · obtain ⟨hs, hsh, hopt⟩ := h'
      have h1 := hopt ρ hρF.1.1 hρF.2
      rw [agentObj_sandbox F huW hτm hρF.1.1, if_pos hρF.1.2, agentObj_sandbox F huW hτm hs] at h1
      split_ifs at h1 with hc
      · exact hρlarg ℓ' ⟨⟨⟨hs, hc⟩, hsh⟩, fun ℓ'' h'' =>
          le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
      · exact absurd h1 ereal_coe_le_bot
  · set topL : L.Lvl := ⟨L.top, top_mem L⟩
    have hle : ∀ l : L.Lvl, l ≤ topL := fun l => le_top' l
    refine ⟨fun _ => topL, ⟨isStopLevel_const F.F topL, ae_of_all _ fun ω => hle _,
      fun ℓ' h' hh' => ?_⟩, fun ℓ' _ => ae_of_all _ fun ω => hle _⟩
    rw [agentObj_sandbox F huW hτm h', if_neg]
    · exact bot_le
    · intro hc
      apply hhτ
      filter_upwards [hc, hh'] with ω h1 h2 using h2.trans h1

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

lemma stopSigma_mono' {F : Filtration L.Lvl m0} {σ τ : Ω → L.Lvl} (hσ : IsStopLevel F σ)
    (hτ : IsStopLevel F τ) (hle : ∀ ω, σ ω ≤ τ ω) {A : Set Ω}
    (hA : MeasurableSet[stopSigma F σ] A) : MeasurableSet[stopSigma F τ] A := by
  have := measurableSet_stopSigma_inter_le' hσ hτ hA
  have e : A ∩ {ω | σ ω ≤ τ ω} = A := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]; exact fun _ => hle ω
  rwa [e] at this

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

theorem stop_bound_gen {F : Filtration L.Lvl m0} {ℓbar h0 : Ω → L.Lvl}
    (hℓbar : Measurable ℓbar) {g : ℝ → ℝ} (_hgm : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    {ℓs : Ω → L.Lvl} (hsF : IsStopLevel F ℓs) (hsh : ∀ᵐ ω ∂M.P, h0 ω ≤ ℓs ω)
    (hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω)
    (hlarg : ∀ ℓ', IsStopLevel F ℓ' → (∀ᵐ ω ∂M.P, h0 ω ≤ ℓ' ω) → (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) →
      J M (M.v.comp g) ℓs ≤ J M (M.v.comp g) ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓs ω)
    {τ : Ω → L.Lvl} (hτF : IsStopLevel F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    J M M.v τ ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτm : Measurable ℓbar := hℓbar
  have hτm' : Measurable τ := measurable_stop hτF
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (τ ω) with hm_def
  have hmF : IsStopLevel F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hlo.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ τ ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v τ ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then τ ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F ℓ' := by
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
  have hcm : Measurable[stopSigma F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F m] h := hcm.indicator hA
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
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F m) (μ := M.P)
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
  have hℓ'h : ∀ᵐ ω ∂M.P, h0 ω ≤ ℓ' ω := by
    filter_upwards [hsh, hlo] with ω h1 h2
    have hm0 : h0 ω ≤ m ω := le_min h1 (h1.trans h2)
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h1.trans h2
    · simp only [hℓ'_def, if_neg hω]; exact hm0
  have hle' := hlarg ℓ' hℓ'F hℓ'h hℓ'le (by rw [← hJm]; exact hJu)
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

open Classical in
theorem cond_weak_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) (A : Set Ω)
    (hA_F : MeasurableSet[stopSigma F.F h] A) :
    ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (contLStar S F u (sandbox ℓbar) h) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hbel := hbelow F u hu
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hu : M.v.comp g ∈ AgentPrefs M.v := ⟨g, hgm, hgc, rfl⟩
  have hvW := contW_of_principal L M.hv
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  set u := M.v.comp g with hudef
  set ℓφ := lstar S F u φ with hℓφ
  have hL : IsLStar S F u φ ℓφ := isLStar_lstar (hwp F u hu)
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hℓbar F u hu h hh)
  have hφF := hL.1.1
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1

  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  have hρlarg : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ρ ≤ J M u ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
    intro ℓ' h1 h2 h3 h4
    refine hρ.2 ℓ' ⟨h1, h2, fun ℓ'' h5 h6 => (hρ.1.2.2 ℓ'' h5 h6).trans ?_⟩
    rw [agentObj_sandbox F huW hτm hρF, if_pos hρb, agentObj_sandbox F huW hτm h1, if_pos h3]
    exact EReal.coe_le_coe_iff.2 h4

  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'h : ∀ ω, h ω ≤ ρ' ω := fun ω => le_max_right _ _
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])

  set E : Set Ω := {ω | h ω < ℓφ ω} with hEdef
  have hE_h : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hφF
  have hE_φ : MeasurableSet[stopSigma F.F ℓφ] E := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E ∩ {ω | h ω ≤ ℓφ ω} = E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hEdef, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hE_h

  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ E then max (ℓφ ω) (ρ' ω) else ℓφ ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece2 hφF (isStopLevel_max hφF hρ'F) hE_φ fun ω _ => le_max_left _ _
  set mm : Ω → L.Lvl := fun ω => min (ℓφ ω) (ρ' ω) with hmmdef
  have hmmF : IsStopLevel F.F mm := isStopLevel_min hφF hρ'F
  have hE_m : MeasurableSet[stopSigma F.F mm] Eᶜ := by
    have h0F : IsStopLevel F.F (fun ω => min (h ω) (ℓφ ω)) := isStopLevel_min hhF hφF
    have h1 := lt_mem_stopSigma hfin h0F hφF
    have e : {ω | min (h ω) (ℓφ ω) < ℓφ ω} = E := by
      ext ω; simp only [mem_setOf_eq, hEdef, min_lt_iff, lt_irrefl, or_false]
    rw [e] at h1
    exact (stopSigma_mono' h0F hmmF (fun ω =>
      le_min (min_le_right _ _) ((min_le_left _ _).trans (hρ'h ω))) h1).compl
  set ℓ0 : Ω → L.Lvl := fun ω => if ω ∈ Eᶜ then ρ' ω else mm ω with hℓ0def
  have hℓ0F : IsStopLevel F.F ℓ0 := by
    exact isStopLevel_piece2 hmmF hρ'F hE_m fun ω _ => min_le_right _ _
  have hℓ0h : ∀ ω, h ω ≤ ℓ0 ω := by
    intro ω
    by_cases hω : ω ∈ Eᶜ
    · simp only [hℓ0def, if_pos hω]; exact hρ'h ω
    · simp only [hℓ0def, if_neg hω]
      exact le_min (le_of_lt (not_not.1 hω)) (hρ'h ω)
  have hℓ0b : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω := by
    filter_upwards [hρ'b] with ω h1
    by_cases hω : ω ∈ Eᶜ
    · simp only [hℓ0def, if_pos hω]; exact h1
    · simp only [hℓ0def, if_neg hω]; exact (min_le_right _ _).trans h1
  have hJ0 : J M u ℓ0 ≤ J M u ρ' := by
    rw [hJρ']; exact hρopt ℓ0 hℓ0F (ae_of_all _ hℓ0h) hℓ0b
  have hsum : J M u ℓ1 + J M u ℓ0 = J M u ℓφ + J M u ρ' := by
    unfold J
    rw [← integral_add (integrable_rv M huW (measurable_stop hℓ1F))
      (integrable_rv M huW (measurable_stop hℓ0F)),
      ← integral_add (integrable_rv M huW (measurable_stop hφF))
      (integrable_rv M huW (measurable_stop hρ'F))]
    congr 1; funext ω
    by_cases hω : ω ∈ E
    · have hc : ω ∉ Eᶜ := fun h' => h' hω
      have := rv_max_min M u ℓφ ρ' ω
      simp only [rv] at this ⊢
      simp only [hℓ1def, hℓ0def, if_pos hω, if_neg hc]
      exact this
    · have hc : ω ∈ Eᶜ := hω
      simp only [rv, hℓ1def, hℓ0def, if_neg hω, if_pos hc]
      try ring
  have hJ1 : J M u ℓφ ≤ J M u ℓ1 := by linarith
  have hφeq : ∀ᵐ ω ∂M.P, φ (ℓ1 ω) ω ≤ φ (ℓφ ω) ω := by
    filter_upwards [hdec, hρ'b] with ω hf h1
    by_cases hω : ω ∈ E
    · simp only [hℓ1def, if_pos hω]
      rcases le_total (ℓφ ω) (ρ' ω) with hc | hc
      · rw [max_eq_right hc]; exact hf _ _ hω hc h1
      · rw [max_eq_left hc]
    · rw [show ℓ1 ω = ℓφ ω from if_neg hω]
  have hobj : agentObj S F u φ ℓφ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓ1F (phi_stop_measurable hφp F hℓ1F),
      agentObj_eq F huW hφF (phi_stop_measurable hφp F hφF),
]
    exact add_le_add (EReal.coe_le_coe_iff.2 hJ1)
      (eExp_mono_ae M.P (hφeq.mono fun ω h1 => EReal.neg_le_neg_iff.2 h1))
  have hle1 := hL.2 ℓ1 ⟨hℓ1F, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans hobj⟩
  have hρφ : ∀ᵐ ω ∂M.P, ω ∈ E → ρ' ω ≤ ℓφ ω := by
    filter_upwards [hle1] with ω h1 hω
    simp only [hℓ1def, if_pos hω] at h1
    exact (le_max_right _ _).trans h1

  set B : Set Ω := A ∩ E with hBdef
  have hB_h : MeasurableSet[stopSigma F.F h] B := hA_F.inter hE_h
  have hB_ρ' : MeasurableSet[stopSigma F.F ρ'] B := stopSigma_mono' hhF hρ'F hρ'h hB_h
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB_h
  set τ : Ω → L.Lvl := fun ω => if ω ∈ B then max (ρ' ω) (ℓφ ω) else ρ' ω with hτdef
  have hτF : IsStopLevel F.F τ := by
    exact isStopLevel_piece2 hρ'F (isStopLevel_max hρ'F hφF) hB_ρ' fun ω _ => le_max_left _ _
  have hτb : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω := by
    filter_upwards [hρ'b, hbel] with ω h1 h2
    by_cases hω : ω ∈ B
    · simp only [hτdef, if_pos hω]; exact max_le h1 h2
    · simp only [hτdef, if_neg hω]; exact h1
  have hstop := stop_bound_gen hτm hgm hgc hρ'F (ae_of_all _ hρ'h) hρ'b
    (fun ℓ' h1 h2 h3 h4 => by
      have := hρlarg ℓ' h1 h2 h3 (by rw [← hJρ']; exact h4)
      filter_upwards [this, hρ'eq] with ω a b; rw [b]; exact a)
    hτF (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ B
      · simp only [hτdef, if_pos hω]; exact le_max_left _ _
      · simp only [hτdef, if_neg hω]; exact le_rfl) hτb
  have hdiff := J_diff_C M hvW (measurable_stop hτF) (measurable_stop hρ'F) (C := B)
    (ℓ1' := ℓφ) (ℓ2' := ρ')
    (ae_of_all _ fun ω hω => by simp only [hτdef, if_neg hω])
    (by filter_upwards [hρφ] with ω h1 hω
        simp only [hτdef, if_pos hω]; exact max_eq_right (h1 hω.2))
    (ae_of_all _ fun _ _ => rfl)
  have hint : ∫ ω, B.indicator (fun ω => rv M M.v ℓφ ω - rv M M.v ρ' ω) ω ∂M.P ≤ 0 := by
    linarith
  rw [integral_indicator hBm, integral_sub (integrable_rv M hvW (measurable_stop hφF)).integrableOn
    (integrable_rv M hvW (measurable_stop hρ'F)).integrableOn] at hint

  have hBφ : MeasurableSet[stopSigma F.F ℓφ] B := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hA_F
    have e : (A ∩ {ω | h ω ≤ ℓφ ω}) ∩ E = B := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hBdef, hEdef]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, le_of_lt h1.2⟩, h1.2⟩⟩
    rw [← e]; exact this.inter hE_φ
  have hBρ : MeasurableSet[stopSigma F.F ρ] (B ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hB_h
  have hBae : (B ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P = ∫ ω in B, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hBφ
  have L2 : ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P = ∫ ω in B, rv M M.v ρ ω ∂M.P := by
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ,
      setIntegral_congr_set hBae]
  have e : ∫ ω in B, rv M M.v ρ ω ∂M.P = ∫ ω in B, rv M M.v ρ' ω ∂M.P :=
    setIntegral_congr_ae hBm (hρ'eq.mono fun ω h1 _ => by simp only [rv, h1])
  show ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P ≤
    ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P
  rw [L1, L2, e]; linarith

open Classical in

theorem cond_weak {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω) :
    CondWeakDom S φ (sandbox ℓbar) h (contEvent S φ h) :=
  fun F u hu A hA => cond_weak_core hℓbar hfin hφp hwp hbelow hh hhb hdec F u hu A
    (stopSigma_le_of_le F.finer h _ hA)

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

open Classical in

theorem cond_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDpos : M.P D ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hD : ∀ ω ∈ D, h ω < ℓbar ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ((((φ (ℓbar ω) ω).toReal + d : ℝ)) : EReal) ≤ φ (h ω) ω) :
    CondDom S φ (sandbox ℓbar) h (contEvent S φ h) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2
  refine ⟨cond_weak hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb hdec, ?_⟩

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by
    have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl

  have hDm : MeasurableSet D := S.G.le topL _ hDG
  set C : Set Ω := D ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hDm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCD : ∀ ω ∈ C, ω ∈ D := fun ω h => h.1
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1
    ((le_iSup (fun l => S.G l) topL : S.G topL ≤ ⨆ l, S.G l) D hDG) hDpos
  set F : Learning S := revealL S hfin hh hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  have hhF := hFG hh
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hh hCm hφF

  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1

  have hge : ∀ᵐ ω ∂M.P, h ω ≤ ℓφ ω := by
    refine ge_of_lstar2 huW hfin hL hhF (hFG hbarG) hhb hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓφ ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hh).compl)
        (fun ω _ => (min_le_right _ _).trans (hhb ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h' : ℓφ ω < h ω
      · have hmm : min (ℓφ ω) (h ω) = ℓφ ω := min_eq_left h'.le
        simp [h', hmm]
      · have hmm : min (ℓφ ω) (h ω) = h ω := min_eq_right (not_lt.1 h')
        simp [h', hmm]
    exact hGopt _ hstop
  have hle : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := hbelow F u hu

  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hB0h : MeasurableSet[stopSigma F.F h] (C ∩ {ω | h ω < ℓφ ω}ᶜ) := hC_h.inter hE_h.compl
  set B0 : Set Ω := (C ∩ {ω | h ω < ℓφ ω}ᶜ) ∩ {ω | h ω ≤ ℓφ ω} with hB0def
  have hB0φ : MeasurableSet[stopSigma F.F ℓφ] B0 := measurableSet_stopSigma_inter_le' hhF hφF hB0h
  have hB0m : MeasurableSet B0 := stopSigma_le _ _ _ hB0φ
  have hB0eq : ∀ ω ∈ B0, ℓφ ω = h ω := fun ω hω =>
    le_antisymm (not_lt.1 hω.1.2) hω.2
  set P2 : Ω → L.Lvl := fun ω => if ω ∈ B0 then ℓbar ω else ℓφ ω with hP2def
  have hP2F : IsStopLevel F.F P2 :=
    isStopLevel_piece2 hφF (hFG hbarG) hB0φ fun ω hω => (hB0eq ω hω).le.trans (hhb ω)
  have hopt := hL.1.2 P2 hP2F
  rw [agentObj_eq F huW hP2F (hmeasF _ hP2F), agentObj_eq F huW hφF (hmeasF _ hφF)] at hopt
  set X : Ω → EReal := fun ω => -φ (ℓφ ω) ω with hXdef
  have hXm : Measurable X := (hmeasF _ hφF).neg

  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  have hbarobj : agentObj S F u φ ℓbar = ((J M u ℓbar + ∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) :
      EReal) := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    rfl
  have hXbot : eExp M.P X ≠ ⊥ := by
    intro hb
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [hbarobj, agentObj_eq F huW hφF (hmeasF _ hφF)] at h1
    change _ ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X at h1
    rw [hb, EReal.add_bot] at h1
    exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hXtop : eExp M.P X ≠ ⊤ := by
    have h1 : eExp M.P X ≤ ((∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_eq_coe_of_ae M.P hτI.neg hτc))
      filter_upwards [hpath, hle] with ω h1 h2
      exact EReal.neg_le_neg_iff.2 (h1 _ h2)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  set r : ℝ := (eExp M.P X).toReal
  have hr : eExp M.P X = (r : EReal) := (EReal.coe_toReal hXtop hXbot).symm

  have hY : ∀ᵐ ω ∂M.P, ((B0.indicator (fun _ => d) ω : ℝ) : EReal) + X ω ≤ -φ (P2 ω) ω := by
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ B0
    · rw [indicator_of_mem hω]
      have hD' := hD ω (hCD ω hω.1.1)
      simp only [hXdef, hP2def, if_pos hω, hB0eq ω hω]
      set x := (φ (ℓbar ω) ω).toReal
      rw [hD'.2.1]
      have h3 := hD'.2.2
      have h4 : -φ (h ω) ω ≤ ((-(x + d) : ℝ) : EReal) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h3
      calc ((d : ℝ) : EReal) + -φ (h ω) ω ≤ ((d : ℝ) : EReal) + ((-(x + d) : ℝ) : EReal) :=
            add_le_add le_rfl h4
        _ = -((x : ℝ) : EReal) := by rw [← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring
    · rw [indicator_of_notMem hω]
      simp only [hXdef, hP2def, if_neg hω, EReal.coe_zero, zero_add, le_refl]
  have hYe : ((d * M.P.real B0 : ℝ) : EReal) + eExp M.P X ≤ eExp M.P (fun ω => -φ (P2 ω) ω) := by
    have h1 := eExp_add_real M.P ((integrable_const d).indicator hB0m) hXm
    rw [integral_indicator_const _ hB0m, smul_eq_mul, mul_comm] at h1
    rw [← h1]; exact eExp_mono_ae M.P hY

  have hJ2 : J M u ℓφ - d / 2 * M.P.real B0 ≤ J M u P2 := by
    have hdiff := J_diff_C M huW (measurable_stop hP2F) hℓφm (C := B0) (ℓ1' := ℓbar) (ℓ2' := ℓφ)
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, B0.indicator (fun _ => -(d / 2)) ω ∂M.P ≤
        ∫ ω, B0.indicator (fun ω => rv M u ℓbar ω - rv M u ℓφ ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hB0m)
        (((integrable_rv M huW hτm).sub (integrable_rv M huW hℓφm)).indicator hB0m) fun ω => ?_
      by_cases hω : ω ∈ B0
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1.1),
          rv_zero u (hCθ ω hω.1.1), hub, hub]
        have := hC1 (ℓφ ω) (ℓbar ω)
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hB0m, smul_eq_mul] at hlow
    linarith
  have hB0null : M.P.real B0 = 0 := by
    have h1 : ((J M u ℓφ - d / 2 * M.P.real B0 : ℝ) : EReal) + (((d * M.P.real B0 : ℝ) : EReal) +
        eExp M.P X) ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X :=
      (add_le_add (EReal.coe_le_coe_iff.2 hJ2) hYe).trans hopt
    rw [hr, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have := measureReal_nonneg (μ := M.P) (s := B0)
    nlinarith
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    have h0 : M.P B0 = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0null
      exact hB0null.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hge] with ω h1 h2 hω
    by_contra hc
    exact h1 ⟨⟨hω, hc⟩, h2⟩

  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hbarG F u hu h hh)
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  set Q : Set Ω := C ∩ {ω | h ω < ρ' ω} with hQdef
  have hQh : MeasurableSet[stopSigma F.F h] Q := hC_h.inter (lt_mem_stopSigma hfin hhF hρ'F)
  have hQm : MeasurableSet Q := stopSigma_le _ _ _ hQh
  set P3 : Ω → L.Lvl := fun ω => if ω ∈ Qᶜ then ρ' ω else h ω with hP3def
  have hP3F : IsStopLevel F.F P3 :=
    isStopLevel_piece2 hhF hρ'F hQh.compl fun ω _ => le_max_right _ _
  have hJ3 : J M u P3 ≤ J M u ρ := by
    refine hρopt P3 hP3F (ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact le_max_right _ _
      · simp only [hP3def, if_neg hω]; exact le_rfl
    · filter_upwards [hρ'b] with ω h1
      by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact h1
      · simp only [hP3def, if_neg hω]; exact hhb ω
  have hQnull : M.P.real Q = 0 := by
    have hdiff := J_diff_C M huW (measurable_stop hP3F) (measurable_stop hρ'F) (C := Q)
      (ℓ1' := h) (ℓ2' := ρ')
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_pos (show ω ∈ Qᶜ from hω)])
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_neg (show ω ∉ Qᶜ from fun h' => h' hω)])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, Q.indicator (fun _ => ε * m0) ω ∂M.P ≤
        ∫ ω, Q.indicator (fun ω => rv M u h ω - rv M u ρ' ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hQm)
        (((integrable_rv M huW (measurable_stop hhF)).sub
          (integrable_rv M huW (measurable_stop hρ'F))).indicator hQm) fun ω => ?_
      by_cases hω : ω ∈ Q
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1),
          rv_zero u (hCθ ω hω.1), hub, hub]
        have := hbgap (h ω) (ρ' ω) hω.2
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hQm, smul_eq_mul] at hlow
    rw [hJρ'] at hdiff
    have := measureReal_nonneg (μ := M.P) (s := Q)
    have h2 : 0 ≤ ε * m0 := by positivity
    have h3 : M.P.real Q * (ε * m0) ≤ 0 := by linarith
    have h4 : 0 < ε * m0 := by positivity
    nlinarith
  have hρC : ∀ᵐ ω ∂M.P, ω ∈ C → ρ ω = h ω := by
    have h0 : M.P Q = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQnull
      exact hQnull.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hρh, hρ'eq] with ω h1 h2 h3 hω
    have : ¬ h ω < ρ' ω := fun hc => h1 ⟨hω, hc⟩
    rw [← h3]; exact le_antisymm (not_lt.1 this) (le_max_right _ _)

  refine ⟨F, u, hu, univ, MeasurableSet.univ, ?_⟩
  set E' : Set Ω := {ω | h ω < ℓφ ω} with hE'def
  change ∫ ω in univ ∩ E', princRV M F.F ℓφ ω ∂M.P < ∫ ω in univ ∩ E', princRV M F.F ρ ω ∂M.P
  rw [univ_inter]
  have hE'm : MeasurableSet E' := stopSigma_le _ _ _ hE_h
  have hI1 : Integrable (princRV M F.F ℓφ) M.P := integrable_ind_belief M hφF hvW
  have hI2 : Integrable (princRV M F.F ρ) M.P := integrable_ind_belief M hρF hvW
  rw [← integral_inter_add_diff hCm hI1.integrableOn, ← integral_inter_add_diff hCm hI2.integrableOn]

  have hweak := cond_weak_core hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb hdec F u hu Cᶜ hC_h.compl
  have eset : Cᶜ ∩ contEvent S φ h F u = E' \ C := by
    ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, contEvent, mem_setOf_eq, hE'def]
    tauto
  rw [eset] at hweak

  have hE'φ : MeasurableSet[stopSigma F.F ℓφ] E' := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E' ∩ {ω | h ω ≤ ℓφ ω} = E' := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hECφ : MeasurableSet[stopSigma F.F ℓφ] (E' ∩ C) := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hφF hC_h
    have e : E' ∩ (C ∩ {ω | h ω ≤ ℓφ ω}) = E' ∩ C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def]
      exact ⟨fun h2 => ⟨h2.1, h2.2.1⟩, fun h2 => ⟨h2.1, h2.2, le_of_lt h2.1⟩⟩
    rw [← e]; exact hE'φ.inter h1
  have hECh : MeasurableSet[stopSigma F.F h] (E' ∩ C) := hE_h.inter hC_h
  have hECρ : MeasurableSet[stopSigma F.F ρ] ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hECh
  have hECm : MeasurableSet (E' ∩ C) := hE'm.inter hCm
  have hBae : ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] (E' ∩ C : Set Ω) := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in E' ∩ C, princRV M F.F ℓφ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hECφ
  have L2 : ∫ ω in E' ∩ C, princRV M F.F ρ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ρ ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hECρ,
      setIntegral_congr_set hBae]
  have hpt : ∀ᵐ ω ∂M.P, ω ∈ E' ∩ C → rv M M.v ℓφ ω ≤ rv M M.v ρ ω - m0 := by
    filter_upwards [hρC] with ω h1 hω
    rw [rv_zero M.v (hCθ ω hω.2), rv_zero M.v (hCθ ω hω.2), h1 hω.2]
    have := hbgap (h ω) (ℓφ ω) hω.1
    linarith
  have hrvI : ∀ t : Ω → L.Lvl, Measurable t → IntegrableOn (rv M M.v t) (E' ∩ C) M.P :=
    fun t ht => (integrable_rv M hvW ht).integrableOn
  have hstrict1 : ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P ≤
      ∫ ω in E' ∩ C, (rv M M.v ρ ω - m0) ∂M.P :=
    setIntegral_mono_on_ae (hrvI _ hℓφm) ((hrvI _ (measurable_stop hρF)).sub
      (integrable_const m0).integrableOn) hECm hpt
  rw [integral_sub (hrvI _ (measurable_stop hρF)) (integrable_const m0).integrableOn,
    setIntegral_const, smul_eq_mul] at hstrict1
  have hPEC : 0 < M.P.real (E' ∩ C) := by
    have hae : (E' ∩ C : Set Ω) =ᵐ[M.P] C := by
      filter_upwards [hcont] with ω h1
      exact propext ⟨fun h2 => h2.2, fun h2 => ⟨h1 h2, h2⟩⟩
    rw [measureReal_def, measure_congr hae]
    exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have hm0' : 0 < M.P.real (E' ∩ C) * m0 := mul_pos hPEC hm0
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

theorem no_drop {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) (a : L.Lvl)
    (hIH : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω) :
    ∀ᵐ ω ∂M.P, a < ℓbar ω → φ a ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  set h : Ω → L.Lvl := fun ω => min a (ℓbar ω) with hhdef
  have hh : IsStopLevel S.G h := isStopLevel_min (isStopLevel_const S.G a) hbarG
  have hhb : ∀ ω, h ω ≤ ℓbar ω := fun ω => min_le_right _ _
  have hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω →
      φ l2 ω ≤ φ l1 ω := by
    filter_upwards [hIH] with ω hω l1 l2 h1 h2 h3
    have ha : a < ℓbar ω := by
      by_contra hc
      have : h ω = ℓbar ω := min_eq_right (not_lt.1 hc)
      exact absurd (h1.trans_le (h2.trans h3)) (by rw [this]; exact lt_irrefl _)
    have hha : h ω = a := min_eq_left ha.le
    rw [hha] at h1
    rw [hω l2 (h1.trans_le h2) h3, hω l1 h1 (h2.trans h3)]

  have hφa : Measurable[S.G topL] (φ a) := (hφ.1.1.1 a).mono (S.G.mono (le_top' a)) le_rfl
  have hφb : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_measG hφ.1.2.1 hbarG
  have hbm : Measurable[S.G topL] ℓbar := measurable_top_of_stop' hbarG
  set D : ℕ → Set Ω := fun k => {ω | a < ℓbar ω} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
    {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
  have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
    intro k
    refine ((?_ : MeasurableSet[S.G topL] {ω | a < ℓbar ω}).inter
      ((hφb (measurableSet_singleton ⊤).compl).inter (hφb (measurableSet_singleton ⊥).compl))).inter ?_
    · exact hbm measurableSet_Ioi
    · exact measurableSet_le (Measurable.coe_real_ereal
        (hφb.ereal_toReal.add measurable_const)) hφa
  have hD0 : ∀ k, M.P (D k) = 0 := by
    intro k
    by_contra hpos
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcd := cond_strict hℓbar huniq hp0 hp1 hfin hφ hninf hτf hh hhb hdec (hDm k) hpos hk
      (fun ω hω => by
        have hha : h ω = a := min_eq_left hω.1.1.le
        refine ⟨by rw [hha]; exact hω.1.1, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
        rw [hha]; exact hω.2)
    exact (hTC h hh).2 ⟨sandbox ℓbar, sandbox_inPhi_v2 hbarG, sandbox_contWellPosed hbarG, hcd⟩
  have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
    measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
  filter_upwards [hU, hτf, hpath] with ω hω hf hp ha
  by_contra hne
  have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_le_of_ne (hp a ha.le) (Ne.symm hne)
  set x := (φ (ℓbar ω) ω).toReal
  have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
  apply hω
  refine mem_iUnion.2 ?_
  by_cases htop : φ a ω = ⊤
  · exact ⟨0, ⟨⟨ha, hf⟩, by show _ ≤ φ a ω; rw [htop]; exact le_top⟩⟩
  have hbot : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
  set y := (φ a ω).toReal
  have hy : φ a ω = (y : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hy, hx] at hgt
  have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
  refine ⟨k, ⟨⟨ha, hf⟩, ?_⟩⟩
  show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
  rw [hy]
  refine EReal.coe_le_coe_iff.2 ?_
  have hyx : 0 < y - x := sub_pos.2 hxy
  have : 1 / ((k : ℝ) + 1) ≤ y - x := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hyx] at hk
    nlinarith
  linarith

theorem flat_of_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) :
    ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a ≤ l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
    have hIH : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
      have hb : ∀ b : L.Lvl, ∀ᵐ ω ∂M.P, a < b → ∀ l : L.Lvl, b ≤ l → l ≤ ℓbar ω →
          φ l ω = φ (ℓbar ω) ω := by
        intro b
        by_cases hab : a < b
        · filter_upwards [ih b hab] with ω hω _ using hω
        · exact Eventually.of_forall fun ω h => absurd h hab
      filter_upwards [ae_all_iff.2 hb] with ω hω l hl1 hl2
      exact hω l hl1 l le_rfl hl2
    have h1 := no_drop hℓbar huniq hp0 hp1 hfin hφ hninf hτf hTC a hIH
    filter_upwards [hIH, h1] with ω hω h2 l hl1 hl2
    rcases eq_or_lt_of_le hl1 with h | h
    · subst h
      rcases eq_or_lt_of_le hl2 with h' | h'
      · rw [h']
      · exact h2 h'
    · exact hω l h hl2

theorem equiv_of_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) : EquivMech S φ (sandbox ℓbar) := by
  refine ⟨fun ω => (φ L.bot ω).toReal, (hφ.1.1.1 L.bot).ereal_toReal, fun s _ => ?_⟩
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).1
  filter_upwards [flat_of_tc hℓbar huniq hp0 hp1 hfin hφ hninf hτf hTC L.bot,
    hτf, hlim] with ω hflat hf hl
  have hb : φ L.bot ω = φ (ℓbar ω) ω := hflat L.bot le_rfl (bot_le' _)
  by_cases hs : s ω ≤ ℓbar ω
  · rw [hflat (s ω) (bot_le' _) hs, hb]
    simp only [sandbox, if_pos hs, zero_add]
    exact (EReal.coe_toReal hf.1 hf.2).symm
  · rw [hl (s ω) (not_le.1 hs)]
    simp only [sandbox, if_neg hs]
    exact (EReal.top_add_coe _).symm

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

lemma dec_of_regular_path {f : L.Lvl → EReal} {b0 t : L.Lvl} (hbt : b0 < t) (ht : f t = ⊤)
    (hb : f b0 ≠ ⊤) (hopt : ∀ l, l ≤ b0 → f b0 ≤ f l)
    (hreg : SinglePeaked f ∨ SingleDipped f) :
    ∀ a b : L.Lvl, a ≤ b → b ≤ b0 → f b ≤ f a := by
  intro a b hab hb0
  rcases hreg with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · 
    have hm : b0 < m := by
      by_contra hc
      have : f t ≤ f b0 := hm2 (not_lt.1 hc) ((not_lt.1 hc).trans hbt.le) hbt.le
      rw [ht] at this; exact hb (top_le_iff.1 this)
    have h1 : f b ≤ f b0 := hm1 (hb0.trans hm.le) hm.le hb0
    exact h1.trans (hopt a (hab.trans hb0))
  · 
    by_cases hbm : b ≤ m
    · exact hm1 (hab.trans hbm) hbm hab
    · have hmb : m ≤ b := (not_le.1 hbm).le
      exact (hm2 hmb (hmb.trans hb0) hb0).trans (hopt a (hab.trans hb0))

theorem thm2_part2_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hlt : ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hreg : IsRegular S φ) (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ := by
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = topL := by
    intro h
    have h2 : ∀ᵐ ω ∂M.P, False := by
      filter_upwards [h, hlt] with ω h1 h2
      rw [h1] at h2; exact lt_irrefl _ h2
    have := measure_eq_zero_iff_ae_notMem.2 (h2.mono fun ω h => h.elim : ∀ᵐ ω ∂M.P, ω ∉ univ)
    simp at this
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).1
  have hf := fin_bar hℓbar huniq hφ hninf hnt
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hf (isStopLevel_const S.G l)
  have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
    filter_upwards [hlim, hf, hpath, hreg, hlt] with ω hl hf hp hr ht
    have hbt : ℓbar ω < topL := ht
    exact dec_of_regular_path hbt (hl topL hbt) hf.1 hp hr
  exact lemma8_dominance hℓbar.1.1 hp0 hp1 hφ.1 hlim hdec hf hneq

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

open Classical in

theorem outcome_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDpos : M.P D ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hD : ∀ ω ∈ D, h ω < ℓbar ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ((((φ (ℓbar ω) ω).toReal + d : ℝ)) : EReal) ≤ φ (h ω) ω) :
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v,
      outcome S F u φ < outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by
    have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl

  have hDm : MeasurableSet D := S.G.le topL _ hDG
  set C : Set Ω := D ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hDm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCD : ∀ ω ∈ C, ω ∈ D := fun ω h => h.1
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1
    ((le_iSup (fun l => S.G l) topL : S.G topL ≤ ⨆ l, S.G l) D hDG) hDpos
  set F : Learning S := revealL S hfin hh hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  have hhF := hFG hh
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hh hCm hφF

  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1

  have hge : ∀ᵐ ω ∂M.P, h ω ≤ ℓφ ω := by
    refine ge_of_lstar2 huW hfin hL hhF (hFG hbarG) hhb hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓφ ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hh).compl)
        (fun ω _ => (min_le_right _ _).trans (hhb ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h' : ℓφ ω < h ω
      · have hmm : min (ℓφ ω) (h ω) = ℓφ ω := min_eq_left h'.le
        simp [h', hmm]
      · have hmm : min (ℓφ ω) (h ω) = h ω := min_eq_right (not_lt.1 h')
        simp [h', hmm]
    exact hGopt _ hstop
  have hle : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := hbelow F u hu

  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hB0h : MeasurableSet[stopSigma F.F h] (C ∩ {ω | h ω < ℓφ ω}ᶜ) := hC_h.inter hE_h.compl
  set B0 : Set Ω := (C ∩ {ω | h ω < ℓφ ω}ᶜ) ∩ {ω | h ω ≤ ℓφ ω} with hB0def
  have hB0φ : MeasurableSet[stopSigma F.F ℓφ] B0 := measurableSet_stopSigma_inter_le' hhF hφF hB0h
  have hB0m : MeasurableSet B0 := stopSigma_le _ _ _ hB0φ
  have hB0eq : ∀ ω ∈ B0, ℓφ ω = h ω := fun ω hω =>
    le_antisymm (not_lt.1 hω.1.2) hω.2
  set P2 : Ω → L.Lvl := fun ω => if ω ∈ B0 then ℓbar ω else ℓφ ω with hP2def
  have hP2F : IsStopLevel F.F P2 :=
    isStopLevel_piece2 hφF (hFG hbarG) hB0φ fun ω hω => (hB0eq ω hω).le.trans (hhb ω)
  have hopt := hL.1.2 P2 hP2F
  rw [agentObj_eq F huW hP2F (hmeasF _ hP2F), agentObj_eq F huW hφF (hmeasF _ hφF)] at hopt
  set X : Ω → EReal := fun ω => -φ (ℓφ ω) ω with hXdef
  have hXm : Measurable X := (hmeasF _ hφF).neg

  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  have hbarobj : agentObj S F u φ ℓbar = ((J M u ℓbar + ∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) :
      EReal) := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    rfl
  have hXbot : eExp M.P X ≠ ⊥ := by
    intro hb
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [hbarobj, agentObj_eq F huW hφF (hmeasF _ hφF)] at h1
    change _ ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X at h1
    rw [hb, EReal.add_bot] at h1
    exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hXtop : eExp M.P X ≠ ⊤ := by
    have h1 : eExp M.P X ≤ ((∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_eq_coe_of_ae M.P hτI.neg hτc))
      filter_upwards [hpath, hle] with ω h1 h2
      exact EReal.neg_le_neg_iff.2 (h1 _ h2)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  set r : ℝ := (eExp M.P X).toReal
  have hr : eExp M.P X = (r : EReal) := (EReal.coe_toReal hXtop hXbot).symm

  have hY : ∀ᵐ ω ∂M.P, ((B0.indicator (fun _ => d) ω : ℝ) : EReal) + X ω ≤ -φ (P2 ω) ω := by
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ B0
    · rw [indicator_of_mem hω]
      have hD' := hD ω (hCD ω hω.1.1)
      simp only [hXdef, hP2def, if_pos hω, hB0eq ω hω]
      set x := (φ (ℓbar ω) ω).toReal
      rw [hD'.2.1]
      have h3 := hD'.2.2
      have h4 : -φ (h ω) ω ≤ ((-(x + d) : ℝ) : EReal) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h3
      calc ((d : ℝ) : EReal) + -φ (h ω) ω ≤ ((d : ℝ) : EReal) + ((-(x + d) : ℝ) : EReal) :=
            add_le_add le_rfl h4
        _ = -((x : ℝ) : EReal) := by rw [← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring
    · rw [indicator_of_notMem hω]
      simp only [hXdef, hP2def, if_neg hω, EReal.coe_zero, zero_add, le_refl]
  have hYe : ((d * M.P.real B0 : ℝ) : EReal) + eExp M.P X ≤ eExp M.P (fun ω => -φ (P2 ω) ω) := by
    have h1 := eExp_add_real M.P ((integrable_const d).indicator hB0m) hXm
    rw [integral_indicator_const _ hB0m, smul_eq_mul, mul_comm] at h1
    rw [← h1]; exact eExp_mono_ae M.P hY

  have hJ2 : J M u ℓφ - d / 2 * M.P.real B0 ≤ J M u P2 := by
    have hdiff := J_diff_C M huW (measurable_stop hP2F) hℓφm (C := B0) (ℓ1' := ℓbar) (ℓ2' := ℓφ)
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, B0.indicator (fun _ => -(d / 2)) ω ∂M.P ≤
        ∫ ω, B0.indicator (fun ω => rv M u ℓbar ω - rv M u ℓφ ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hB0m)
        (((integrable_rv M huW hτm).sub (integrable_rv M huW hℓφm)).indicator hB0m) fun ω => ?_
      by_cases hω : ω ∈ B0
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1.1),
          rv_zero u (hCθ ω hω.1.1), hub, hub]
        have := hC1 (ℓφ ω) (ℓbar ω)
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hB0m, smul_eq_mul] at hlow
    linarith
  have hB0null : M.P.real B0 = 0 := by
    have h1 : ((J M u ℓφ - d / 2 * M.P.real B0 : ℝ) : EReal) + (((d * M.P.real B0 : ℝ) : EReal) +
        eExp M.P X) ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X :=
      (add_le_add (EReal.coe_le_coe_iff.2 hJ2) hYe).trans hopt
    rw [hr, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have := measureReal_nonneg (μ := M.P) (s := B0)
    nlinarith
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    have h0 : M.P B0 = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0null
      exact hB0null.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hge] with ω h1 h2 hω
    by_contra hc
    exact h1 ⟨⟨hω, hc⟩, h2⟩

  refine ⟨F, u, hu, ?_⟩
  obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hbarG).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF := hLs.1.1
  have heφ := (outcome_spec (hφ.1.2.2 F u hu)).2
  rw [heφ, hes, payVal_eq M hφF hvW, payVal_eq M hℓsF hvW]
  set ℓφ' : Ω → L.Lvl := fun ω => max (ℓφ ω) (h ω) with hℓφ'def
  have hℓφ'F : IsStopLevel F.F ℓφ' := isStopLevel_max hφF hhF
  have hJφ' : J M M.v ℓφ' = J M M.v ℓφ := integral_congr_ae (by
    filter_upwards [hge] with ω h1; simp only [rv, hℓφ'def, max_eq_left h1])
  set s' : Ω → L.Lvl := fun ω => if ω ∈ Cᶜ then ℓφ' ω else h ω with hs'def
  have hs'F : IsStopLevel F.F s' :=
    isStopLevel_piece2 hhF hℓφ'F hC_h.compl fun ω _ => le_max_right _ _
  have hdiff := J_diff_C M hvW (measurable_stop hs'F) (measurable_stop hℓφ'F) (C := C)
    (ℓ1' := h) (ℓ2' := ℓφ')
    (ae_of_all _ fun ω hω => by simp only [hs'def, if_pos (show ω ∈ Cᶜ from hω)])
    (ae_of_all _ fun ω hω => by simp only [hs'def, if_neg (show ω ∉ Cᶜ from fun h' => h' hω)])
    (ae_of_all _ fun _ _ => rfl)
  have hlow : ∫ ω, C.indicator (fun _ => m0) ω ∂M.P ≤
      ∫ ω, C.indicator (fun ω => rv M M.v h ω - rv M M.v ℓφ' ω) ω ∂M.P := by
    refine integral_mono_ae ((integrable_const _).indicator hCm)
      (((integrable_rv M hvW (measurable_stop hhF)).sub
        (integrable_rv M hvW (measurable_stop hℓφ'F))).indicator hCm) ?_
    filter_upwards [hcont] with ω h1
    by_cases hω : ω ∈ C
    · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero M.v (hCθ ω hω),
        rv_zero M.v (hCθ ω hω)]
      have := hbgap (h ω) (ℓφ' ω) ((h1 hω).trans_le (le_max_left _ _))
      linarith
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  rw [integral_indicator_const _ hCm, smul_eq_mul] at hlow
  rw [hJφ'] at hdiff

  have hs'b : ∀ᵐ ω ∂M.P, s' ω ≤ ℓbar ω := by
    filter_upwards [hle] with ω h1
    by_cases hω : ω ∈ Cᶜ
    · simp only [hs'def, if_pos hω, hℓφ'def]; exact max_le h1 (hhb ω)
    · simp only [hs'def, if_neg hω]; exact hhb ω
  have hopt2 := hLs.1.2 s' hs'F
  rw [agentObj_sandbox F huW hτm hs'F, if_pos hs'b, agentObj_sandbox F huW hτm hℓsF] at hopt2
  have hℓsb : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hc
    rw [if_neg hc] at hopt2
    exact absurd (le_bot_iff.1 hopt2) (EReal.coe_ne_bot _)
  rw [if_pos hℓsb, EReal.coe_le_coe_iff] at hopt2
  have hJu : ∀ t : Ω → L.Lvl, J M u t = ε * J M M.v t := fun t => by
    unfold J
    rw [← integral_const_mul]
    congr 1; funext ω
    simp only [rv, hudef, ind_eq, StatePayoff.comp, Function.comp]
    ring
  rw [hJu, hJu] at hopt2
  have hJ : J M M.v s' ≤ J M M.v ℓs := le_of_mul_le_mul_left hopt2 hεpos
  have hPC : 0 < M.P.real C := ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have := mul_pos hPC hm0
  linarith

theorem flat_of_weakdom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hW : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, outcome S F u (sandbox ℓbar) ≤ outcome S F u φ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hφb : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_measG hφ.1.2.1 hbarG
  have hbm : Measurable[S.G topL] ℓbar := measurable_top_of_stop' hbarG
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, a < ℓbar ω → φ a ω = φ (ℓbar ω) ω := by
    intro a
    set h : Ω → L.Lvl := fun ω => min a (ℓbar ω) with hhdef
    have hh : IsStopLevel S.G h := isStopLevel_min (isStopLevel_const S.G a) hbarG
    have hhb : ∀ ω, h ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := (hφ.1.1.1 a).mono (S.G.mono (le_top' a)) le_rfl
    set D : ℕ → Set Ω := fun k => {ω | a < ℓbar ω} ∩
      {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
      {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine ((?_ : MeasurableSet[S.G topL] {ω | a < ℓbar ω}).inter
        ((hφb (measurableSet_singleton ⊤).compl).inter
          (hφb (measurableSet_singleton ⊥).compl))).inter ?_
      · exact hbm measurableSet_Ioi
      · exact measurableSet_le (Measurable.coe_real_ereal
          (hφb.ereal_toReal.add measurable_const)) hφa
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨F, u, hu, hlt⟩ := outcome_strict hℓbar huniq hp0 hp1 hfin hφ hninf hτf hh hhb
        (hDm k) hpos hk (fun ω hω => by
          have hha : h ω = a := min_eq_left hω.1.1.le
          refine ⟨by rw [hha]; exact hω.1.1, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
          rw [hha]; exact hω.2)
      exact absurd (hW F u hu) (not_le.2 hlt)
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hpath] with ω hω hf hp ha
    by_contra hne
    have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_le_of_ne (hp a ha.le) (Ne.symm hne)
    set x := (φ (ℓbar ω) ω).toReal
    have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
    apply hω
    refine mem_iUnion.2 ?_
    by_cases htop : φ a ω = ⊤
    · exact ⟨0, ⟨⟨ha, hf⟩, by show _ ≤ φ a ω; rw [htop]; exact le_top⟩⟩
    have hbot : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
    set y := (φ a ω).toReal
    have hy : φ a ω = (y : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hy, hx] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    refine ⟨k, ⟨⟨ha, hf⟩, ?_⟩⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev] with ω hω l hl
  rcases eq_or_lt_of_le hl with h | h
  · rw [h]
  · exact hω l h

theorem undom_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hninf, hW, F0, u0, hu0, hstrict⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv

  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hD : SolvesD_v2 S φ := by
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
      refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
      obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
      rw [he]
      exact hℓbar.1.2 _ hL.1.1
    refine h1.trans ((payVal_le_worstD_sandbox hτ).trans ?_)
    exact le_iInf fun F => le_iInf₂ fun u hu =>
      (iInf_le _ F).trans ((iInf₂_le u hu).trans (EReal.coe_le_coe_iff.2 (hW F u hu)))
  have hflat := flat_of_weakdom hℓbar huniq hp0 hp1 hfin hD hninf (fin_bar hℓbar huniq hD hninf hnt) hW
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hD hninf).1
  have hf := fin_bar hℓbar huniq hD hninf hnt
  have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
    filter_upwards [hflat] with ω hω a b hab hb
    rw [hω b hb, hω a (hab.trans hb)]
  have := lemma8_weak hτ hφ hlim hdec hf F0 hu0
  exact absurd this (not_le.2 hstrict)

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

theorem cond_weak_core_top {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) (A : Set Ω)
    (hA_F : MeasurableSet[stopSigma F.F h] A)
    (htopL : ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩) :
    ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (contLStar S F u (sandbox ℓbar) h) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hbel := hbelow F u hu
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hu : M.v.comp g ∈ AgentPrefs M.v := ⟨g, hgm, hgc, rfl⟩
  have hvW := contW_of_principal L M.hv
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  set u := M.v.comp g with hudef
  set ℓφ := lstar S F u φ with hℓφ
  have hL : IsLStar S F u φ ℓφ := isLStar_lstar (hwp F u hu)
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hℓbar F u hu h hh)
  have hφF := hL.1.1
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1

  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  have hρlarg : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ρ ≤ J M u ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
    intro ℓ' h1 h2 h3 h4
    refine hρ.2 ℓ' ⟨h1, h2, fun ℓ'' h5 h6 => (hρ.1.2.2 ℓ'' h5 h6).trans ?_⟩
    rw [agentObj_sandbox F huW hτm hρF, if_pos hρb, agentObj_sandbox F huW hτm h1, if_pos h3]
    exact EReal.coe_le_coe_iff.2 h4

  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'h : ∀ ω, h ω ≤ ρ' ω := fun ω => le_max_right _ _
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])

  set E : Set Ω := {ω | h ω < ℓφ ω} with hEdef
  have hE_h : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hφF
  have hE_φ : MeasurableSet[stopSigma F.F ℓφ] E := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E ∩ {ω | h ω ≤ ℓφ ω} = E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hEdef, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hE_h
  have hρφ : ∀ᵐ ω ∂M.P, ω ∈ E → ρ' ω ≤ ℓφ ω := by
    filter_upwards [htopL] with ω h1 _
    rw [h1]; exact le_top' (ρ' ω)

  set B : Set Ω := A ∩ E with hBdef
  have hB_h : MeasurableSet[stopSigma F.F h] B := hA_F.inter hE_h
  have hB_ρ' : MeasurableSet[stopSigma F.F ρ'] B := stopSigma_mono' hhF hρ'F hρ'h hB_h
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB_h
  set τ : Ω → L.Lvl := fun ω => if ω ∈ B then max (ρ' ω) (ℓφ ω) else ρ' ω with hτdef
  have hτF : IsStopLevel F.F τ := by
    exact isStopLevel_piece2 hρ'F (isStopLevel_max hρ'F hφF) hB_ρ' fun ω _ => le_max_left _ _
  have hτb : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω := by
    filter_upwards [hρ'b, hbel] with ω h1 h2
    by_cases hω : ω ∈ B
    · simp only [hτdef, if_pos hω]; exact max_le h1 h2
    · simp only [hτdef, if_neg hω]; exact h1
  have hstop := stop_bound_gen hτm hgm hgc hρ'F (ae_of_all _ hρ'h) hρ'b
    (fun ℓ' h1 h2 h3 h4 => by
      have := hρlarg ℓ' h1 h2 h3 (by rw [← hJρ']; exact h4)
      filter_upwards [this, hρ'eq] with ω a b; rw [b]; exact a)
    hτF (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ B
      · simp only [hτdef, if_pos hω]; exact le_max_left _ _
      · simp only [hτdef, if_neg hω]; exact le_rfl) hτb
  have hdiff := J_diff_C M hvW (measurable_stop hτF) (measurable_stop hρ'F) (C := B)
    (ℓ1' := ℓφ) (ℓ2' := ρ')
    (ae_of_all _ fun ω hω => by simp only [hτdef, if_neg hω])
    (by filter_upwards [hρφ] with ω h1 hω
        simp only [hτdef, if_pos hω]; exact max_eq_right (h1 hω.2))
    (ae_of_all _ fun _ _ => rfl)
  have hint : ∫ ω, B.indicator (fun ω => rv M M.v ℓφ ω - rv M M.v ρ' ω) ω ∂M.P ≤ 0 := by
    linarith
  rw [integral_indicator hBm, integral_sub (integrable_rv M hvW (measurable_stop hφF)).integrableOn
    (integrable_rv M hvW (measurable_stop hρ'F)).integrableOn] at hint

  have hBφ : MeasurableSet[stopSigma F.F ℓφ] B := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hA_F
    have e : (A ∩ {ω | h ω ≤ ℓφ ω}) ∩ E = B := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hBdef, hEdef]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, le_of_lt h1.2⟩, h1.2⟩⟩
    rw [← e]; exact this.inter hE_φ
  have hBρ : MeasurableSet[stopSigma F.F ρ] (B ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hB_h
  have hBae : (B ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P = ∫ ω in B, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hBφ
  have L2 : ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P = ∫ ω in B, rv M M.v ρ ω ∂M.P := by
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ,
      setIntegral_congr_set hBae]
  have e : ∫ ω in B, rv M M.v ρ ω ∂M.P = ∫ ω in B, rv M M.v ρ' ω ∂M.P :=
    setIntegral_congr_ae hBm (hρ'eq.mono fun ω h1 _ => by simp only [rv, h1])
  show ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P ≤
    ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P
  rw [L1, L2, e]; linarith

open Classical in

open Classical in

theorem cond_strict_top {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hbt : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩)
    (hall : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hhlt : ∀ ω, h ω < ⟨L.top, top_mem L⟩) :
    CondDom S φ (sandbox ℓbar) h (contEvent S φ h) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω := fun F u hu => by
    filter_upwards [hall F u hu, hbt] with ω h1 h2
    rw [h1, h2]
  refine ⟨fun F u hu A hA => cond_weak_core_top hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb
    F u hu A (stopSigma_le_of_le F.finer h _ hA) (hall F u hu), ?_⟩
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := 1
  have hεpos : 0 < ε := one_pos
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  set C : Set Ω := univ ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := MeasurableSet.univ.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1 (@MeasurableSet.univ _ (Filtration.top' S.G))
    (by simp)
  set F : Learning S := revealL S hfin hh hCm
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    filter_upwards [hall F u hu] with ω h1 _
    have e : ℓφ ω = topL := h1
    rw [e]; exact hhlt ω

  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hbarG F u hu h hh)
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  set Q : Set Ω := C ∩ {ω | h ω < ρ' ω} with hQdef
  have hQh : MeasurableSet[stopSigma F.F h] Q := hC_h.inter (lt_mem_stopSigma hfin hhF hρ'F)
  have hQm : MeasurableSet Q := stopSigma_le _ _ _ hQh
  set P3 : Ω → L.Lvl := fun ω => if ω ∈ Qᶜ then ρ' ω else h ω with hP3def
  have hP3F : IsStopLevel F.F P3 :=
    isStopLevel_piece2 hhF hρ'F hQh.compl fun ω _ => le_max_right _ _
  have hJ3 : J M u P3 ≤ J M u ρ := by
    refine hρopt P3 hP3F (ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact le_max_right _ _
      · simp only [hP3def, if_neg hω]; exact le_rfl
    · filter_upwards [hρ'b] with ω h1
      by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact h1
      · simp only [hP3def, if_neg hω]; exact hhb ω
  have hQnull : M.P.real Q = 0 := by
    have hdiff := J_diff_C M huW (measurable_stop hP3F) (measurable_stop hρ'F) (C := Q)
      (ℓ1' := h) (ℓ2' := ρ')
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_pos (show ω ∈ Qᶜ from hω)])
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_neg (show ω ∉ Qᶜ from fun h' => h' hω)])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, Q.indicator (fun _ => ε * m0) ω ∂M.P ≤
        ∫ ω, Q.indicator (fun ω => rv M u h ω - rv M u ρ' ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hQm)
        (((integrable_rv M huW (measurable_stop hhF)).sub
          (integrable_rv M huW (measurable_stop hρ'F))).indicator hQm) fun ω => ?_
      by_cases hω : ω ∈ Q
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1),
          rv_zero u (hCθ ω hω.1), hub, hub]
        have := hbgap (h ω) (ρ' ω) hω.2
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hQm, smul_eq_mul] at hlow
    rw [hJρ'] at hdiff
    have := measureReal_nonneg (μ := M.P) (s := Q)
    have h2 : 0 ≤ ε * m0 := by positivity
    have h3 : M.P.real Q * (ε * m0) ≤ 0 := by linarith
    have h4 : 0 < ε * m0 := by positivity
    nlinarith
  have hρC : ∀ᵐ ω ∂M.P, ω ∈ C → ρ ω = h ω := by
    have h0 : M.P Q = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQnull
      exact hQnull.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hρh, hρ'eq] with ω h1 h2 h3 hω
    have : ¬ h ω < ρ' ω := fun hc => h1 ⟨hω, hc⟩
    rw [← h3]; exact le_antisymm (not_lt.1 this) (le_max_right _ _)

  refine ⟨F, u, hu, univ, MeasurableSet.univ, ?_⟩
  set E' : Set Ω := {ω | h ω < ℓφ ω} with hE'def
  change ∫ ω in univ ∩ E', princRV M F.F ℓφ ω ∂M.P < ∫ ω in univ ∩ E', princRV M F.F ρ ω ∂M.P
  rw [univ_inter]
  have hE'm : MeasurableSet E' := stopSigma_le _ _ _ hE_h
  have hI1 : Integrable (princRV M F.F ℓφ) M.P := integrable_ind_belief M hφF hvW
  have hI2 : Integrable (princRV M F.F ρ) M.P := integrable_ind_belief M hρF hvW
  rw [← integral_inter_add_diff hCm hI1.integrableOn, ← integral_inter_add_diff hCm hI2.integrableOn]

  have hweak := cond_weak_core_top hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb F u hu Cᶜ hC_h.compl
    (hall F u hu)
  have eset : Cᶜ ∩ contEvent S φ h F u = E' \ C := by
    ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, contEvent, mem_setOf_eq, hE'def]
    tauto
  rw [eset] at hweak

  have hE'φ : MeasurableSet[stopSigma F.F ℓφ] E' := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E' ∩ {ω | h ω ≤ ℓφ ω} = E' := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hECφ : MeasurableSet[stopSigma F.F ℓφ] (E' ∩ C) := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hφF hC_h
    have e : E' ∩ (C ∩ {ω | h ω ≤ ℓφ ω}) = E' ∩ C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def]
      exact ⟨fun h2 => ⟨h2.1, h2.2.1⟩, fun h2 => ⟨h2.1, h2.2, le_of_lt h2.1⟩⟩
    rw [← e]; exact hE'φ.inter h1
  have hECh : MeasurableSet[stopSigma F.F h] (E' ∩ C) := hE_h.inter hC_h
  have hECρ : MeasurableSet[stopSigma F.F ρ] ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hECh
  have hECm : MeasurableSet (E' ∩ C) := hE'm.inter hCm
  have hBae : ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] (E' ∩ C : Set Ω) := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in E' ∩ C, princRV M F.F ℓφ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hECφ
  have L2 : ∫ ω in E' ∩ C, princRV M F.F ρ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ρ ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hECρ,
      setIntegral_congr_set hBae]
  have hpt : ∀ᵐ ω ∂M.P, ω ∈ E' ∩ C → rv M M.v ℓφ ω ≤ rv M M.v ρ ω - m0 := by
    filter_upwards [hρC] with ω h1 hω
    rw [rv_zero M.v (hCθ ω hω.2), rv_zero M.v (hCθ ω hω.2), h1 hω.2]
    have := hbgap (h ω) (ℓφ ω) hω.1
    linarith
  have hrvI : ∀ t : Ω → L.Lvl, Measurable t → IntegrableOn (rv M M.v t) (E' ∩ C) M.P :=
    fun t ht => (integrable_rv M hvW ht).integrableOn
  have hstrict1 : ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P ≤
      ∫ ω in E' ∩ C, (rv M M.v ρ ω - m0) ∂M.P :=
    setIntegral_mono_on_ae (hrvI _ hℓφm) ((hrvI _ (measurable_stop hρF)).sub
      (integrable_const m0).integrableOn) hECm hpt
  rw [integral_sub (hrvI _ (measurable_stop hρF)) (integrable_const m0).integrableOn,
    setIntegral_const, smul_eq_mul] at hstrict1
  have hPEC : 0 < M.P.real (E' ∩ C) := by
    have hae : (E' ∩ C : Set Ω) =ᵐ[M.P] C := by
      filter_upwards [hcont] with ω h1
      exact propext ⟨fun h2 => h2.2, fun h2 => ⟨h1 h2, h2⟩⟩
    rw [measureReal_def, measure_congr hae]
    exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have hm0' : 0 < M.P.real (E' ∩ C) * m0 := mul_pos hPEC hm0
  linarith

lemma W_pos {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hT : ¬ ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) :
    M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} ≠ 0 := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have hvW := contW_of_principal L M.hv
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : L.Lvl → Set Ω := fun l => {ω | φ l ω ≠ ⊤} with hRdef
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    (hφ.1.1.1 l) (measurableSet_singleton ⊤).compl
  set s : Ω → L.Lvl := firstHit hfin R with hsdef
  have hs : IsStopLevel S.G s := firstHit_stop hfin hR
  have hsW : ∀ ω, ω ∉ {ω | ∀ l : L.Lvl, φ l ω = ⊤} → φ (s ω) ω ≠ ⊤ := by
    intro ω hω
    simp only [mem_setOf_eq, not_forall] at hω
    obtain ⟨l, hl⟩ := hω
    rcases (firstHit_le_iff hfin R ω (s ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
    · have hsk : s ω ≤ k := (firstHit_le_iff hfin R ω k).2 (Or.inl ⟨k, le_rfl, hkR⟩)
      have : s ω = k := le_antisymm hsk hk
      rw [this]; exact hkR
    · exact absurd hl (hno l)

  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) M.v hvprefs
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ M.v hvprefs ℓG hLG
  have hBm : MeasurableSet {ω | φ (ℓbar ω) ω = ⊤} :=
    phi_stop_measurable hφ.1.2.1 (noInfo S) hbarG (measurableSet_singleton ⊤)
  have hBpos : M.P {ω | φ (ℓbar ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hT; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simpa only [mem_setOf_eq, ne_eq, not_not] using hω
  have hGbot : agentObj S (noInfo S) M.v φ ℓG = ⊥ := by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hBm hBpos ?_
    filter_upwards [hGe] with ω h1 hω
    rw [h1, show φ (ℓbar ω) ω = ⊤ from hω]; exact EReal.sub_top _
  have hsbot : agentObj S (noInfo S) M.v φ s = ⊥ :=
    le_bot_iff.1 ((hLG.1.2 s hs).trans (le_of_eq hGbot))
  intro hW0
  have hfs : ∀ᵐ ω ∂M.P, φ (s ω) ω ≠ ⊤ ∧ φ (s ω) ω ≠ ⊥ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW0, hninf s hs] with ω h1 h2
    exact ⟨hsW ω h1, h2⟩
  have hsI : Integrable (fun ω => (φ (s ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨s, hs⟩)
  have hc : ∀ᵐ ω ∂M.P, -φ (s ω) ω = ((-(φ (s ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hfs] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  rw [agentObj_eq (noInfo S) hvW hs (phi_stop_measurable hφ.1.2.1 (noInfo S) hs),
    eExp_eq_coe_of_ae M.P hsI.neg hc, ← EReal.coe_add] at hsbot
  exact EReal.coe_ne_bot _ hsbot

lemma all_top_of_W {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hW : M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} ≠ 0)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩ := by
  classical
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have e : {ω | ∀ l : L.Lvl, φ l ω = ⊤} = ⋂ l, {ω | φ l ω = ⊤} := by ext; simp
  have hWm : MeasurableSet {ω | ∀ l : L.Lvl, φ l ω = ⊤} := by
    rw [e]
    exact MeasurableSet.iInter fun l =>
      ((hφ.1.1.1 l).mono (S.G.le l) le_rfl) (measurableSet_singleton ⊤)
  have hbot : ∀ ℓ' : Ω → L.Lvl, agentObj S F u φ ℓ' = ⊥ := fun ℓ' => by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hWm hW (ae_of_all _ fun ω hω => ?_)
    rw [show φ (ℓ' ω) ω = ⊤ from hω (ℓ' ω)]; exact EReal.sub_top _
  have hL := isLStar_lstar (hφ.1.2.2 F u hu)
  set cT : Ω → L.Lvl := fun _ => ⟨L.top, top_mem L⟩
  have hopt : IsOpt S F u φ cT :=
    ⟨isStopLevel_const _ _, fun ℓ' _ => by rw [hbot, hbot]⟩
  filter_upwards [hL.2 cT hopt] with ω h1
  exact le_antisymm (le_top' _) h1

theorem case2_not_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hT : ¬ ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤)
    (hbt : ((L.bot : L.Lvl) : ℝ) < L.top) : ¬ TimeConsistent_v2 S φ := by
  intro hTC
  have hW := W_pos hℓbar huniq hfin hφ hninf hT
  have hall : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩ :=
    fun F u hu => all_top_of_W hfin hφ hW F u hu
  have hbtop : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩ := by
    by_contra hc
    exact hT ((fin_bar hℓbar huniq hφ hninf hc).mono fun ω h => h.1)
  have hh : IsStopLevel S.G (fun _ => L.bot) := isStopLevel_const S.G L.bot
  exact (hTC _ hh).2 ⟨sandbox ℓbar, sandbox_inPhi_v2 hℓbar.1.1, sandbox_contWellPosed hℓbar.1.1,
    cond_strict_top hℓbar hp0 hp1 hfin hφ hbtop hall hh (fun ω => bot_le' _)
      (fun _ => show L.bot < (⟨L.top, top_mem L⟩ : L.Lvl) from hbt)⟩

theorem uniq_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hbt : ((L.bot : L.Lvl) : ℝ) < L.top)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hTC : TimeConsistent_v2 S φ) : EquivMech S φ (sandbox ℓbar) := by
  by_cases hfb : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤
  · exact equiv_of_tc hℓbar huniq hp0 hp1 hfin hφ hninf
      (by filter_upwards [hfb, hninf ℓbar hℓbar.1.1] with ω h1 h2 using ⟨h1, h2⟩) hTC
  · exact absurd hTC (case2_not_tc hℓbar huniq hp0 hp1 hfin hφ hninf hfb hbt)

theorem undom_finite2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hninf, hW, F0, u0, hu0, hstrict⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hD : SolvesD_v2 S φ := by
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
      refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
      obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
      rw [he]
      exact hℓbar.1.2 _ hL.1.1
    refine h1.trans ((payVal_le_worstD_sandbox hτ).trans ?_)
    exact le_iInf fun F => le_iInf₂ fun u hu =>
      (iInf_le _ F).trans ((iInf₂_le u hu).trans (EReal.coe_le_coe_iff.2 (hW F u hu)))
  by_cases hfb : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤
  · have hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
      filter_upwards [hfb, hninf ℓbar hτ] with ω h1 h2 using ⟨h1, h2⟩
    have hflat := flat_of_weakdom hℓbar huniq hp0 hp1 hfin hD hninf hτf hW
    have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hD hninf).1
    have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
      filter_upwards [hflat] with ω hω a b hab hb
      rw [hω b hb, hω a (hab.trans hb)]
    exact absurd (lemma8_weak hτ hφ hlim hdec hτf F0 hu0) (not_le.2 hstrict)
  · have hWp := W_pos hℓbar huniq hfin hD hninf hfb
    have hall := all_top_of_W hfin hD hWp F0 u0 hu0
    have hbtop : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩ := by
      by_contra hc
      exact hfb ((fin_bar hℓbar huniq hD hninf hc).mono fun ω h => h.1)
    obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F0 u0 hu0)
    obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hτ).2.2 F0 u0 hu0)
    have h1 : outcome S F0 u0 φ = J M M.v ℓbar := by
      rw [he, payVal_eq M hL.1.1 hvW]
      refine integral_congr_ae ?_
      filter_upwards [hall, hbtop] with ω h1 h2
      simp only [rv, h1, h2]
    have h2 : J M M.v ℓbar ≤ outcome S F0 u0 (sandbox ℓbar) := by
      rw [hes, payVal_eq M hLs.1.1 hvW]; exact sandbox_lower_bound hτ F0 hu0 hLs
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

namespace T3

open Aux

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

lemma ltS {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω < s ω} :=
  RobustTechReg.lt_mem_stopSigma G τ s hτ hs

lemma leS {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω ≤ s ω} := by
  have key : ∀ i, MeasurableSet[G i] ({ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ i}) := by
    intro i
    have e : {ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ i} =
        {ω | min ((τ ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((s ω : L.Lvl) : ℝ) (i : ℝ)} ∩
          {ω | ((τ ω : L.Lvl) : ℝ) ≤ (i : ℝ)} := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : ((τ ω : L.Lvl) : ℝ) ≤ ((s ω : L.Lvl) : ℝ) := h1
        have h2' : ((τ ω : L.Lvl) : ℝ) ≤ (i : ℝ) := h2
        refine ⟨?_, h2'⟩
        rw [min_eq_left h2']; exact le_min h1' h2'
      · rintro ⟨h1, h2⟩
        rw [min_eq_left h2] at h1
        exact ⟨(le_min_iff.1 h1).1, h2⟩
    rw [e]
    have hle : MeasurableSet[G i] {ω | ((τ ω : L.Lvl) : ℝ) ≤ (i : ℝ)} := measurableSet_stop_le hτ i
    exact (measurableSet_le (measurable_min_val' hτ i) (measurable_min_val' hs i)).inter hle
  refine measurableSet_stopSigma_of ?_ key
  have : {ω | τ ω ≤ s ω} = {ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ (⟨L.top, top_mem L⟩ : L.Lvl)} := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h, (show ((τ ω : L.Lvl) : ℝ) ≤ L.top from le_csSup L.isCompact.bddAbove (τ ω).2)⟩, fun h => h.1⟩
  rw [this]
  exact le_iSup_F G _ (key _)

lemma eqS {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω = s ω} := by
  have e : {ω | τ ω = s ω} = {ω | τ ω ≤ s ω} \ {ω | τ ω < s ω} := by
    ext ω; simp only [mem_setOf_eq, mem_diff, not_lt]
    exact ⟨fun h => ⟨h.le, h.symm.le⟩, fun h => le_antisymm h.1 h.2⟩
  rw [e]; exact (leS hτ hs).diff (ltS hτ hs)

lemma sandbox_solvesD {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) :
    SolvesD_v2 S (sandbox ℓbar) := by
  refine ⟨sandbox_inPhi_v2 hℓbar.1.1, fun ψ hψ => ?_⟩
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
    refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
    obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
    rw [he]
    exact hℓbar.1.2 _ hL.1.1
  exact h1.trans (payVal_le_worstD_sandbox hℓbar.1.1)

lemma sandbox_noInfo {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    lstar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u (sandbox ℓbar) =ᵐ[M.P] ℓbar :=
  dualRobust_noInfo_lstar S ℓbar hℓbar huniq _ (sandbox_solvesD hℓbar) u hu _
    (isLStar_lstar ((sandbox_inPhi_v2 hℓbar.1.1).2.2 _ u hu))

theorem cond_noInfo_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {B : Set Ω} (hB : MeasurableSet[stopSigma S.G h] B) (hBle : ∀ ω ∈ B, h ω ≤ ℓbar ω)
    (hineq : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤
      ∫ ω in B, princRV M S.G (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ω ∂M.P) :
    ∀ᵐ ω ∂M.P, ω ∈ B → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  haveI := M.isProb
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set ℓ' := contLStar S G0 u φ h with hℓ'def
  have hρ : IsContLStar S G0 u φ h ℓ' := isContLStar_contLStar (hwp G0 u hu h hh)
  have hρF : IsStopLevel S.G ℓ' := hρ.1.1
  have hρh : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  set ℓ'' : Ω → L.Lvl := fun ω => max (ℓ' ω) (h ω) with hℓ''def
  have hℓ''F : IsStopLevel S.G ℓ'' := isStopLevel_max hρF hh
  have hℓ''eq : ∀ᵐ ω ∂M.P, ℓ'' ω = ℓ' ω := by
    filter_upwards [hρh] with ω h1; exact max_eq_left h1
  set m : Ω → L.Lvl := fun ω => min (h ω) (ℓbar ω) with hmdef
  have hmF : IsStopLevel S.G m := isStopLevel_min hh hτ
  have hBm : MeasurableSet[stopSigma S.G m] B :=
    stopSigma_of_eq_on hh hB fun ω hω => min_eq_left (hBle ω hω)
  set ρ1 : Ω → L.Lvl := fun ω => if ω ∈ Bᶜ then ℓbar ω else m ω with hρ1def
  have hρ1F : IsStopLevel S.G ρ1 :=
    isStopLevel_piece2 hmF hτ hBm.compl fun ω _ => min_le_right _ _
  have hρ1B : ∀ ω ∈ B, ρ1 ω = h ω := fun ω hω => by
    simp only [hρ1def, mem_compl_iff, not_not, if_neg (not_not.2 hω)]
    exact min_eq_left (hBle ω hω)
  have hBρ1 : MeasurableSet[stopSigma S.G ρ1] B := stopSigma_of_eq_on hh hB hρ1B
  set ρ : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ'' ω else ρ1 ω with hρdef
  have hρF' : IsStopLevel S.G ρ :=
    isStopLevel_piece2 hρ1F hℓ''F hBρ1 fun ω hω => by rw [hρ1B ω hω]; exact le_max_right _ _
  have hBmeas : MeasurableSet B := stopSigma_le _ _ _ hB

  have hdiff := J_diff_C M hvW (measurable_stop hρF') (measurable_stop hτ) (C := B)
    (ℓ1' := ℓ'') (ℓ2' := ℓbar)
    (ae_of_all _ fun ω hω => by
      simp only [hρdef, if_neg hω, hρ1def, mem_compl_iff, if_pos hω])
    (ae_of_all _ fun ω hω => by simp only [hρdef, if_pos hω])
    (ae_of_all _ fun _ _ => rfl)
  rw [integral_indicator hBmeas, integral_sub (integrable_rv M hvW (measurable_stop hℓ''F)).integrableOn
    (integrable_rv M hvW (measurable_stop hτ)).integrableOn] at hdiff

  have hBρ' : MeasurableSet[stopSigma S.G ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hh hρF hB
  have hBae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M S.G ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ',
      setIntegral_congr_set hBae]
  have e2 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ'' ω ∂M.P :=
    setIntegral_congr_ae hBmeas (hℓ''eq.mono fun ω h1 _ => by simp only [rv, h1])
  have hge : J M M.v ℓbar ≤ J M M.v ρ := by
    have : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤ ∫ ω in B, rv M M.v ℓ'' ω ∂M.P := by
      rw [← e2, ← L2]; exact hineq
    linarith
  have hρeq := eq_bar_of_opt hℓbar huniq hρF' hge
  filter_upwards [hρeq, hℓ''eq] with ω h1 h2 hω
  simp only [hρdef, if_pos hω] at h1
  rw [← h2]; exact h1

theorem cond_noInfo_cont {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω < ℓbar ω}
  have hB : MeasurableSet[stopSigma S.G h] B := ltS hh hτ
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB
  set ℓs := lstar S G0 u (sandbox ℓbar)
  have hLs : IsLStar S G0 u (sandbox ℓbar) ℓs :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hℓsF : IsStopLevel S.G ℓs := hLs.1.1
  have hseq : ℓs =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h1 := hW G0 u hu B hB
  set E := contEvent S (sandbox ℓbar) h G0 u
  have hBE : (B ∩ E : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hseq] with ω h1
    show (ω ∈ B ∩ {ω | h ω < ℓs ω}) = (ω ∈ B)
    simp only [mem_inter_iff, mem_setOf_eq, B, h1, and_self]
  have hBEs : MeasurableSet[stopSigma S.G ℓs] (B ∩ E) := by
    have := measurableSet_stopSigma_inter_le' hh hℓsF (hB.inter (ltS hh hℓsF))
    have e : B ∩ {ω | h ω < ℓs ω} ∩ {ω | h ω ≤ ℓs ω} = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E, contEvent]
      exact ⟨fun h => ⟨h.1.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2.le⟩⟩
    rwa [e] at this
  have L1 : ∫ ω in B ∩ E, princRV M G0.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [setIntegral_ind_belief M hℓsF hvW hBEs, setIntegral_congr_set hBE]
    exact setIntegral_congr_ae hBm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  rw [L1, setIntegral_congr_set hBE] at h1
  have := cond_noInfo_eq hℓbar huniq hh hwp hu hB (fun ω hω => hω.le) h1
  filter_upwards [this] with ω h2 h3 using h2 h3

theorem cond_noInfo_stop {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω = ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω = ℓbar ω}
  have hB : MeasurableSet[stopSigma S.G h] B := eqS hh hτ
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB
  set ℓs := lstar S G0 u (sandbox ℓbar)
  have hLs : IsLStar S G0 u (sandbox ℓbar) ℓs :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hℓsF : IsStopLevel S.G ℓs := hLs.1.1
  have hseq : ℓs =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h1 := hW G0 u hu B hB
  set E := stopEvent S (sandbox ℓbar) h G0 u
  have hBE : (B ∩ E : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hseq] with ω h1
    show (ω ∈ B ∩ {ω | ℓs ω = h ω}) = (ω ∈ B)
    simp only [mem_inter_iff, mem_setOf_eq, B, h1]
    exact propext ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have hBEs : MeasurableSet[stopSigma S.G ℓs] (B ∩ E) := by
    have hE : MeasurableSet[stopSigma S.G h] E := by
      have := eqS hh hℓsF
      have e : {ω | h ω = ℓs ω} = E := by
        ext ω; simp only [mem_setOf_eq, E, stopEvent]; exact eq_comm
      rwa [e] at this
    have := measurableSet_stopSigma_inter_le' hh hℓsF (hB.inter hE)
    have e : B ∩ E ∩ {ω | h ω ≤ ℓs ω} = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E, stopEvent]
      exact ⟨fun h => h.1, fun h => ⟨h, h.2.symm.le⟩⟩
    rwa [e] at this
  have L1 : ∫ ω in B ∩ E, princRV M G0.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [setIntegral_ind_belief M hℓsF hvW hBEs, setIntegral_congr_set hBE]
    exact setIntegral_congr_ae hBm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  rw [L1, setIntegral_congr_set hBE] at h1
  have := cond_noInfo_eq hℓbar huniq hh hwp hu hB (fun ω hω => hω.le) h1
  filter_upwards [this] with ω h2 h3 using h2 h3

end T3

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

namespace T3

open Aux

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

lemma agentObj_congr {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ) {ℓ1 ℓ2 : Ω → L.Lvl}
    (h1 : IsStopLevel F.F ℓ1) (h2 : IsStopLevel F.F ℓ2) (he : ℓ1 =ᵐ[M.P] ℓ2) :
    agentObj S F u φ ℓ1 = agentObj S F u φ ℓ2 := by
  rw [agentObj_eq F hu h1 (phi_stop_measurable hφp F h1),
    agentObj_eq F hu h2 (phi_stop_measurable hφp F h2)]
  have hJ : J M u ℓ1 = J M u ℓ2 := by
    unfold J; exact integral_congr_ae (he.mono fun ω h => by simp only [rv, h])
  have hE : eExp M.P (fun ω => -φ (ℓ1 ω) ω) = eExp M.P (fun ω => -φ (ℓ2 ω) ω) :=
    eExp_congr_ae M.P (he.mono fun ω h => by simp only [h])
  rw [hJ, hE]

theorem cond_lemma4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hprior : 0 < M.prior) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAR : A ⊆ R)
    (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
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
    fun ℓ hℓ => phi_stop_measurable (F := Gl) hφ.2.1 hℓ
  have hD : ∀ ℓ, IsStopLevel S.G ℓ → Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    fun ℓ hℓ => memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓ, hℓ⟩)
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

  set ℓc := contLStar S Gl u φ h with hℓcdef
  have hρ : IsContLStar S Gl u φ h ℓc := isContLStar_contLStar (hwp Gl u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρ.1.1
  have hℓch : ∀ᵐ ω ∂M.P, h ω ≤ ℓc ω := hρ.1.2.1
  have hK0u := hK0 u hu

  set ℓm : Ω → L.Lvl := fun ω => if ω ∈ R then ℓbar ω else max (ℓc ω) (h ω) with hℓmdef
  have hℓmG : IsStopLevel S.G ℓm :=
    isStopLevel_ite_ge hh hbarG (isStopLevel_max hℓcG hh) hR hRle fun ω _ => le_max_right _ _
  have hℓmh : ∀ ω, h ω ≤ ℓm ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hℓmdef, if_pos hω]; exact hRle ω hω
    · simp only [hℓmdef, if_neg hω]; exact le_max_right _ _
  have hae : ℓm =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓch] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hℓmdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hℓmdef, if_neg hω]; exact max_eq_left h2
  have hobjm : agentObj S Gl u φ ℓm = agentObj S Gl u φ ℓc :=
    agentObj_congr Gl huW hφ.2.1 hℓmG hℓcG hae

  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then s ω else ℓm ω with hℓ'
  have hAm' : MeasurableSet[stopSigma S.G ℓm] A :=
    stopSigma_of_eq_on hbarG hA fun ω hω => by simp only [hℓmdef, if_pos (hAR hω)]
  have hℓ'G : IsStopLevel S.G ℓ' := isStopLevel_piece2 hℓmG hs hAm' fun ω hω => by
    simp only [hℓmdef, if_pos (hAR hω)]; exact (hAs ω hω).le
  have hℓmbar : ∀ ω ∈ A, ℓm ω = ℓbar ω := fun ω hω => by simp only [hℓmdef, if_pos (hAR hω)]
  have hge : agentObj S Gl u φ ℓm ≤ agentObj S Gl u φ ℓ' := by
    by_cases hbot : agentObj S Gl u φ ℓm = ⊥
    · rw [hbot]; exact bot_le
    have htop : ∀ᵐ ω ∂M.P, φ (ℓm ω) ω ≠ ⊤ := by
      by_contra hcon
      have hB : MeasurableSet {ω | φ (ℓm ω) ω = ⊤} := hmeasφ ℓm hℓmG (measurableSet_singleton ⊤)
      have hpos' : M.P {ω | φ (ℓm ω) ω = ⊤} ≠ 0 := by
        rw [ae_iff] at hcon
        simpa only [ne_eq, not_not] using hcon
      apply hbot
      refine eExp_eq_bot_of_ae M.P hB hpos' (ae_of_all _ fun ω hω => ?_)
      rw [Set.mem_ofPred_eq] at hω
      rw [hω]; exact EReal.sub_top _
    have hfin_s : ∀ᵐ ω ∂M.P, φ (ℓm ω) ω ≠ ⊤ ∧ φ (ℓm ω) ω ≠ ⊥ := by
      filter_upwards [htop, hninf ℓm hℓmG] with ω h1 h2 using ⟨h1, h2⟩
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin_s, hsA, hninf s hs] with ω hb ha hn
      by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]; exact ⟨ha hω, hn⟩
      · simp only [hℓ', hω, if_false]; exact hb
    have hUs := integrable_ind_belief M hℓmG huW
    have hU' := integrable_ind_belief M hℓ'G huW
    have e1 : agentObj S Gl u φ ℓm =
        ((J M u ℓm - ∫ ω, (φ (ℓm ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hUs.sub (hD ℓm hℓmG))
        (X := fun ω => ((u.ind (belief M S.G ℓm ω) (ℓm ω) : ℝ) : EReal) - φ (ℓm ω) ω)
        (by filter_upwards [hfin_s] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hUs (hD ℓm hℓmG)]
      congr 2
      exact payVal_eq M hℓmG huW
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
    have hJ : J M u ℓ' - J M u ℓm = α * c1 + c0 := by
      unfold J
      rw [← integral_sub (integrable_rv M huW (measurable_stop hℓ'G))
        (integrable_rv M huW (measurable_stop hℓmG))]
      have : (fun ω => rv M u ℓ' ω - rv M u ℓm ω) = A.indicator (fun ω => α * f1 ω + f0 ω) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, hu_def, rv_kink M.hv hα1 M rfl, rv_kink M.hv hα1 M rfl]
          simp only [hℓ', hω, if_true, hf1, hf0, hℓmbar ω hω]; ring
        · rw [Set.indicator_of_notMem hω]
          simp only [rv, hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm, integral_add ((hf1i.const_mul α).integrableOn) hf0i.integrableOn,
        integral_const_mul]
    have hΦ : ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P - ∫ ω, (φ (ℓm ω) ω).toReal ∂M.P = K := by
      rw [← integral_sub (hD ℓ' hℓ'G) (hD ℓm hℓmG)]
      have : (fun ω => (φ (ℓ' ω) ω).toReal - (φ (ℓm ω) ω).toReal) =
          A.indicator (fun ω => (φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; simp only [hℓ', hω, if_true, hℓmbar ω hω]
        · rw [Set.indicator_of_notMem hω]; simp only [hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm]
    linarith
  have hopt : IsContOpt S Gl u φ h ℓ' := by
    refine ⟨hℓ'G, ae_of_all _ fun ω => ?_, fun ℓ'' h1 h2 => ?_⟩
    · by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]
        exact (hℓmh ω).trans (by rw [hℓmbar ω hω]; exact (hAs ω hω).le)
      · simp only [hℓ', hω, if_false]; exact hℓmh ω
    · exact (hρ.1.2.2 ℓ'' h1 h2).trans (hobjm ▸ hge)
  have hle := hρ.2 ℓ' hopt
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hK0u] with ω h1 h2 hωA
  simp only [hℓ', hωA, if_true] at h1
  have e : ℓc ω = ℓbar ω := h2 (hAR hωA)
  rw [e] at h1
  exact absurd (hAs ω hωA) (not_lt.2 h1)

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma ereal_cases (x : EReal) : x = ⊥ ∨ x = ⊤ ∨ ∃ r : ℝ, x = r := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | top => exact Or.inr (Or.inl rfl)
  | coe r => exact Or.inr (Or.inr ⟨r, rfl⟩)

lemma eExp_indicator_ne_bot (P : Measure Ω) {X : Ω → EReal} (hX : eExp P X ≠ ⊥) (B : Set Ω)
    (hB : MeasurableSet B) : eExp P (B.indicator X) ≠ ⊥ := by
  intro h
  have h1 := eExp_split P X hB
  rw [h, EReal.bot_add] at h1
  exact hX h1

lemma eExp_real_of_ne (P : Measure Ω) {X : Ω → EReal} (h1 : eExp P X ≠ ⊥) (h2 : eExp P X ≠ ⊤) :
    ∃ r : ℝ, eExp P X = (r : EReal) :=
  ⟨(eExp P X).toReal, (EReal.coe_toReal h2 h1).symm⟩

lemma eExp_ne_top_of_lintegral (P : Measure Ω) {X : Ω → EReal}
    (h : ∫⁻ ω, (X ω).toENNReal ∂P ≠ ⊤) : eExp P X ≠ ⊤ := by
  unfold eExp
  split_ifs with hN
  · exact bot_ne_top
  · rw [← ENNReal.ofReal_toReal h]
    simp only [EReal.coe_ennreal_ofReal]
    rw [← ENNReal.ofReal_toReal hN]
    simp only [EReal.coe_ennreal_ofReal]
    rw [← EReal.coe_sub]; exact EReal.coe_ne_top _

lemma eExp_negphi_ne_top {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hninf : NoInfSubsidy S φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) (B : Set Ω)
    (hB : MeasurableSet B) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  haveI := M.isProb
  have hD : Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓ, hℓ⟩)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ENNReal.ofReal |(φ (ℓ ω) ω).toReal| := by
    filter_upwards [hninf ℓ hℓ] with ω hω
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      induction h : φ (ℓ ω) ω using EReal.rec with
      | bot => exact absurd h hω
      | top => simp
      | coe x =>
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
    · rw [indicator_of_notMem hb]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  exact (hD.abs.lintegral_lt_top).ne

lemma contObj_ne_bot {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0) :
    agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h)
      ≠ ⊥ := by
  intro hbot
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρ := isContLStar_contLStar (hwp G0 u hu h hh)
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hopt : IsContOpt S G0 u φ h (fun _ => topL) :=
    ⟨isStopLevel_const S.G topL, ae_of_all _ fun ω => le_top' (h ω),
      fun ℓ' h1 h2 => (hρ.1.2.2 ℓ' h1 h2).trans (le_of_eq hbot) |>.trans bot_le⟩
  have hle := hρ.2 _ hopt
  apply hRtop
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hK0u] with ω h1 h2 hω
  rw [h2 hω.1] at h1
  exact absurd (le_antisymm (le_top' _) h1) (ne_of_lt hω.2)

theorem cond_ge {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : ¬ L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0)
    {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, ω ∈ R →
      ℓbar ω ≤ contLStar S (revealLG S hℓbar.1.1 hCm) u φ h ω := by
  classical
  haveI := M.isProb
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set τ := ℓbar
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  set F : Learning S := revealLG S hτ hCm
  have huW := contW_of_prefs L M.hv hu
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR

  set ℓc := contLStar S G0 u φ h
  have hρc : IsContLStar S G0 u φ h ℓc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρc.1.1
  have hcbot := contObj_ne_bot hwp hh hu hK0u hRtop

  set ℓs := contLStar S F u φ h
  have hρs : IsContLStar S F u φ h ℓs := isContLStar_contLStar (hwp F u hu h hh)
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  set ℓs' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs'F : IsStopLevel F.F ℓs' := isStopLevel_max hℓsF hhF
  have hℓs'eq : ℓs' =ᵐ[M.P] ℓs := by
    filter_upwards [hρs.1.2.1] with ω h1; exact max_eq_left h1
  set ℓc' : Ω → L.Lvl := fun ω => max (ℓc ω) (h ω)
  have hℓc'G : IsStopLevel S.G ℓc' := isStopLevel_max hℓcG hh
  have hℓc'eq : ℓc' =ᵐ[M.P] ℓc := by
    filter_upwards [hρc.1.2.1] with ω h1; exact max_eq_left h1
  obtain ⟨-, -, hminG⟩ := reveal_decompG S hτ hCm hℓs'F
  set m : Ω → L.Lvl := fun ω => min (ℓs' ω) (τ ω)
  set a : Ω → L.Lvl := fun ω => if ω ∈ R then m ω else ℓc' ω with hadef
  set b : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓc' ω with hbdef
  have haG : IsStopLevel S.G a := isStopLevel_ite_ge hh hminG hℓc'G hR
    (fun ω hω => le_min (le_max_right _ _) (hRle ω hω)) fun ω _ => le_max_right _ _
  have hbG : IsStopLevel S.G b := isStopLevel_ite_ge hh hτ hℓc'G hR hRle fun ω _ => le_max_right _ _
  have hbeq : b =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓc'eq] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hbdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hbdef, if_neg hω]; exact h2
  have hah : ∀ ω, h ω ≤ a ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hadef, if_pos hω]; exact le_min (le_max_right _ _) (hRle ω hω)
    · simp only [hadef, if_neg hω]; exact le_max_right _ _
  have hGopt : agentObj S G0 u φ a ≤ agentObj S G0 u φ b := by
    rw [agentObj_congr G0 huW hφ.2.1 hbG hℓcG hbeq]
    exact hρc.1.2.2 a haG (ae_of_all _ hah)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ R then max (ℓs' ω) (τ ω) else ℓs' ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 := isStopLevel_ite_ge hhF (isStopLevel_max hℓs'F hτF) hℓs'F hRF
    (fun ω _ => (le_max_right _ _).trans (le_max_left _ _)) fun ω _ => le_max_right _ _

  set B : Set Ω := R ∩ {ω | ℓs' ω < τ ω} with hBdef
  have hBm : MeasurableSet B := hRm.inter (measurableSet_lt (measurable_stop hℓs'F) (measurable_stop hτ))
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 F h
  have hmeasG : ∀ ℓ', IsStopLevel S.G ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 G0 h

  have hΨc : eExp M.P (Φ ℓc) ≠ ⊥ := by
    intro hb; apply hcbot
    rw [agentObj_eq G0 huW hℓcG (hmeasG _ hℓcG)]
    change ((J M u ℓc : ℝ) : EReal) + eExp M.P (Φ ℓc) = ⊥
    rw [hb, EReal.add_bot]
  have hcfin : ∀ᵐ ω ∂M.P, φ (ℓc ω) ω ≠ ⊤ := by
    have h1 := lintegral_neg_ne_top_of_eExp_ne_bot M.P hΨc
    have h2 := ae_lt_top' ((measurable_ereal_toENNReal.comp (hmeasG _ hℓcG)).aemeasurable)
      (by simp only [Φ, neg_neg] at h1; exact h1)
    filter_upwards [h2] with ω hω htop
    simp only [Function.comp, htop] at hω
    simp at hω
  have hτR : ∀ᵐ ω ∂M.P, ω ∈ R → φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥ := by
    filter_upwards [hcfin, hK0u, hninf τ hτ] with ω h1 h2 h3 hω
    rw [← h2 hω]; exact ⟨h1, h2 hω ▸ h3⟩
  have hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ, hτ⟩)
  set aa : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have haa : eExp M.P (B.indicator (Φ τ)) = (aa : EReal) := by
    have : B.indicator (Φ τ) =ᵐ[M.P] B.indicator (fun ω => ((-(φ (τ ω) ω).toReal : ℝ) : EReal)) := by
      filter_upwards [hτR] with ω hω
      by_cases hb : ω ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal (hω hb.1).1 (hω hb.1).2]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P this]
    exact eExp_indicator_coe M.P hτI.neg (ae_of_all _ fun _ => rfl) hBm

  have hzbot : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊥ := by
    have e : Bᶜ.indicator (Φ b) =ᵐ[M.P] Bᶜ.indicator (Φ ℓc) := by
      filter_upwards [hbeq] with ω hω
      by_cases hb : ω ∈ Bᶜ
      · rw [indicator_of_mem hb, indicator_of_mem hb]; simp only [Φ, hω]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P e]
    exact eExp_indicator_ne_bot M.P hΨc _ hBm.compl
  have hztop : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊤ := eExp_negphi_ne_top hφ hninf hbG _ hBm.compl
  obtain ⟨z, hz⟩ := eExp_real_of_ne M.P hzbot hztop

  have ea1 : B.indicator (Φ a) = B.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hadef, if_pos hb.1, m]; rw [min_eq_left hb.2.le]
    · simp only [indicator_of_notMem hb]
  have ea2 : Bᶜ.indicator (Φ a) = Bᶜ.indicator (Φ b) := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hadef, hbdef, m]
      by_cases hr : ω ∈ R
      · rw [if_pos hr, if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [min_eq_right (not_lt.1 this)]
      · rw [if_neg hr, if_neg hr]
    · simp only [indicator_of_notMem hb]
  have eb1 : B.indicator (Φ b) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hbdef, if_pos hb.1]
    · simp only [indicator_of_notMem hb]
  have e11 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_pos hb.1]; rw [max_eq_right hb.2.le]
    · simp only [indicator_of_notMem hb]
  have e12 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [max_eq_left (not_lt.1 this)]
      · rw [if_neg hr]
    · simp only [indicator_of_notMem hb]
  set x := eExp M.P (B.indicator (Φ ℓs'))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓs'))

  have hJ1 := J_diff_C M huW (measurable_stop hℓ1F) (measurable_stop hℓs'F) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by
      simp only [hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        exact max_eq_left (not_lt.1 this)
      · rw [if_neg hr])
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_pos hb.1]; exact max_eq_right hb.2.le)
    (ae_of_all _ fun _ _ => rfl)
  have hJ2 := J_diff_C M huW (measurable_stop hbG) (measurable_stop haG) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by
      simp only [hadef, hbdef, m]
      by_cases hr : ω ∈ R
      · rw [if_pos hr, if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [min_eq_right (not_lt.1 this)]
      · rw [if_neg hr, if_neg hr])
    (ae_of_all _ fun ω hb => by simp only [hbdef, if_pos hb.1])
    (ae_of_all _ fun ω hb => by simp only [hadef, if_pos hb.1, m]; exact min_eq_left hb.2.le)
  have hJeq : J M u ℓ1 - J M u ℓs' = J M u b - J M u a := by rw [hJ1, hJ2]

  rw [agentObj_eq G0 huW haG (hmeasG _ haG), agentObj_eq G0 huW hbG (hmeasG _ hbG)] at hGopt
  change ((J M u a : ℝ) : EReal) + eExp M.P (Φ a) ≤ ((J M u b : ℝ) : EReal) + eExp M.P (Φ b) at hGopt
  rw [eExp_split M.P (Φ a) hBm, ea1, ea2, hz, eExp_split M.P (Φ b) hBm, eb1, haa, hz] at hGopt
  have hx : ((J M u a : ℝ) : EReal) + x ≤ ((J M u b + aa : ℝ) : EReal) := by
    rw [← add_assoc, ← add_assoc, ereal_add_coe_le_iff, ← EReal.coe_add] at hGopt
    exact hGopt
  have hbetter : agentObj S F u φ ℓs' ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓs'F (hmeasF _ hℓs'F), agentObj_eq F huW hℓ1F (hmeasF _ hℓ1F)]
    change ((J M u ℓs' : ℝ) : EReal) + eExp M.P (Φ ℓs') ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [eExp_split M.P (Φ ℓs') hBm, eExp_split M.P (Φ ℓ1) hBm, e11, e12, haa, ← add_assoc,
      ← add_assoc]
    have key : ((J M u ℓs' : ℝ) : EReal) + x ≤ ((J M u ℓ1 : ℝ) : EReal) + (aa : EReal) := by
      rcases ereal_cases x with hxb | hxt | ⟨xr, hxr⟩
      · rw [hxb, EReal.add_bot]; exact bot_le
      · rw [hxt, EReal.coe_add_top] at hx; exact absurd hx (not_le.2 (EReal.coe_lt_top _))
      · rw [hxr, ← EReal.coe_add] at hx ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at *
        linarith
    exact add_le_add key le_rfl
  have hobj_eq : agentObj S F u φ ℓs' = agentObj S F u φ ℓs :=
    agentObj_congr F huW hφ.2.1 hℓs'F hℓsF hℓs'eq
  have hopt1 : IsContOpt S F u φ h ℓ1 := by
    refine ⟨hℓ1F, ae_of_all _ fun ω => ?_, fun ℓ' h1 h2 => ?_⟩
    · simp only [hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]; exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [if_neg hr]; exact le_max_right _ _
    · exact (hρs.1.2.2 ℓ' h1 h2).trans (hobj_eq ▸ hbetter)
  filter_upwards [hρs.2 ℓ1 hopt1, hℓs'eq] with ω h1 h2 hω
  simp only [hℓ1def, if_pos hω] at h1
  exact (le_max_right _ _).trans h1

lemma eExp_negphi_ne_top_dec {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hninf : NoInfSubsidy S φ) {ℓ s' s'' : Ω → L.Lvl}
    (hs' : IsStopLevel S.G s') (hs'' : IsStopLevel S.G s'') {C : Set Ω}
    (h1 : ∀ ω, ω ∉ C → s' ω = ℓ ω) (h2 : ∀ ω, ω ∈ C → s'' ω = ℓ ω) (B : Set Ω) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  classical
  haveI := M.isProb
  have hD : ∀ t : Ω → L.Lvl, IsStopLevel S.G t → Integrable (fun ω => (φ (t ω) ω).toReal) M.P :=
    fun t ht => memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨t, ht⟩)
  have hm : ∀ t : Ω → L.Lvl, IsStopLevel S.G t → Measurable (fun ω => (φ (t ω) ω).toReal) :=
    fun t ht => measurable_ereal_toReal.comp
      ((phi_stop_meas_G hφ.2.1 ht).mono (S.G.le _) le_rfl)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ENNReal.ofReal |(φ (s' ω) ω).toReal| + ENNReal.ofReal |(φ (s'' ω) ω).toReal| := by
    filter_upwards [hninf s' hs', hninf s'' hs''] with ω hω1 hω2
    have key : ∀ t : L.Lvl, t = ℓ ω → φ t ω ≠ ⊥ →
        (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤ ENNReal.ofReal |(φ t ω).toReal| := by
      intro t ht hb
      subst ht
      by_cases hbB : ω ∈ B
      · rw [indicator_of_mem hbB]
        induction hφl : φ (ℓ ω) ω using EReal.rec with
        | bot => exact absurd hφl hb
        | top => simp
        | coe x =>
          rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
          exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
      · rw [indicator_of_notMem hbB]; simp
    by_cases hC : ω ∈ C
    · exact (key _ (h2 ω hC) hω2).trans le_add_self
    · exact (key _ (h1 ω hC) hω1).trans le_self_add
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_add_left (hm s' hs').abs.ennreal_ofReal]
  exact ENNReal.add_ne_top.2 ⟨((hD s' hs').abs.lintegral_lt_top).ne,
    ((hD s'' hs'').abs.lintegral_lt_top).ne⟩

lemma eExp_bot_of_offC {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {C A : Set Ω} {ℓ s' : Ω → L.Lvl} (hs' : IsStopLevel S.G s') (heq : ∀ ω, ω ∉ C → s' ω = ℓ ω)
    (hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C) (hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0)
    (hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A)
    (h4 : ∫⁻ ω in A, (φ (s' ω) ω).toENNReal ∂M.P = ⊤) :
    eExp M.P (fun ω => -φ (ℓ ω) ω) = ⊥ := by
  classical
  set f : Ω → ℝ≥0∞ := A.indicator (fun ω => (φ (s' ω) ω).toENNReal)
  have hfG : Measurable[S.G ⟨L.top, top_mem L⟩] f :=
    (measurable_ereal_toENNReal.comp (phi_stop_meas_G hφp hs')).indicator hAG
  have hprod := lintegral_mul_xi S hξ hind (le_Mg S hfG) (1 / 2)
  have hfA : ∫⁻ ω, f ω ∂M.P = ⊤ := by
    rw [lintegral_indicator (S.G.le _ _ hAG)]; exact h4
  rw [hfA, ENNReal.top_mul hhalf] at hprod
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

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem cond_core_contra {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hfin : ¬ L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hPr : ∀ (C : Set Ω) (hCm : MeasurableSet C), C ⊆ R → ∀ u ∈ AgentPrefs M.v,
      ∫ ω in R, rv M M.v ℓbar ω ∂M.P ≤
        ∫ ω in R, rv M M.v (contLStar S (revealLG S hℓbar.1.1 hCm) u φ h) ω ∂M.P)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0)
    {n δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hA' : ∀ ω ∈ A', ℓbar ω < s ω ∧ φ (s ω) ω ≤ (n : EReal) ∧ ((-n : ℝ) : EReal) ≤ φ (ℓbar ω) ω ∧
      φ (ℓbar ω) ω ≤ φ (s ω) ω + (n : EReal))
    (hlowA : ∀ᵐ ω ∂M.P, ω ∈ A' → ∀ l : L.Lvl, φ (ℓbar ω) ω ≤ φ l ω + (n : EReal))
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

  set ps : Ω → ℝ := fun ω => (φ (s ω) ω).toReal
  set pt : Ω → ℝ := fun ω => (φ (τ ω) ω).toReal
  have hv' : ∀ ω ∈ A', φ (s ω) ω = ((ps ω : ℝ) : EReal) ∧ φ (τ ω) ω = ((pt ω : ℝ) : EReal) ∧
      ps ω ≤ n ∧ -n ≤ pt ω ∧ pt ω ≤ ps ω + n := fun ω hω =>
    fin_vals (hA' ω hω).2.1 (hA' ω hω).2.2.1 (hA' ω hω).2.2.2
  have hpsm : Measurable[S.G topL] ps := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.2.1 hs)
  have hptm : Measurable[S.G topL] pt := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.2.1 hτ)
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

  obtain ⟨mg, hmg, hgap⟩ := bad_modulus (L := L) M.hv (ε := g1 / 2) (by positivity)
  set κ : ℝ := (2 * C0 + 6 * n + 8) / g1
  have hκ : 0 < κ := div_pos (by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith) hg1
  have hκg : κ * g1 = 2 * C0 + 6 * n + 8 := div_mul_cancel₀ _ hg1.ne'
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
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set F : Learning S := revealLG S hτ hCm
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hsF : IsStopLevel F.F s := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hs i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  have hCR : C ⊆ R := hCA.trans hA'R
  have hRtop : M.P (R ∩ {ω | ((τ ω : L.Lvl) : ℝ) < L.top}) ≠ 0 := by
    have hsub : A' ⊆ R ∩ {ω | ((τ ω : L.Lvl) : ℝ) < L.top} := fun ω hω =>
      ⟨hA'R hω, lt_of_lt_of_le (show ((τ ω : L.Lvl) : ℝ) < (s ω : ℝ) from (hA' ω hω).1)
        (show ((s ω : L.Lvl) : ℝ) ≤ L.top from le_top' (s ω))⟩
    exact fun h0 => hA'pos (measure_mono_null hsub h0)

  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓs
  have hℓF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hℓm := measurable_stop hℓF
  obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, -⟩ := reveal_decompG S hτ hCm hℓF
  have hge : ∀ᵐ ω ∂M.P, ω ∈ R → τ ω ≤ ℓs ω :=
    cond_ge hℓbar hfin hφ hwp hninf hh hu hR hRle (hK0 u hu) hRtop hCm

  have hcbot := contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  set ℓc := contLStar S G0 u φ h with hℓc
  have hℓcF : IsStopLevel F.F ℓc :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρc.1.1 i)
  have hobjge : agentObj S F u φ ℓc ≤ agentObj S F u φ ℓs := hρs.1.2.2 ℓc hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ ℓc = agentObj S G0 u φ ℓc := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓF (hmeasF _ hℓF), hbot, EReal.add_bot] at hobjge
    exact hcbot (le_bot_iff.1 hobjge)

  have hRτ : MeasurableSet[stopSigma S.G τ] R := by
    have := measurableSet_stopSigma_inter_le' hh hτ hR
    have e : R ∩ {ω | h ω ≤ τ ω} = R := inter_eq_left.2 fun ω hω => hRle ω hω
    rwa [e] at this
  set A0 : Set Ω := R ∩ {ω | τ ω < s' ω} with hA0def
  have hA0 : MeasurableSet[stopSigma S.G τ] A0 := hRτ.inter (ltS hτ hs'G)
  have hP0 : M.P A0 = 0 := by
    by_contra hpos
    have h4 := cond_lemma4 hℓbar hp0 hφ hwp hninf hh hR hRle hK0 hs'G hA0 inter_subset_left
      (fun ω hω => hω.2) hpos
    have hA0G : MeasurableSet[S.G topL] A0 := by
      have := measurableSet_stopSigma_inter hτ hA0 topL
      rwa [show {ω | τ ω ≤ topL} = univ from eq_univ_of_forall fun ω => le_top' (τ ω),
        inter_univ] at this
    exact hΨℓ (eExp_bot_of_offC hφ.2.1 hξm hind hs'G hs'eq hN hhalf hA0G h4)
  have hoff : ∀ᵐ ω ∂M.P, ω ∈ R → ω ∉ C → ℓs ω = τ ω := by
    rw [measure_eq_zero_iff_ae_notMem] at hP0
    filter_upwards [hP0, hge] with ω h1 h2 hωR hω
    have := hs'eq ω hω
    simp only [A0, mem_inter_iff, mem_setOf_eq, not_and, not_lt] at h1
    exact le_antisymm (this ▸ h1 hωR) (h2 hωR)

  set σ : Ω → L.Lvl := fun ω => max (s'' ω) (τ ω)
  have hσG : IsStopLevel S.G σ := isStopLevel_max hs''G hτ
  have hσm := measurable_stop hσG
  have hon : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = σ ω := by
    filter_upwards [hge] with ω h' hω
    have := hs''eq ω hω
    simp only [σ]; rw [this, max_eq_left (this ▸ h' (hCR hω))]
  have hσge : ∀ ω, τ ω ≤ σ ω := fun ω => le_max_right _ _
  set H : Set Ω := {ω | g1 / 2 ≤ M.v.good (σ ω) - M.v.good (τ ω)}
  have hHG : MeasurableSet[S.G topL] H := measurableSet_le measurable_const
    ((measurable_comp_lvl (measurable_stop_G hσG) hvW.1).sub
      (measurable_comp_lvl (measurable_stop_G hτ) hvW.1))
  have hAH : MeasurableSet (A' ∩ H) := hA'm.inter (hGm _ hHG)
  have hC0n : 0 ≤ C0 := by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith
  have hsMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] s :=
    (measurable_stop_G hs).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hτMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] τ :=
    (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hσMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] σ :=
    (measurable_stop_G hσG).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

  set ℓs'' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs''F : IsStopLevel F.F ℓs'' := isStopLevel_max hℓF hhF
  set Q : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓs'' ω
  have hQF : IsStopLevel F.F Q :=
    isStopLevel_ite_ge hhF hτF hℓs''F hRF hRle fun ω _ => le_max_right _ _
  set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then s ω else Q ω
  have hP1F : IsStopLevel F.F P1 := by
    refine isStopLevel_iff.2 fun l => ?_
    have hQl : RevealSet S τ C l {ω | Q ω ≤ l} := measurableSet_stop_le hQF l
    obtain ⟨B1, B2, hB1, hB2, e⟩ := hQl
    show RevealSet S τ C l {ω | P1 ω ≤ l}
    refine ⟨{ω | s ω ≤ l}, B2, measurableSet_stop_le hs l, hB2, fun ω => ?_⟩
    have eω := e ω
    simp only [mem_setOf_eq] at eω
    simp only [mem_setOf_eq, P1]
    by_cases hc : ω ∈ C
    · have hlt := (hA' ω (hCA hc)).1
      have hQ : Q ω = τ ω := by simp only [Q, if_pos (hCR hc)]
      rw [if_pos hc]; rw [hQ] at eω
      by_cases ht : τ ω ≤ l
      · tauto
      · constructor
        · intro h'; exact absurd (hlt.le.trans h') ht
        · rintro (⟨⟨_, h'⟩, _⟩ | ⟨_, hb⟩)
          · exact absurd h' ht
          · exact absurd (eω.2 (Or.inr ⟨fun hh' => ht hh'.2, hb⟩)) ht
    · rw [if_neg hc, eω]; tauto
  have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := ae_of_all _ fun ω => by
    simp only [P1, Q, ℓs'']
    split_ifs with h1 h2
    · exact (hRle ω (hCR h1)).trans (hA' ω (hCA h1)).1.le
    · exact hRle ω h2
    · exact le_max_right _ _
  have hP1off : ∀ᵐ ω ∂M.P, ω ∉ C → P1 ω = ℓs ω := by
    filter_upwards [hoff, hℓh] with ω h1 h2 hc
    simp only [P1, Q, ℓs'', if_neg hc]
    by_cases hR' : ω ∈ R
    · rw [if_pos hR', h1 hR' hc]
    · rw [if_neg hR', max_eq_left h2]
  have hopt := hρs.1.2.2 P1 hP1F hP1h
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓF (hmeasF _ hℓF)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
  have e2 : Cᶜ.indicator (Φ P1) =ᵐ[M.P] Cᶜ.indicator (Φ ℓs) := by
    filter_upwards [hP1off] with ω h1
    by_cases hc : ω ∈ Cᶜ
    · rw [indicator_of_mem hc, indicator_of_mem hc]; simp only [Φ]; rw [h1 hc]
    · rw [indicator_of_notMem hc, indicator_of_notMem hc]
  obtain ⟨b, hb⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
    (eExp_negphi_ne_top_dec hφ hninf hs'G hs''G hs'eq hs''eq Cᶜ)
  have e1 : C.indicator (Φ P1) = C.indicator (Φ s) := by
    funext ω; by_cases h' : ω ∈ C
    · simp only [indicator_of_mem h', Φ, P1, if_pos h']
    · simp only [indicator_of_notMem h']
  set x : ℝ := ∫ ω, C.indicator (fun ω => -ps' ω) ω ∂M.P
  have hx : eExp M.P (C.indicator (Φ s)) = (x : EReal) := by
    refine eExp_eq_coe_of_ae M.P (hps'I.neg.indicator hCm) (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ C
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ, ps', indicator_of_mem (hCA h')]
      rw [(hv' ω (hCA h')).1, EReal.coe_neg]
    · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
  set y : ℝ := ∫ ω, C.indicator (fun _ => 2 * n) ω ∂M.P
  have hy : eExp M.P (C.indicator (Φ ℓs)) ≤ (y : EReal) := by
    rw [← eExp_indicator_coe M.P (integrable_const (2 * n)) (X := fun _ => ((2 * n : ℝ) : EReal))
      (ae_of_all _ fun _ => rfl) hCm]
    refine eExp_mono_ae M.P ?_
    filter_upwards [hon, hlowA] with ω hω hlo
    by_cases h' : ω ∈ C
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ]; rw [hω h']
      exact neg_le_two (hA' ω (hCA h')).2.2.1 (hlo (hCA h') (σ ω))
    · rw [indicator_of_notMem h', indicator_of_notMem h']
  rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, e1, hx, eExp_congr_ae M.P e2, hb] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((x : EReal) + (b : EReal)) ≤
      ((J M u ℓs : ℝ) : EReal) + ((y : EReal) + (b : EReal)) :=
    hopt.trans (add_le_add le_rfl (add_le_add hy le_rfl))
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJu := J_diff_C M huW (measurable_stop hP1F) hℓm (ℓ1' := s) (ℓ2' := σ) (C := C)
    hP1off (ae_of_all _ fun ω hc => by simp only [P1, if_pos hc]) hon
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
  have hαη' : η * α = κ := by rw [mul_comm]; exact hαη
  have hlow : ∀ ω, (κ / 2) * f1 ω - κ * C1 / 2 * f2 ω - (κ * (g1 / 2) + C0 + 3 * n) / 2 * f3 ω ≤
      A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω) ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · have hi0 : 0 ≤ f2 ω := by
        by_cases hH : ω ∈ A' ∩ H
        · simp only [f2, indicator_of_mem hH, Pi.one_apply, zero_le_one]
        · simp only [f2, indicator_of_notMem hH, le_refl]
      have hk1 : M.v.good (σ ω) - M.v.good (τ ω) ≤ g1 / 2 + C1 * f2 ω := by
        by_cases hH : ω ∈ H
        · simp only [f2, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩), Pi.one_apply, mul_one]
          have := hC1 (σ ω) (τ ω); linarith [hg1]
        · simp only [f2, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2), mul_zero,
            add_zero]
          simp only [H, mem_setOf_eq, not_le] at hH; linarith
      simp only [f1, f3, indicator_of_mem hA, hfun, hrvu, Pi.one_apply]
      exact agent_pt2 (M.θ_binary ω) hαη' hκ.le hηpos.le hη1 hn hC0n hC1pos.le hi0
        (by linarith [hg1]) hk1 (hC0 _ _)
    · simp only [f1, f2, f3, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hlowI : ∫ ω, ((κ / 2) * f1 ω - κ * C1 / 2 * f2 ω - (κ * (g1 / 2) + C0 + 3 * n) / 2 * f3 ω) ∂M.P =
      (κ / 2) * g1 - κ * C1 / 2 * M.P.real (A' ∩ H) - (κ * (g1 / 2) + C0 + 3 * n) / 2 * M.P.real A' := by
    have e1 := integral_sub ((hf1I.const_mul (κ / 2)).sub (hf2I.const_mul (κ * C1 / 2)))
      (hf3I.const_mul ((κ * (g1 / 2) + C0 + 3 * n) / 2))
    have e2 := integral_sub (hf1I.const_mul (κ / 2)) (hf2I.const_mul (κ * C1 / 2))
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
  have hkg : κ / 2 * g1 = C0 + 3 * n + 4 := by
    have : κ / 2 * g1 = κ * g1 / 2 := by ring
    rw [this, hκg]; ring
  have hkg2 : κ * (g1 / 2) = C0 + 3 * n + 4 := by
    have : κ * (g1 / 2) = κ * g1 / 2 := by ring
    rw [this, hκg]; ring
  have hc3 : (κ * (g1 / 2) + C0 + 3 * n) / 2 * M.P.real A' ≤ (κ * (g1 / 2) + C0 + 3 * n) / 2 :=
    mul_le_of_le_one_right (by rw [hkg2]; linarith) hPA
  have hPH : 1 ≤ κ * C1 * M.P.real (A' ∩ H) := by
    have : κ * C1 / 2 * M.P.real (A' ∩ H) = κ * C1 * M.P.real (A' ∩ H) / 2 := by ring
    rw [hkg2] at hc3 hag2
    linarith
  have hp0le : p0 ≤ M.P.real (A' ∩ H) := by
    rw [div_le_iff₀ (mul_pos hκ hC1pos)]; linarith

  set gfun : Ω → ℝ := fun ω => rv M M.v σ ω - rv M M.v τ ω
  set ℓR : Ω → L.Lvl := fun ω => if ω ∈ R then ℓs ω else τ ω
  have hℓRm : Measurable ℓR := Measurable.ite hRm hℓm hτm
  have hJv := J_diff_C M hvW hℓRm hτm (ℓ1' := σ) (ℓ2' := τ) (C := C)
    (by
      filter_upwards [hoff] with ω h1 hc
      simp only [ℓR]
      split_ifs with hR'
      · exact h1 hR' hc
      · rfl)
    (by filter_upwards [hon] with ω h1 hc; simp only [ℓR, if_pos (hCR hc)]; exact h1 hc)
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
      refine principal_pt2 (M.θ_binary ω) hηpos.le hC1pos.le (hC1 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl ⟨by simp only [f4, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩)],
          hgap (τ ω) (σ ω) (hσge ω) hH⟩
      · exact Or.inr ⟨by simp only [f4, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)],
          bad_le M.hv (hσge ω)⟩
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
  have hpv : J M M.v τ ≤ J M M.v ℓR := by
    have h1 := hPr C hCm hCR u hu
    unfold J
    rw [← integral_add_compl hRm (integrable_rv M hvW hτm),
      ← integral_add_compl hRm (integrable_rv M hvW hℓRm)]
    have e1 : ∫ ω in R, rv M M.v ℓR ω ∂M.P = ∫ ω in R, rv M M.v ℓs ω ∂M.P :=
      setIntegral_congr_fun hRm fun ω hω => by simp only [rv, ℓR, if_pos hω]
    have e2 : ∫ ω in Rᶜ, rv M M.v ℓR ω ∂M.P = ∫ ω in Rᶜ, rv M M.v τ ω ∂M.P :=
      setIntegral_congr_fun hRm.compl fun ω hω => by simp only [rv, ℓR, if_neg hω]
    rw [e1, e2]; linarith
  have m1 : (mg / 2) * (δ * M.P.real (A' ∩ H)) ≤ (mg / 2) * ∫ ω in A' ∩ H, (1 - M.θ ω) ∂M.P :=
    mul_le_mul_of_nonneg_left hqH (by positivity)
  have m2 : (mg / 2) * δ * p0 ≤ (mg / 2) * δ * M.P.real (A' ∩ H) :=
    mul_le_mul_of_nonneg_left hp0le (by positivity)
  have m3 : η * C1 / 2 * M.P.real A' ≤ η * C1 / 2 :=
    mul_le_of_le_one_right (by positivity) hPA
  linarith

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma stopSigma_Gtop {G : Filtration L.Lvl m0} {h : Ω → L.Lvl} (hh : IsStopLevel G h) {R : Set Ω}
    (hR : MeasurableSet[stopSigma G h] R) : MeasurableSet[G ⟨L.top, top_mem L⟩] R := by
  have := measurableSet_stopSigma_inter hh hR ⟨L.top, top_mem L⟩
  rwa [show {ω | h ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' (h ω),
    inter_univ] at this

lemma cond_fin_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0) :
    ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≠ ⊤ := by
  classical
  by_contra hcon
  have hcbot := contObj_ne_bot hwp hh hu hK0u hRtop
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  set ℓc := contLStar S G0 u φ h
  have hB : MeasurableSet {ω | φ (ℓc ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 G0 hρc.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓc ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hK0u) h0)
    simp only [mem_setOf_eq, _root_.not_imp, ne_eq, not_not] at hω
    by_cases he : ℓc ω = ℓbar ω
    · right; show φ (ℓc ω) ω = ⊤; rw [he]; exact hω.2
    · left; simp only [mem_setOf_eq, _root_.not_imp]; exact ⟨hω.1, he⟩
  apply hcbot
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

theorem cond_limit_pathwise {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : ¬ L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hPr : ∀ (C : Set Ω) (hCm : MeasurableSet C), C ⊆ R → ∀ u ∈ AgentPrefs M.v,
      ∫ ω in R, rv M M.v ℓbar ω ∂M.P ≤
        ∫ ω in R, rv M M.v (contLStar S (revealLG S hℓbar.1.1 hCm) u φ h) ω ∂M.P)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ω ∈ R → ℓbar ω < s ω → φ (s ω) ω = ⊤ := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_contra hcon
  set B : Set Ω := {ω | ω ∈ R ∧ ℓbar ω < s ω ∧ φ (s ω) ω ≠ ⊤}
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, _root_.not_imp] at hω
    exact hω
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0 := by
    have hsub : B ⊆ R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top} := fun ω hω =>
      ⟨hω.1, lt_of_lt_of_le (show ((ℓbar ω : L.Lvl) : ℝ) < (s ω : ℝ) from hω.2.1)
        (show ((s ω : L.Lvl) : ℝ) ≤ L.top from le_top' (s ω))⟩
    exact fun h0 => hBpos (measure_mono_null hsub h0)
  have hτf := cond_fin_bar hφ hwp hh hu1 (hK0 _ hu1) hRtop
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hτG := measurable_stop_G hℓbar.1.1
  have hsG := measurable_stop_G hs
  have hφs := phi_stop_meas_G hφ.2.1 hs
  have hφτ := phi_stop_meas_G hφ.2.1 hℓbar.1.1
  have hφl : ∀ l : L.Lvl, Measurable[S.G topL] (fun ω => φ l ω) := fun l =>
    phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G l)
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

  have hprog := hφ.2.1
  have hlsc := hφ.1.2.1
  set c : ℕ → EReal := fun k => ((-((k : ℝ) + 1) : ℝ) : EReal) with hc
  have hdeb : ∀ k : ℕ, ∃ sk : Ω → L.Lvl, IsStopLevel S.G sk ∧ ∀ᵐ ω ∂M.P,
      (∀ l, (l, ω) ∈ {p : L.Lvl × Ω | φ p.1 p.2 ≤ c k} →
        (sk ω, ω) ∈ {p : L.Lvl × Ω | φ p.1 p.2 ≤ c k} ∧ sk ω ≤ l) := fun k =>
    debut_stop hfin S.G S.G_rc M.P _ (le_prog hprog (c k)) (le_closed hlsc (c k))
  choose sk hsk hskp using hdeb
  have hskm : ∀ k, Measurable[S.G topL] (fun ω => φ (sk k ω) ω) := fun k =>
    phi_stop_meas_G hφ.2.1 (hsk k)

  set A : ℕ → Set Ω := fun k => B ∩ {ω | φ (s ω) ω ≤ (((k : ℝ)) : EReal)} ∩
    {ω | c k ≤ φ (s ω) ω} ∩
    {ω | ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω} ∩ {ω | φ (ℓbar ω) ω ≤ (((k : ℝ)) : EReal)} ∩
    {ω | ¬ φ (sk k ω) ω ≤ c k} ∩
    {ω | q ω ≤ 1 - 1 / ((k : ℝ) + 1)}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    exact ((((((hRG.inter ((measurableSet_lt hτG hsG).inter (hφs (measurableSet_singleton ⊤).compl))).inter
      (measurableSet_le hφs measurable_const)).inter (measurableSet_le measurable_const hφs)).inter
      (measurableSet_le measurable_const hφτ)).inter (measurableSet_le hφτ measurable_const)).inter
      ((measurableSet_le (hskm k) measurable_const).compl)).inter
      (measurableSet_le hqm measurable_const)
  have hnb := noBot_path hfin hprog hlsc hninf
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ k, ω ∈ A k := by
    filter_upwards [hτf, hnb, hq1, hninf ℓbar hℓbar.1.1] with ω hτ0 hl hq hτb hB
    have hτ : φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := ⟨hτ0 hB.1, hτb⟩
    obtain ⟨hRω, hlt, hst⟩ := hB
    obtain ⟨k0, hk0⟩ := lsc_bdd_below (hlsc ω) hl
    set a := (φ (s ω) ω).toReal
    set t := (φ (ℓbar ω) ω).toReal
    obtain ⟨k, hk⟩ := exists_nat_ge (|a| + |t| + (k0 : ℝ) + 1 / (1 - q ω))
    have h1q : 0 < 1 - q ω := by linarith
    have hdq : 0 ≤ 1 / (1 - q ω) := by positivity
    have ha := le_abs_self a
    have ht := neg_abs_le t
    have ht' := le_abs_self t
    have hk0' : (k0 : ℝ) ≤ k := by linarith [abs_nonneg a, abs_nonneg t]
    have hτe : φ (ℓbar ω) ω = (t : EReal) := (EReal.coe_toReal hτ.1 hτ.2).symm
    have hlow : ∀ l, c k < φ l ω := fun l => by
      refine lt_of_le_of_lt ?_ (hk0 l)
      simp only [c, EReal.coe_le_coe_iff]; linarith
    refine ⟨k, ⟨⟨⟨⟨⟨⟨hRω, hlt, hst⟩, ?_⟩, (hlow (s ω)).le⟩, ?_⟩, ?_⟩, not_le.2 (hlow (sk k ω))⟩, ?_⟩
    · show φ (s ω) ω ≤ (((k : ℝ)) : EReal)
      refine (EReal.le_coe_toReal hst).trans ?_
      rw [EReal.coe_le_coe_iff]; linarith [abs_nonneg t]
    · show ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
      rw [hτe, EReal.coe_le_coe_iff]; linarith [abs_nonneg a]
    · show φ (ℓbar ω) ω ≤ (((k : ℝ)) : EReal)
      rw [hτe, EReal.coe_le_coe_iff]; linarith [abs_nonneg a]
    · show q ω ≤ 1 - 1 / ((k : ℝ) + 1)
      have hk1 : 1 / (1 - q ω) ≤ k := by
        linarith [abs_nonneg a, abs_nonneg t, (Nat.cast_nonneg k0 : (0:ℝ) ≤ k0)]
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
  have hkey : ∀ x y : ℝ, x ≤ (k : ℝ) → -((k : ℝ) + 1) ≤ y → x ≤ y + (2 * (k : ℝ) + 1) := by
    intro x y hx hy; linarith
  refine cond_core_contra hℓbar hp0 hfin hφ hwp hninf hh hR hRle hK0 hPr hs (hAG k)
    (fun ω hω => hω.1.1.1.1.1.1.1) hk (n := 2 * (k : ℝ) + 1)
    (δ := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity) ?_ ?_ ?_
  · intro ω hω
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hlt, hst⟩, h1⟩, h1'⟩, h2⟩, h2'⟩, _⟩, _⟩ := hω
    have hsb : φ (s ω) ω ≠ ⊥ := ne_bot_of_le_ne_bot (by simp only [c]; exact EReal.coe_ne_bot _) h1'
    have hse : φ (s ω) ω = (((φ (s ω) ω).toReal : ℝ) : EReal) := (EReal.coe_toReal hst hsb).symm
    refine ⟨hlt, h1.trans (EReal.coe_le_coe_iff.2 (by linarith)), le_trans ?_ h2, ?_⟩
    · rw [EReal.coe_le_coe_iff]; linarith
    · have hτb : φ (ℓbar ω) ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2
      have hτt : φ (ℓbar ω) ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2'
      rw [← EReal.coe_toReal hτt hτb, hse, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine hkey _ _ ?_ ?_
      · have h3 : φ (ℓbar ω) ω ≤ (((k : ℝ)) : EReal) := h2'
        rw [← EReal.coe_toReal hτt hτb, EReal.coe_le_coe_iff] at h3; exact h3
      · have h3 : c k ≤ φ (s ω) ω := h1'
        rw [hse] at h3; simp only [c, EReal.coe_le_coe_iff] at h3; exact h3
  · filter_upwards [hskp k] with ω hω hA l
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h2⟩, h2'⟩, hnk⟩, _⟩ := hA
    have hlt : c k < φ l ω := by
      by_contra hcon
      exact hnk (hω l (not_lt.1 hcon)).1
    have hτb : φ (ℓbar ω) ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2
    have hτt : φ (ℓbar ω) ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2'
    by_cases hlt' : φ l ω = ⊤
    · rw [hlt', EReal.top_add_coe]; exact le_top
    · have hlb : φ l ω ≠ ⊥ := ne_bot_of_gt hlt
      rw [← EReal.coe_toReal hτt hτb, ← EReal.coe_toReal hlt' hlb, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      refine hkey _ _ ?_ ?_
      · have h3 : φ (ℓbar ω) ω ≤ (((k : ℝ)) : EReal) := h2'
        rw [← EReal.coe_toReal hτt hτb, EReal.coe_le_coe_iff] at h3; exact h3
      · have := hlt.le; rw [← EReal.coe_toReal hlt' hlb] at this
        simp only [c, EReal.coe_le_coe_iff] at this; exact this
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

lemma sandbox_reveal {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) {C : Set Ω} (hCm : MeasurableSet C)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    lstar S (revealLG S hℓbar.1.1 hCm) u (sandbox ℓbar) =ᵐ[M.P] ℓbar := by
  classical
  haveI := M.isProb
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set F : Learning S := revealLG S hτ hCm
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hτm : Measurable ℓbar := measurable_stop hτ
  have hLF : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar)
  have hℓF : IsStopLevel F.F ℓs := hLF.1.1
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hle : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    have h1 := hLF.1.2 ℓbar hτF
    rw [agentObj_sandbox F huW hτm hτF, if_pos (ae_of_all _ fun _ => le_rfl),
      agentObj_sandbox F huW hτm hℓF] at h1
    by_contra hc
    rw [if_neg hc] at h1
    exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))
  obtain ⟨-, -, hminG⟩ := reveal_decompG S hτ hCm hℓF
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (ℓbar ω)
  have hme : m =ᵐ[M.P] ℓs := hle.mono fun ω h => min_eq_left h
  have hLG : IsLStar S G0 u (sandbox ℓbar) (lstar S G0 u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hGe : lstar S G0 u (sandbox ℓbar) =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h2 := hLG.1.2 m hminG
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := ae_of_all _ fun ω => min_le_right _ _
  rw [agentObj_sandbox G0 huW hτm hminG, if_pos hmle, agentObj_sandbox G0 huW hτm hLG.1.1,
    if_pos (hGe.mono fun ω h => h.le)] at h2
  have eJ1 : J M u (lstar S G0 u (sandbox ℓbar)) = J M u ℓbar :=
    integral_congr_ae (hGe.mono fun ω h => by simp only [rv, h])
  have eJ2 : J M u m = J M u ℓs := integral_congr_ae (hme.mono fun ω h => by simp only [rv, h])
  rw [eJ1, eJ2, EReal.coe_le_coe_iff] at h2
  have hopt : IsOpt S F u (sandbox ℓbar) ℓbar := by
    refine ⟨hτF, fun ℓ' hℓ' => (hLF.1.2 ℓ' hℓ').trans ?_⟩
    rw [agentObj_sandbox F huW hτm hℓF, if_pos hle, agentObj_sandbox F huW hτm hτF,
      if_pos (ae_of_all _ fun _ => le_rfl)]
    exact EReal.coe_le_coe_iff.2 h2
  filter_upwards [hle, hLF.2 ℓbar hopt] with ω h1 h3 using le_antisymm h1 h3

lemma cond_pr {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    {E : Learning S → StatePayoff → Set Ω} (hW : CondWeakDom S (sandbox ℓbar) φ h E)
    {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R) (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hRE : ∀ (F : Learning S) (u : StatePayoff), lstar S F u (sandbox ℓbar) =ᵐ[M.P] ℓbar →
      (R ∩ E F u : Set Ω) =ᵐ[M.P] R) :
    ∀ (C : Set Ω) (hCm : MeasurableSet C), C ⊆ R → ∀ u ∈ AgentPrefs M.v,
      ∫ ω in R, rv M M.v ℓbar ω ∂M.P ≤
        ∫ ω in R, rv M M.v (contLStar S (revealLG S hℓbar.1.1 hCm) u φ h) ω ∂M.P := by
  intro C hCm _ u hu
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set F : Learning S := revealLG S hℓbar.1.1 hCm
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hseq := sandbox_reveal hℓbar huniq hfin hCm hu
  have hLs : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hℓbar.1.1).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hℓbF : IsStopLevel F.F ℓb := hLs.1.1
  have hhF : IsStopLevel F.F h :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have h1 := hW F u hu R hR
  have hRE' := hRE F u hseq
  rw [setIntegral_congr_set hRE', setIntegral_congr_set hRE'] at h1
  have hB1 : MeasurableSet[stopSigma F.F ℓb] (R ∩ {ω | h ω ≤ ℓb ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓbF hRF
  have hB1ae : (R ∩ {ω | h ω ≤ ℓb ω} : Set Ω) =ᵐ[M.P] R := by
    filter_upwards [hseq] with ω h1
    refine propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, ?_⟩⟩
    show h ω ≤ ℓb ω
    rw [h1]; exact hRle ω h2
  have L1 : ∫ ω in R, princRV M F.F ℓb ω ∂M.P = ∫ ω in R, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB1ae, setIntegral_ind_belief M hℓbF hvW hB1,
      setIntegral_congr_set hB1ae]
    exact setIntegral_congr_ae hRm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h
  have hB2 : MeasurableSet[stopSigma F.F ℓs] (R ∩ {ω | h ω ≤ ℓs ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρ.1.1 hRF
  have hB2ae : (R ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] R := by
    filter_upwards [hρ.1.2.1] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in R, princRV M F.F ℓs ω ∂M.P = ∫ ω in R, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hρ.1.1 hvW hB2,
      setIntegral_congr_set hB2ae]
  rw [L1, L2] at h1
  exact h1

theorem cond_hard_limit {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
        ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
        ∀ᵐ ω ∂M.P, h ω = ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤) := by
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  constructor
  · intro hW s hs
    have hR := ltS hh hτ
    have hRle : ∀ ω ∈ {ω | h ω < ℓbar ω}, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
    refine cond_limit_pathwise hℓbar hp0 hp1 hfin hφ hwp hninf hh hR hRle
      (fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu)
      (cond_pr hℓbar huniq hfin hh hwp hW hR hRle fun F u hseq => ?_) hs
    filter_upwards [hseq] with ω h1
    show (ω ∈ {ω | h ω < ℓbar ω} ∩ {ω | h ω < lstar S F u (sandbox ℓbar) ω}) =
      (ω ∈ {ω | h ω < ℓbar ω})
    simp only [mem_inter_iff, mem_setOf_eq, h1, and_self]
  · intro hW s hs
    have hR := eqS hh hτ
    have hRle : ∀ ω ∈ {ω | h ω = ℓbar ω}, h ω ≤ ℓbar ω := fun ω hω => le_of_eq hω
    refine cond_limit_pathwise hℓbar hp0 hp1 hfin hφ hwp hninf hh hR hRle
      (fun u hu => cond_noInfo_stop hℓbar huniq hfin hh hwp hW hu)
      (cond_pr hℓbar huniq hfin hh hwp hW hR hRle fun F u hseq => ?_) hs
    filter_upwards [hseq] with ω h1
    show (ω ∈ {ω | h ω = ℓbar ω} ∩ {ω | lstar S F u (sandbox ℓbar) ω = h ω}) =
      (ω ∈ {ω | h ω = ℓbar ω})
    simp only [mem_inter_iff, mem_setOf_eq, h1]
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h2.symm⟩⟩

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in

noncomputable def locR (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) (R : Set Ω) :
    L.Lvl → Ω → EReal :=
  fun l ω => if ω ∈ R ∧ h ω ≤ l then φ l ω else ⊤

lemma locR_lsc {φ : L.Lvl → Ω → EReal} (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (h : Ω → L.Lvl) (R : Set Ω) (ω : Ω) : LowerSemicontinuous (fun l => locR φ h R l ω) := by
  classical
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst hy
    have : (fun l => locR φ h R l ω) ⁻¹' Iic ⊤ = univ := by
      ext l; simp
    rw [this]; exact isClosed_univ
  by_cases hR : ω ∈ R
  · have e : (fun l => locR φ h R l ω) ⁻¹' Iic y = {l | h ω ≤ l} ∩ {l | φ l ω ≤ y} := by
      ext l
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_setOf_eq, locR]
      by_cases hl : h ω ≤ l
      · simp only [hR, hl, and_self, if_true, true_and]
      · simp only [hR, hl, and_false, if_false, false_and, iff_false, top_le_iff]
        exact fun h' => hy h'
    rw [e]
    exact (isClosed_le continuous_const continuous_id).inter ((hlsc ω).isClosed_preimage y)
  · have e : (fun l => locR φ h R l ω) ⁻¹' Iic y = ∅ := by
      ext l
      simp only [mem_preimage, mem_Iic, locR, hR, false_and, if_false, top_le_iff,
        mem_empty_iff_false, iff_false]
      exact fun h' => hy h'
    rw [e]; exact isClosed_empty

lemma locR_prog {G : Filtration L.Lvl m0} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) {h : Ω → L.Lvl} (hh : IsStopLevel G h) {R : Set Ω}
    (hR : MeasurableSet[stopSigma G h] R) : IsStronglyProgressive G (locR φ h R) := by
  classical
  intro t
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G t)]
      (fun p : Set.Iic t × Ω => φ p.1 p.2) := (hprog t).measurable
  set Sset : Set (Set.Iic t × Ω) :=
    {p | min ((h p.2 : L.Lvl) : ℝ) (t : ℝ) ≤ ((p.1 : L.Lvl) : ℝ)} ∩
      (univ ×ˢ (R ∩ {ω | h ω ≤ t})) with hSdef
  have hS : MeasurableSet[Subtype.instMeasurableSpace.prod (G t)] Sset := by
    refine MeasurableSet.inter ?_ ?_
    · refine measurableSet_le ?_ ?_
      · exact (measurable_min_val' hh t).comp measurable_snd
      · exact (measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst
    · exact MeasurableSet.univ.prod (measurableSet_stopSigma_inter hh hR t)
  have e : (fun p : Set.Iic t × Ω => locR φ h R p.1 p.2) =
      Sset.piecewise (fun p : Set.Iic t × Ω => φ p.1 p.2) (fun _ => ⊤) := by
    funext p
    simp only [locR, Set.piecewise]
    have hpt : ((p.1 : L.Lvl) : ℝ) ≤ t := p.1.2
    by_cases h1 : p.2 ∈ R ∧ h p.2 ≤ p.1
    · have hmem : p ∈ Sset := by
        refine ⟨?_, mem_univ _, h1.1, h1.2.trans p.1.2⟩
        show min ((h p.2 : L.Lvl) : ℝ) (t : ℝ) ≤ ((p.1 : L.Lvl) : ℝ)
        exact (min_le_left _ _).trans h1.2
      rw [if_pos h1, if_pos hmem]
    · have hmem : p ∉ Sset := by
        rintro ⟨h2, -, h3, h4⟩
        apply h1
        refine ⟨h3, ?_⟩
        have h4' : ((h p.2 : L.Lvl) : ℝ) ≤ (t : ℝ) := h4
        have h2' : min ((h p.2 : L.Lvl) : ℝ) (t : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) := h2
        rw [min_eq_left h4'] at h2'
        exact h2'
      rw [if_neg h1, if_neg hmem]
  change StronglyMeasurable[Subtype.instMeasurableSpace.prod (G t)]
    (fun p : Set.Iic t × Ω => locR φ h R p.1 p.2)
  rw [e]
  exact (hφm.stronglyMeasurable).piecewise hS stronglyMeasurable_const

lemma pathwise_top_R (hinf : ¬ L.carrier.Finite) {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h ℓbar : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hℓ : IsStopLevel S.G ℓbar) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, ω ∈ R → ℓbar ω < s ω → φ (s ω) ω = ⊤) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤ := by
  classical
  haveI := M.isProb
  have key := pathwise_of_stopLevels hinf S.G S.G_rc M.P ℓbar hℓ (locR φ h R)
    (locR_prog hφ.2.1 hh hR) (locR_lsc hφ.1.2.1 h R) (fun s hs => by
      filter_upwards [hlim s hs] with ω h1 h2
      simp only [locR]
      split_ifs with hc
      · exact h1 hc.1 h2
      · rfl)
  filter_upwards [key] with ω h1 l hRω hl
  have := h1 l hl
  simp only [locR, if_pos (show ω ∈ R ∧ h ω ≤ l from ⟨hRω, (hRle ω hRω).trans hl.le⟩)] at this
  exact this

lemma pathwise_le_R (hinf : ¬ L.carrier.Finite) {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h ℓbar : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hℓ : IsStopLevel S.G ℓbar) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hopt : ∀ s : Ω → L.Lvl, IsStopLevel S.G s → (∀ ω ∈ R, h ω ≤ s ω ∧ s ω ≤ ℓbar ω) →
      ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≤ φ (s ω) ω) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ω ∈ R → h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  have key := pathwise_le_of_stopLevels hinf S.G S.G_rc M.P ℓbar hℓ (locR φ h R)
    (locR_prog hφ.2.1 hh hR) (locR_lsc hφ.1.2.1 h R) (fun (s : Ω → L.Lvl) (hs : IsStopLevel S.G s) hsle => by
      set s' : Ω → L.Lvl := fun ω => min (max (s ω) (h ω)) (ℓbar ω)
      have hs' : IsStopLevel S.G s' := isStopLevel_min (isStopLevel_max hs hh) hℓ
      filter_upwards [hopt s' hs' (fun ω hω => ⟨le_min (le_max_right _ _) (hRle ω hω),
        min_le_right _ _⟩), hsle] with ω h1 h2
      simp only [locR]
      by_cases hRω : ω ∈ R
      · rw [if_pos ⟨hRω, hRle ω hRω⟩]
        split_ifs with hc
        · have : s' ω = s ω := by
            simp only [s']; rw [max_eq_left hc.2, min_eq_left h2]
          rw [← this]; exact h1 hRω
        · exact le_top
      · rw [if_neg (fun hc => hRω hc.1)]
        rw [if_neg (fun hc => hRω hc.1)])
  filter_upwards [key] with ω h1 l hRω hhl hl
  have := h1 l hl
  simp only [locR, if_pos (show ω ∈ R ∧ h ω ≤ ℓbar ω from ⟨hRω, hRle ω hRω⟩),
    if_pos (show ω ∈ R ∧ h ω ≤ l from ⟨hRω, hhl⟩)] at this
  exact this

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem cond_cor2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hfin : ¬ L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω}
    (hτ : IsStopLevel S.G ℓbar) (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, ω ∈ R → ℓbar ω < s ω → φ (s ω) ω = ⊤)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_cases hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) = 0
  · rw [measure_eq_zero_iff_ae_notMem] at hRtop
    filter_upwards [hRtop] with ω h1 h2
    have h3 : ¬ ((ℓbar ω : L.Lvl) : ℝ) < L.top := fun h3 => h1 ⟨h2, h3⟩
    have he : ℓbar ω = topL := le_antisymm (le_top' _) (by
      show L.top ≤ ((ℓbar ω : L.Lvl) : ℝ); exact not_lt.1 h3)
    rw [he]; exact le_top' _
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤ :=
    pathwise_top_R hfin hφ hh hτ hR hRle hlim
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hcbot := contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρc.1.1 i)
  have hge := hρ.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) =
      agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (phi_stop_measurable hφ.2.1 F hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  rw [hobjc] at hge
  set ℓ' := contLStar S F u φ h
  by_contra hcon
  have hB : MeasurableSet {ω | φ (ℓ' ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 F hρ.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓ' ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hall) h0)
    simp only [mem_setOf_eq, _root_.not_imp, not_le] at hω
    by_cases ht : ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤
    · right; exact ht _ hω.1 hω.2
    · left; exact ht
  apply hcbot
  refine le_bot_iff.1 (hge.trans (le_of_eq ?_))
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

theorem cond_corollary2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ (F : Learning S), ∀ u ∈ AgentPrefs M.v,
        ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S F u φ h ω ≤ ℓbar ω) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ (F : Learning S), ∀ u ∈ AgentPrefs M.v,
        ∀ᵐ ω ∂M.P, h ω = ℓbar ω → contLStar S F u φ h ω = ℓbar ω) := by
  have hlim := cond_hard_limit hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf
  constructor
  · intro hW F u hu
    exact cond_cor2 (R := {ω | h ω < ℓbar ω}) hfin hφ hwp hh hℓbar.1.1 (ltS hh hℓbar.1.1)
      (fun ω hω => le_of_lt hω)
      (fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu) (hlim.1 hW) F hu
  · intro hW F u hu
    have h1 := cond_cor2 (R := {ω | h ω = ℓbar ω}) hfin hφ hwp hh hℓbar.1.1 (eqS hh hℓbar.1.1)
      (fun ω hω => le_of_eq hω)
      (fun u hu => cond_noInfo_stop hℓbar huniq hfin hh hwp hW hu) (hlim.2 hW) F hu
    have h2 := (isContLStar_contLStar (hwp F u hu h hh)).1.2.1
    filter_upwards [h1, h2] with ω a b c
    exact le_antisymm (a c) (c ▸ b)

end T3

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

namespace T3

open Aux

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

open Classical in

lemma ge_of_lstar2G {S : Setting M L} {F : Learning S} {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} {τ0 τ1 ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ)
    (hτ0F : IsStopLevel F.F τ0) (hτ1F : IsStopLevel F.F τ1) (h01 : ∀ ω, τ0 ω ≤ τ1 ω)
    (hmeas : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω))
    (hτI : Integrable (fun ω => (φ (τ1 ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ ∧ φ (τ1 ω) ω ≠ ⊥)
    (hopt : ∀ B : Set Ω, B = {ω | ℓ ω < τ0 ω} →
      ((J M u (fun ω => if ω ∈ B then ℓ ω else τ1 ω) : ℝ) : EReal) +
        eExp M.P (fun ω => -φ ((fun ω => if ω ∈ B then ℓ ω else τ1 ω) ω) ω) ≤
      ((J M u τ1 : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ1 ω) ω)) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ ℓ ω := by
  classical
  haveI := M.isProb
  have hℓF := hℓ.1.1
  have hℓm := measurable_stop hℓF
  have hτm := measurable_stop hτ1F
  set B : Set Ω := {ω | ℓ ω < τ0 ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt hℓm (measurable_stop hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ1 ω else ℓ ω
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ ω else τ1 ω
  have h1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece hℓF hτ1F (ltS hℓF hτ0F)
      (fun ω hω => (le_of_lt hω).trans (h01 ω))
  have h'm : Measurable ℓ' := Measurable.ite hBm hℓm hτm
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hτc : ∀ᵐ ω ∂M.P, Φ τ1 ω = ((-(φ (τ1 ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h
    simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  set a : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  set b : ℝ := ∫ ω, Bᶜ.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  have ha : eExp M.P (B.indicator (Φ τ1)) = (a : EReal) := eExp_indicator_coe M.P hτI.neg hτc hBm
  have hb : eExp M.P (Bᶜ.indicator (Φ τ1)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hBm.compl
  have e1 : B.indicator (Φ ℓ') = B.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ', if_pos h]
    · simp only [indicator_of_notMem h]
  have e2 : Bᶜ.indicator (Φ ℓ') = Bᶜ.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ', if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  have e3 : B.indicator (Φ ℓ1) = B.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ1, if_pos h]
    · simp only [indicator_of_notMem h]
  have e4 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ1, if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  set x := eExp M.P (B.indicator (Φ ℓ))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓ))
  have s' : eExp M.P (Φ ℓ') = x + (b : EReal) := by rw [eExp_split M.P _ hBm, e1, e2, hb]
  have sτ : eExp M.P (Φ τ1) = (a : EReal) + (b : EReal) := by rw [eExp_split M.P _ hBm, ha, hb]
  have s1 : eExp M.P (Φ ℓ1) = (a : EReal) + y := by rw [eExp_split M.P _ hBm, e3, e4, ha]
  have sℓ : eExp M.P (Φ ℓ) = x + y := eExp_split M.P _ hBm
  have hJ : J M u ℓ + J M u τ1 = J M u ℓ1 + J M u ℓ' := by
    unfold J
    rw [← integral_add (integrable_rv M hu hℓm) (integrable_rv M hu hτm),
      ← integral_add (integrable_rv M hu (measurable_stop h1F)) (integrable_rv M hu h'm)]
    congr 1; funext ω
    by_cases h : ω ∈ B
    · simp only [rv, ℓ1, ℓ', if_pos h]; try ring
    · simp only [rv, ℓ1, ℓ', if_neg h]; try ring
  have hopt' := hopt B rfl
  change ((J M u ℓ' : ℝ) : EReal) + eExp M.P (Φ ℓ') ≤ ((J M u τ1 : ℝ) : EReal) + eExp M.P (Φ τ1)
    at hopt'
  rw [s', sτ, ← add_assoc, ← add_assoc, ereal_add_coe_le_iff] at hopt'
  have hbetter : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F hu hℓF (hmeas _ hℓF), agentObj_eq F hu h1F (hmeas _ h1F)]
    change ((J M u ℓ : ℝ) : EReal) + eExp M.P (Φ ℓ) ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [sℓ, s1, ← add_assoc, ← add_assoc]
    refine add_le_add_left ?_ y
    have := add_le_add_right hopt' (((J M u ℓ - J M u ℓ' : ℝ)) : EReal)
    rw [← add_assoc, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add] at this
    have e5 : J M u ℓ - J M u ℓ' + J M u ℓ' = J M u ℓ := by ring
    have e6 : J M u ℓ - J M u ℓ' + J M u τ1 = J M u ℓ1 := by linarith
    rwa [e5, e6] at this
  have hopt1 : IsOpt S F u φ ℓ1 := ⟨h1F, fun ℓ'' hℓ'' => (hℓ.1.2 ℓ'' hℓ'').trans hbetter⟩
  filter_upwards [hℓ.2 ℓ1 hopt1] with ω hω
  by_cases h : ω ∈ B
  · have : ℓ1 ω = τ1 ω := if_pos h
    exact (h01 ω).trans (this ▸ hω)
  · exact not_lt.1 h

theorem noStrict_between {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {ℓ' : Ω → L.Lvl} (hℓ'F : IsStopLevel F.F ℓ') {D : Set Ω}
    (hD : MeasurableSet[stopSigma F.F (lstar S F u (sandbox ℓbar))] D)
    (hbet : ∀ᵐ ω ∂M.P, ω ∈ D → lstar S F u (sandbox ℓbar) ω ≤ ℓ' ω ∧ ℓ' ω ≤ ℓbar ω) :
    ∫ ω in D, princRV M F.F ℓ' ω ∂M.P ≤
      ∫ ω in D, princRV M F.F (lstar S F u (sandbox ℓbar)) ω ∂M.P := by
  classical
  haveI := M.isProb
  have huW := contW_of_prefs L M.hv hu
  have hvW := contW_of_principal L M.hv
  have hτm : Measurable ℓbar := measurable_stop hτ
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  obtain ⟨g, hgm, hgc, hug⟩ := hu

  set D' : Set Ω := D ∩ {ω | ℓb ω ≤ ℓ' ω} with hD'def
  have hD'b : MeasurableSet[stopSigma F.F ℓb] D' := hD.inter (leS hℓbF hℓ'F)
  have hD'p : MeasurableSet[stopSigma F.F ℓ'] D' := by
    have := measurableSet_stopSigma_inter_le' hℓbF hℓ'F hD'b
    have e : D' ∩ {ω | ℓb ω ≤ ℓ' ω} = D' := inter_eq_left.2 fun ω hω => hω.2
    rwa [e] at this
  have hDD' : D' =ᵐ[M.P] D := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hbet] with ω hω
    exact ⟨fun h => h.1, fun h => ⟨h, (hω h).1⟩⟩
  set τ : Ω → L.Lvl := fun ω => if ω ∈ D' then ℓ' ω else ℓb ω with hτdef
  have hτF : IsStopLevel F.F τ := by
    convert isStopLevel_piece hℓbF hℓ'F hD'b (fun ω hω => hω.2) using 2
    simp only [hτdef]; congr
  have hlo : ∀ᵐ ω ∂M.P, ℓb ω ≤ τ ω := ae_of_all _ fun ω => by
    simp only [hτdef]; split_ifs with h
    · exact h.2
    · exact le_rfl
  have hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω := by
    filter_upwards [hbet, hble] with ω h1 h2
    simp only [hτdef]; split_ifs with h
    · exact (h1 h.1).2
    · exact h2
  have hlarg : ∀ ℓ'', IsStopLevel F.F ℓ'' → (∀ᵐ ω ∂M.P, ℓb ω ≤ ℓ'' ω) →
      (∀ᵐ ω ∂M.P, ℓ'' ω ≤ ℓbar ω) → J M (M.v.comp g) ℓb ≤ J M (M.v.comp g) ℓ'' →
      ∀ᵐ ω ∂M.P, ℓ'' ω ≤ ℓb ω := by
    intro ℓ'' hF h1 h2 hJ
    rw [← hug] at hJ
    refine hLb.2 ℓ'' ⟨hF, fun m hm => (hLb.1.2 m hm).trans ?_⟩
    rw [agentObj_sandbox F huW hτm hℓbF, if_pos hble, agentObj_sandbox F huW hτm hF, if_pos h2]
    exact EReal.coe_le_coe_iff.2 hJ
  have hstop := stop_bound_gen (F := F.F) (M := M) hτm hgm hgc hℓbF (ae_of_all _ fun _ => le_rfl)
    hble hlarg hτF hlo hhi
  have hdiff := J_diff_C M hvW (measurable_stop hτF) (measurable_stop hℓbF) (C := D')
    (ℓ1' := ℓ') (ℓ2' := ℓb)
    (ae_of_all _ fun ω h => by simp only [hτdef, if_neg h])
    (ae_of_all _ fun ω h => by simp only [hτdef, if_pos h]) (ae_of_all _ fun _ _ => rfl)
  have hD'm : MeasurableSet D' := stopSigma_le _ _ _ hD'b
  have hI' := integrable_rv M hvW (measurable_stop hℓ'F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  rw [integral_indicator hD'm, integral_sub hI'.integrableOn hIb.integrableOn] at hdiff
  have hkey : ∫ ω in D', rv M M.v ℓ' ω ∂M.P ≤ ∫ ω in D', rv M M.v ℓb ω ∂M.P := by linarith
  rw [← setIntegral_congr_set hDD', ← setIntegral_congr_set hDD']
  have e1 : ∫ ω in D', princRV M F.F ℓ' ω ∂M.P = ∫ ω in D', rv M M.v ℓ' ω ∂M.P :=
    setIntegral_ind_belief M hℓ'F hvW hD'p
  have e2 : ∫ ω in D', princRV M F.F ℓb ω ∂M.P = ∫ ω in D', rv M M.v ℓb ω ∂M.P :=
    setIntegral_ind_belief M hℓbF hvW hD'b
  rw [e1, e2]; exact hkey

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

theorem cond_ge0 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : ¬ L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω) {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, ω ∈ R →
      τ0 ω ≤ contLStar S (revealLG S hτ0 hCm) u φ h ω := by
  classical
  haveI := M.isProb
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set τ := ℓbar
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  set F : Learning S := revealLG S hτ0 hCm
  have huW := contW_of_prefs L M.hv hu
  have hτ0F : IsStopLevel F.F τ0 :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ0 i)
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR

  set ℓc := contLStar S G0 u φ h
  have hρc : IsContLStar S G0 u φ h ℓc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρc.1.1

  set ℓs := contLStar S F u φ h
  have hρs : IsContLStar S F u φ h ℓs := isContLStar_contLStar (hwp F u hu h hh)
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  set ℓs' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs'F : IsStopLevel F.F ℓs' := isStopLevel_max hℓsF hhF
  have hℓs'eq : ℓs' =ᵐ[M.P] ℓs := by
    filter_upwards [hρs.1.2.1] with ω h1; exact max_eq_left h1
  set ℓc' : Ω → L.Lvl := fun ω => max (ℓc ω) (h ω)
  have hℓc'G : IsStopLevel S.G ℓc' := isStopLevel_max hℓcG hh
  have hℓc'eq : ℓc' =ᵐ[M.P] ℓc := by
    filter_upwards [hρc.1.2.1] with ω h1; exact max_eq_left h1
  obtain ⟨-, -, hminG⟩ := reveal_decompG S hτ0 hCm hℓs'F
  set m : Ω → L.Lvl := fun ω => min (ℓs' ω) (τ0 ω)
  set Am : Set Ω := {ω | τ0 ω ≤ m ω} with hAmdef
  have hAm : MeasurableSet[stopSigma S.G m] Am := by
    have e : Am = {ω | m ω < τ0 ω}ᶜ := by ext ω; simp only [Am, mem_setOf_eq, mem_compl_iff, not_lt]
    rw [e]; exact (ltS hminG hτ0).compl
  set aR : Ω → L.Lvl := fun ω => if ω ∈ Am then τ ω else m ω with haRdef
  have haRG : IsStopLevel S.G aR :=
    isStopLevel_piece hminG hτ hAm fun ω _ => (min_le_right _ _).trans (hτ0b ω)
  have hhaR : ∀ ω ∈ R, h ω ≤ aR ω := fun ω hω => by
    simp only [haRdef]
    split_ifs
    · exact hRle ω hω
    · exact le_min (le_max_right _ _) (hτ0h ω hω)
  set a : Ω → L.Lvl := fun ω => if ω ∈ R then aR ω else ℓc' ω with hadef
  set b : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓc' ω with hbdef
  have haG : IsStopLevel S.G a := isStopLevel_ite_ge hh haRG hℓc'G hR hhaR
    fun ω _ => le_max_right _ _
  have hbG : IsStopLevel S.G b := isStopLevel_ite_ge hh hτ hℓc'G hR hRle fun ω _ => le_max_right _ _
  have hbeq : b =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓc'eq] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hbdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hbdef, if_neg hω]; exact h2
  have hah : ∀ ω, h ω ≤ a ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hadef, if_pos hω]; exact hhaR ω hω
    · simp only [hadef, if_neg hω]; exact le_max_right _ _
  have hGopt : agentObj S G0 u φ a ≤ agentObj S G0 u φ b := by
    rw [agentObj_congr G0 huW hφ.2.1 hbG hℓcG hbeq]
    exact hρc.1.2.2 a haG (ae_of_all _ hah)

  set B : Set Ω := R ∩ {ω | ℓs' ω < τ0 ω} with hBdef
  have hBm : MeasurableSet B := hRm.inter (measurableSet_lt (measurable_stop hℓs'F) (measurable_stop hτ0))
  have hBF : MeasurableSet[stopSigma F.F ℓs'] B := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hℓs'F hRF
    have e : R ∩ {ω | h ω ≤ ℓs' ω} = R :=
      inter_eq_left.2 fun ω _ => show h ω ≤ ℓs' ω from le_max_right _ _
    rw [e] at h1
    exact h1.inter (ltS hℓs'F hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ ω else ℓs' ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece2 hℓs'F hτF hBF fun ω hω => hω.2.le.trans (hτ0b ω)
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 F h
  have hmeasG : ∀ ℓ', IsStopLevel S.G ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 G0 h

  have hΨc : eExp M.P (Φ ℓc) ≠ ⊥ := by
    intro hb; apply hcbot
    rw [agentObj_eq G0 huW hℓcG (hmeasG _ hℓcG)]
    change ((J M u ℓc : ℝ) : EReal) + eExp M.P (Φ ℓc) = ⊥
    rw [hb, EReal.add_bot]
  have hcfin : ∀ᵐ ω ∂M.P, φ (ℓc ω) ω ≠ ⊤ := by
    have h1 := lintegral_neg_ne_top_of_eExp_ne_bot M.P hΨc
    have h2 := ae_lt_top' ((measurable_ereal_toENNReal.comp (hmeasG _ hℓcG)).aemeasurable)
      (by simp only [Φ, neg_neg] at h1; exact h1)
    filter_upwards [h2] with ω hω htop
    simp only [Function.comp, htop] at hω
    simp at hω
  have hτR : ∀ᵐ ω ∂M.P, ω ∈ R → φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥ := by
    filter_upwards [hcfin, hK0u, hninf τ hτ] with ω h1 h2 h3 hω
    rw [← h2 hω]; exact ⟨h1, h2 hω ▸ h3⟩
  have hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ, hτ⟩)
  set aa : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have haa : eExp M.P (B.indicator (Φ τ)) = (aa : EReal) := by
    have : B.indicator (Φ τ) =ᵐ[M.P] B.indicator (fun ω => ((-(φ (τ ω) ω).toReal : ℝ) : EReal)) := by
      filter_upwards [hτR] with ω hω
      by_cases hb : ω ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal (hω hb.1).1 (hω hb.1).2]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P this]
    exact eExp_indicator_coe M.P hτI.neg (ae_of_all _ fun _ => rfl) hBm

  have hzbot : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊥ := by
    have e : Bᶜ.indicator (Φ b) =ᵐ[M.P] Bᶜ.indicator (Φ ℓc) := by
      filter_upwards [hbeq] with ω hω
      by_cases hb : ω ∈ Bᶜ
      · rw [indicator_of_mem hb, indicator_of_mem hb]; simp only [Φ, hω]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P e]
    exact eExp_indicator_ne_bot M.P hΨc _ hBm.compl
  have hztop : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊤ := eExp_negphi_ne_top hφ hninf hbG _ hBm.compl
  obtain ⟨z, hz⟩ := eExp_real_of_ne M.P hzbot hztop

  have haB : ∀ ω ∈ B, a ω = ℓs' ω := fun ω hb => by
    have hm : m ω = ℓs' ω := min_eq_left hb.2.le
    have hn : ω ∉ Am := fun h' => absurd (h'.trans_eq hm) (not_le.2 hb.2)
    simp only [hadef, if_pos hb.1, haRdef, if_neg hn, hm]
  have haBc : ∀ ω, ω ∉ B → a ω = b ω := fun ω hb => by
    simp only [hadef, hbdef]
    by_cases hr : ω ∈ R
    · rw [if_pos hr, if_pos hr]
      have h1 : ¬ ℓs' ω < τ0 ω := fun h' => hb ⟨hr, h'⟩
      have hm : m ω = τ0 ω := min_eq_right (not_lt.1 h1)
      have hA : ω ∈ Am := show τ0 ω ≤ m ω from hm.symm.le
      simp only [haRdef, if_pos hA]
    · rw [if_neg hr, if_neg hr]
  have ea1 : B.indicator (Φ a) = B.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ]; rw [haB ω hb]
    · simp only [indicator_of_notMem hb]
  have ea2 : Bᶜ.indicator (Φ a) = Bᶜ.indicator (Φ b) := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ]; rw [haBc ω hb]
    · simp only [indicator_of_notMem hb]
  have eb1 : B.indicator (Φ b) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hbdef, if_pos hb.1]
    · simp only [indicator_of_notMem hb]
  have e11 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_pos hb]
    · simp only [indicator_of_notMem hb]
  have e12 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_neg (show ω ∉ B from hb)]
    · simp only [indicator_of_notMem hb]
  set x := eExp M.P (B.indicator (Φ ℓs'))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓs'))

  have hJ1 := J_diff_C M huW (measurable_stop hℓ1F) (measurable_stop hℓs'F) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_neg hb])
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_pos hb])
    (ae_of_all _ fun _ _ => rfl)
  have hJ2 := J_diff_C M huW (measurable_stop hbG) (measurable_stop haG) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => (haBc ω hb).symm)
    (ae_of_all _ fun ω hb => by simp only [hbdef, if_pos hb.1])
    (ae_of_all _ fun ω hb => haB ω hb)
  have hJeq : J M u ℓ1 - J M u ℓs' = J M u b - J M u a := by rw [hJ1, hJ2]

  rw [agentObj_eq G0 huW haG (hmeasG _ haG), agentObj_eq G0 huW hbG (hmeasG _ hbG)] at hGopt
  change ((J M u a : ℝ) : EReal) + eExp M.P (Φ a) ≤ ((J M u b : ℝ) : EReal) + eExp M.P (Φ b) at hGopt
  rw [eExp_split M.P (Φ a) hBm, ea1, ea2, hz, eExp_split M.P (Φ b) hBm, eb1, haa, hz] at hGopt
  have hx : ((J M u a : ℝ) : EReal) + x ≤ ((J M u b + aa : ℝ) : EReal) := by
    rw [← add_assoc, ← add_assoc, ereal_add_coe_le_iff, ← EReal.coe_add] at hGopt
    exact hGopt
  have hbetter : agentObj S F u φ ℓs' ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓs'F (hmeasF _ hℓs'F), agentObj_eq F huW hℓ1F (hmeasF _ hℓ1F)]
    change ((J M u ℓs' : ℝ) : EReal) + eExp M.P (Φ ℓs') ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [eExp_split M.P (Φ ℓs') hBm, eExp_split M.P (Φ ℓ1) hBm, e11, e12, haa, ← add_assoc,
      ← add_assoc]
    have key : ((J M u ℓs' : ℝ) : EReal) + x ≤ ((J M u ℓ1 : ℝ) : EReal) + (aa : EReal) := by
      rcases ereal_cases x with hxb | hxt | ⟨xr, hxr⟩
      · rw [hxb, EReal.add_bot]; exact bot_le
      · rw [hxt, EReal.coe_add_top] at hx; exact absurd hx (not_le.2 (EReal.coe_lt_top _))
      · rw [hxr, ← EReal.coe_add] at hx ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at *
        linarith
    exact add_le_add key le_rfl
  have hobj_eq : agentObj S F u φ ℓs' = agentObj S F u φ ℓs :=
    agentObj_congr F huW hφ.2.1 hℓs'F hℓsF hℓs'eq
  have hopt1 : IsContOpt S F u φ h ℓ1 := by
    refine ⟨hℓ1F, ae_of_all _ fun ω => ?_, fun ℓ' h1 h2 => ?_⟩
    · simp only [hℓ1def]
      split_ifs with hb
      · exact hRle ω hb.1
      · exact le_max_right _ _
    · exact (hρs.1.2.2 ℓ' h1 h2).trans (hobj_eq ▸ hbetter)
  filter_upwards [hρs.2 ℓ1 hopt1, hℓs'eq] with ω h1 h2 hω
  by_contra hlt
  push Not at hlt
  have hb : ω ∈ B := ⟨hω, show ℓs' ω < τ0 ω from h2 ▸ hlt⟩
  simp only [hℓ1def, if_pos hb] at h1
  exact absurd ((h1.trans_lt hlt).trans_le (hτ0b ω)) (lt_irrefl _)

lemma C_mem_stopSigma (S : Setting M L) (hfin : ¬ L.carrier.Finite) {τ0 : Ω → L.Lvl}
    (hτ0 : IsStopLevel S.G τ0) {C : Set Ω} (hCm : MeasurableSet C) :
    MeasurableSet[stopSigma (revealLG S hτ0 hCm).F τ0] C := by
  refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
  have h := reveal_C S (τ := τ0) C ⟨L.top, top_mem L⟩
  rw [show {ω | τ0 ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' _,
    inter_univ] at h
  exact le_iSup_F (revealLG S hτ0 hCm).F ⟨L.top, top_mem L⟩ h

lemma sb_ge0 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω) {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ lstar S (revealLG S hτ0 hCm) u (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  set F : Learning S := revealLG S hτ0 hCm
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hsb := sandbox_inPhi_v2 hτ
  have hL : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => sandbox ℓbar (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hsb.2.1 F h
  have h0 : (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) = fun _ => (0 : ℝ) := by
    funext ω; simp [sandbox_apply]
  have hτI : Integrable (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) M.P := by
    rw [h0]; exact integrable_const _
  have hτf : ∀ᵐ ω ∂M.P, sandbox ℓbar (ℓbar ω) ω ≠ ⊤ ∧ sandbox ℓbar (ℓbar ω) ω ≠ ⊥ :=
    ae_of_all _ fun ω => by simp [sandbox_apply]
  obtain ⟨-, -, hminG⟩ := reveal_decompG S hτ0 hCm hL.1.1
  have hLG : IsLStar S G0 u (sandbox ℓbar) (lstar S G0 u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 G0 u hu)
  have hGe := sandbox_noInfo hℓbar huniq hu
  refine ge_of_lstar2G huW hL (hFG hτ0) (hFG hτ) hτ0b hmeasF hτI hτf ?_
  intro B hB
  have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓb ω else ℓbar ω) := by
    have hpc := isStopLevel_piece hminG hτ ((ltS hminG hτ0).compl)
      (fun ω _ => (min_le_right _ _).trans (hτ0b ω))
    convert hpc using 1
    funext ω
    subst hB
    by_cases h : ℓb ω < τ0 ω
    · have hmm : min (ℓb ω) (τ0 ω) = ℓb ω := min_eq_left h.le
      simp [h, hmm]
    · have hmm : min (ℓb ω) (τ0 ω) = τ0 ω := min_eq_right (not_lt.1 h)
      simp [h, hmm]
  have h1 := hLG.1.2 _ hstop
  rw [agentObj_congr G0 huW hsb.2.1 hLG.1.1 hτ hGe,
    agentObj_eq G0 huW hstop (phi_stop_measurable hsb.2.1 G0 hstop),
    agentObj_eq G0 huW hτ (phi_stop_measurable hsb.2.1 G0 hτ)] at h1
  exact h1

lemma sb_C_ne {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : ¬ L.carrier.Finite) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {C : Set Ω} (hCm : MeasurableSet C) (hCθ : ∀ ω ∈ C, M.θ ω = 1)
    (hClt : ∀ ω ∈ C, τ0 ω < ℓbar ω) :
    ∀ᵐ ω ∂M.P, ω ∈ C → lstar S (revealLG S hτ0 hCm) u (sandbox ℓbar) ω ≠ τ0 ω := by
  classical
  haveI := M.isProb
  set F : Learning S := revealLG S hτ0 hCm
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hLF := isLStar_lstar ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hℓbF : IsStopLevel F.F ℓb := hLF.1.1
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτ0F : IsStopLevel F.F τ0 :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ0 i)
  have hle := sb_le hℓbar F hu
  set X : Set Ω := C ∩ {ω | τ0 ω = ℓb ω} with hXdef
  have hXτ0 : MeasurableSet[stopSigma F.F τ0] X :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (eqS hτ0F hℓbF)
  have hX : MeasurableSet[stopSigma F.F ℓb] X := stopSigma_of_eq_on hτ0F hXτ0 fun ω hω => hω.2.symm
  have hXm : MeasurableSet X := stopSigma_le _ _ _ hX
  set m : Ω → L.Lvl := fun ω => if ω ∈ X then ℓbar ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m :=
    isStopLevel_piece2 hℓbF hτF hX fun ω hω => by rw [← hω.2]; exact hτ0b ω
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hle] with ω h1
    simp only [hmdef]
    split_ifs
    · exact le_rfl
    · exact h1
  have h1 := hLF.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hle,
    EReal.coe_le_coe_iff] at h1
  have hJ := J_diff_C M huW (measurable_stop hmF) (measurable_stop hℓbF) (C := X)
    (ℓ1' := ℓbar) (ℓ2' := τ0)
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
    (ae_of_all _ fun ω hω => hω.2.symm)
  have hgood : ∀ ω ∈ X, rv M u τ0 ω < rv M u ℓbar ω := by
    obtain ⟨g, hgm, -, hug⟩ := hu
    intro ω hω
    have hθ := hCθ ω hω.1
    simp only [rv, StatePayoff.ind, hθ, hug, StatePayoff.comp, Function.comp, one_mul, sub_self,
      zero_mul, add_zero]
    exact hgm (good_lt M.hv (hClt ω hω.1))
  by_contra hcon
  have hpos : M.P X ≠ 0 := by
    intro h0; apply hcon
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω h hc heq
    exact h ⟨hc, heq.symm⟩
  have hint : 0 < ∫ ω, X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) :=
      ae_of_all _ fun ω => by
        by_cases hω : ω ∈ X
        · simp only [Pi.zero_apply, indicator_of_mem hω]; exact (sub_pos.2 (hgood ω hω)).le
        · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω)) M.P :=
      ((integrable_rv M huW hτm).sub (integrable_rv M huW (measurable_stop hτ0))).indicator hXm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun ω hω => ?_)
    simp only [Function.mem_support, indicator_of_mem hω]
    exact (sub_pos.2 (hgood ω hω)).ne'
  linarith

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

open Classical in

theorem cond_option_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hfin : ¬ L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω)
    (hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0) {d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', τ0 ω < ℓbar ω ∧ φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
      φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      (φ (τ0 ω) ω).toReal + d ≤ (φ (ℓbar ω) ω).toReal) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hτ
  have hτ0m := measurable_stop hτ0
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hA'm : MeasurableSet A' := S.G.le topL _ hA'G

  set C : Set Ω := A' ∩ {ω | M.θ ω = 1} with hCdef
  have hCm : MeasurableSet C := hA'm.inter (M.θ_meas (measurableSet_singleton 1))
  have hCpos : M.P C ≠ 0 := pos_good (S := S) hp0 (Gtop_le_top' S _ hA'G) hA'pos
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 1 := fun ω h => h.2
  have hCR : ∀ ω ∈ C, ω ∈ R := fun ω h => hA'R h.1

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hug : ∀ x, u.good x = ε * M.v.good x := fun x => rfl
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω = ε * rv M M.v ℓ ω := fun ℓ ω => by
    simp only [rv, StatePayoff.ind, hudef, StatePayoff.comp, Function.comp]; ring
  have hJu : ∀ ℓ : Ω → L.Lvl, J M u ℓ = ε * J M M.v ℓ := fun ℓ => by
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => hrvu ℓ ω)

  set F : Learning S := revealLG S hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hτ0F := hFG hτ0
  have hhF := hFG hh
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'

  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hle : ∀ᵐ ω ∂M.P, ω ∈ R → ℓs ω ≤ ℓbar ω := hcor F u hu
  have hge0 : ∀ᵐ ω ∂M.P, ω ∈ R → τ0 ω ≤ ℓs ω :=
    cond_ge0 hℓbar hfin hφ hwp hninf hh hu hR hRle (hK0 u hu) (hnd u hu) hτ0 hτ0h hτ0b hCm

  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd u hu (le_bot_iff.1 hobjge)

  have hstep1 : M.P (C ∩ {ω | ℓs ω < ℓbar ω}) ≠ 0 := by
    intro h0
    have hX0 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = ℓbar ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0, hle] with ω h1 h2 hc
      exact le_antisymm (h2 (hCR ω hc)) (not_lt.1 fun h3 => h1 ⟨hc, h3⟩)
    set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then min (τ0 ω) (ℓs ω) else ℓs ω with hP1def
    have hP1F : IsStopLevel F.F P1 := by
      refine isStopLevel_iff.2 fun l => ?_
      have e : {ω | P1 ω ≤ l} = {ω | ℓs ω ≤ l} ∪ (C ∩ {ω | τ0 ω ≤ l}) := by
        ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, hP1def]
        by_cases h' : ω ∈ C
        · rw [if_pos h', min_le_iff]; tauto
        · rw [if_neg h']; tauto
      rw [e]; exact (measurableSet_stop_le hℓsF l).union (reveal_C S (τ := τ0) C l)
    have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [hP1def]
      split_ifs with hc
      · exact le_min (hτ0h ω (hCR ω hc)) h1
      · exact h1
    have hP1C : ∀ᵐ ω ∂M.P, ω ∈ C → P1 ω = τ0 ω := by
      filter_upwards [hX0] with ω h1 hc
      simp only [hP1def, if_pos hc]
      rw [h1 hc]; exact min_eq_left (hA' ω (hCA ω hc)).1.le
    have hopt := hρs.1.2.2 P1 hP1F hP1h
    rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)] at hopt
    set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
    change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
      ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
    set p0 : Ω → ℝ := fun ω => (φ (τ0 ω) ω).toReal
    set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
    have hp0I : Integrable p0 M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ0, hτ0⟩)
    have hpbI : Integrable pb M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hτ⟩)
    have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
      funext ω; by_cases h' : ω ∈ Cᶜ
      · simp only [indicator_of_mem h', Φ, hP1def, if_neg (show ω ∉ C from h')]
      · simp only [indicator_of_notMem h']
    obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, -⟩ := reveal_decompG S hτ0 hCm hℓsF
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
      (eExp_negphi_ne_top_dec hφ hninf hs'G hs''G hs'eq hs''eq Cᶜ)
    have hx1 : eExp M.P (C.indicator (Φ P1)) = ((∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hp0I.neg.indicator hCm) ?_
      filter_upwards [hP1C] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    have hx2 : eExp M.P (C.indicator (Φ ℓs)) = ((∫ ω, C.indicator (fun ω => -pb ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hpbI.neg.indicator hCm) ?_
      filter_upwards [hX0] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1, hx2, hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hJd := J_diff_C M huW (measurable_stop hP1F) hℓsm (C := C) (ℓ1' := τ0) (ℓ2' := ℓbar)
      (ae_of_all _ fun ω hc => by simp only [hP1def, if_neg hc]) hP1C hX0
    have hI1 : Integrable (C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω)) M.P :=
      ((integrable_rv M huW hτ0m).sub (integrable_rv M huW hτm)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -p0 ω)) M.P := hp0I.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun ω => -pb ω)) M.P := hpbI.neg.indicator hCm
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hlo : ∀ ω, d / 2 * C.indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω) ω + C.indicator (fun ω => -p0 ω) ω -
          C.indicator (fun ω => -pb ω) ω := by
      intro ω
      by_cases h' : ω ∈ C
      · have hθ := hCθ ω h'
        simp only [indicator_of_mem h', rv, StatePayoff.ind, hθ, one_mul, sub_self, zero_mul,
          add_zero, mul_one, hug]
        have k := mul_le_mul_of_nonneg_left (hC1 (ℓbar ω) (τ0 ω)) hεpos.le
        have k2 := (hA' ω (hCA ω h')).2.2.2
        simp only [p0, pb] at k2 ⊢
        nlinarith
      · simp only [indicator_of_notMem h']; norm_num
    have hint := integral_mono (hc1.const_mul (d / 2)) ((hI1.add hI2).sub hI3) hlo
    have e2 := integral_sub (hI1.add hI2) hI3
    have e3 := integral_add hI1 hI2
    simp only [Pi.sub_apply, Pi.add_apply] at hint e2 e3
    rw [e2, e3, integral_const_mul, integral_indicator_const _ hCm, ← hJd] at hint
    simp only [smul_eq_mul, mul_one] at hint
    have hPC : 0 < M.P.real C := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
    nlinarith

  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  have hbge := sb_ge0 hℓbar huniq hfin hu hτ0 hτ0b hCm
  have hbne := sb_C_ne hτ hfin hu hτ0 hτ0b hCm hCθ fun ω hω => (hA' ω (hCA ω hω)).1
  set W : Set Ω := R ∩ {ω | h ω < ℓb ω} with hWdef
  have hWh : MeasurableSet[stopSigma F.F h] W := hRF.inter (ltS hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh

  have hP : ∫ ω in W, rv M M.v ℓb ω ∂M.P ≤ ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    have h1 := hW F u hu R hR
    have eW : R ∩ contEvent S (sandbox ℓbar) h F u = W := rfl
    rw [eW] at h1
    have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
      unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
    have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
      measurableSet_stopSigma_inter_le' hhF hℓsF hWh
    have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
      filter_upwards [hℓh] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    exact h1

  set ℓs3 : Ω → L.Lvl := fun ω => min (max (ℓs ω) (h ω)) (ℓbar ω) with hℓs3def
  have hℓs3F : IsStopLevel F.F ℓs3 := isStopLevel_min (isStopLevel_max hℓsF hhF) hτF
  set Y : Set Ω := C ∩ {ω | τ0 ω ≤ ℓs3 ω} with hYdef
  have hYτ0 : MeasurableSet[stopSigma F.F τ0] Y :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (leS hτ0F hℓs3F)
  have hY : MeasurableSet[stopSigma F.F ℓs3] Y := by
    have := measurableSet_stopSigma_inter_le' hτ0F hℓs3F hYτ0
    rwa [inter_eq_left.2 fun ω hω => hω.2] at this
  have hYm : MeasurableSet Y := stopSigma_le _ _ _ hY
  set ℓ3 : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓs3 ω with hℓ3def
  have hℓ3F : IsStopLevel F.F ℓ3 := isStopLevel_piece2 hℓs3F hτF hY fun ω _ => min_le_right _ _
  have hℓ3le : ∀ ω, ℓ3 ω ≤ ℓbar ω := fun ω => by
    simp only [hℓ3def]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓ3 ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hℓ3F hℓbF hWh hWb fun ω hω => by
    simp only [hℓ3def]
    split_ifs
    · exact hRle ω hω.1
    · exact le_min (le_max_right _ _) (hRle ω hω.1)
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hmdef]; split_ifs
    · exact hℓ3le ω
    · exact h1
  have hsbopt := hLb.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
    EReal.coe_le_coe_iff, hJu, hJu] at hsbopt
  have hJv : J M M.v m ≤ J M M.v ℓb := le_of_mul_le_mul_left hsbopt hεpos
  have hJm := J_diff_C M hvW (measurable_stop hmF) (measurable_stop hℓbF) (C := W) (ℓ1' := ℓ3)
    (ℓ2' := ℓb) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hI3 := integrable_rv M hvW (measurable_stop hℓ3F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  have hIs := integrable_rv M hvW hℓsm
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIb.integrableOn] at hJm

  have hD : 0 < ∫ ω, W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) := by
      filter_upwards [hℓh, hle] with ω h1 h2
      by_cases hω : ω ∈ W
      · simp only [Pi.zero_apply, indicator_of_mem hω, sub_nonneg]
        have hs3 : ℓs3 ω = ℓs ω := by
          simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hω.1)]
        by_cases hy : ω ∈ Y
        · have hθ := hCθ ω hy.1
          have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
          rw [rv_one M.v hθ, rv_one M.v hθ, e3]
          exact good_le M.hv (h2 hω.1)
        · have e3 : ℓ3 ω = ℓs ω := by simp only [hℓ3def, if_neg hy]; exact hs3
          show M.v.ind (M.θ ω) (ℓs ω) ≤ M.v.ind (M.θ ω) (ℓ3 ω)
          rw [e3]
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω)) M.P :=
      (hI3.sub hIs).indicator hWm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hstep1) (measure_mono_ae ?_)
    filter_upwards [hℓh, hle, hge0, hbge, hbne] with ω h1 h2 h3 h4 h5 hω
    obtain ⟨hc, hlt⟩ := hω
    have hR' := hCR ω hc
    have hb : h ω < ℓb ω :=
      lt_of_le_of_lt (hτ0h ω hR') (lt_of_le_of_ne h4 (fun e => h5 hc e.symm))
    have hw : ω ∈ W := ⟨hR', hb⟩
    have hs3 : ℓs3 ω = ℓs ω := by
      simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hR')]
    have hy : ω ∈ Y := ⟨hc, show τ0 ω ≤ ℓs3 ω by rw [hs3]; exact h3 hR'⟩
    show W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ≠ 0
    rw [indicator_of_mem hw]
    have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
    have hθ := hCθ ω hc
    rw [rv_one M.v hθ, rv_one M.v hθ, e3]
    exact (sub_pos.2 (good_lt M.hv hlt)).ne'
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIs.integrableOn] at hD
  linarith

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in

theorem cond_reverse_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : ¬ L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω)
    (hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0) {d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', h ω < τ0 ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      (φ (τ0 ω) ω = ⊤ ∨ (φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
        (φ (ℓbar ω) ω).toReal + d ≤ (φ (τ0 ω) ω).toReal))) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hτ
  have hτ0m := measurable_stop hτ0
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hA'm : MeasurableSet A' := S.G.le topL _ hA'G

  set C : Set Ω := A' ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hA'm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCpos : M.P C ≠ 0 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hA'G) hA'pos
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCR : ∀ ω ∈ C, ω ∈ R := fun ω h => hA'R h.1

  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hub : ∀ x, u.bad x = ε * M.v.bad x := fun x => rfl
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω = ε * rv M M.v ℓ ω := fun ℓ ω => by
    simp only [rv, StatePayoff.ind, hudef, StatePayoff.comp, Function.comp]; ring
  have hJu : ∀ ℓ : Ω → L.Lvl, J M u ℓ = ε * J M M.v ℓ := fun ℓ => by
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => hrvu ℓ ω)

  set F : Learning S := revealLG S hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hτ0F := hFG hτ0
  have hhF := hFG hh
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'

  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hle : ∀ᵐ ω ∂M.P, ω ∈ R → ℓs ω ≤ ℓbar ω := hcor F u hu
  have hge0 : ∀ᵐ ω ∂M.P, ω ∈ R → τ0 ω ≤ ℓs ω :=
    cond_ge0 hℓbar hfin hφ hwp hninf hh hu hR hRle (hK0 u hu) (hnd u hu) hτ0 hτ0h hτ0b hCm

  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd u hu (le_bot_iff.1 hobjge)

  have hstep1 : M.P (C ∩ {ω | τ0 ω < ℓs ω}) ≠ 0 := by
    intro h0
    have hX0 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = τ0 ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0, hge0] with ω h1 h2 hc
      exact le_antisymm (not_lt.1 fun h3 => h1 ⟨hc, h3⟩) (h2 (hCR ω hc))
    by_cases hT : M.P (C ∩ {ω | φ (τ0 ω) ω = ⊤}) = 0
    swap
    · apply hΨℓ
      have hBm : MeasurableSet (C ∩ {ω | φ (τ0 ω) ω = ⊤}) :=
        hCm.inter (phi_stop_measurable hφ.2.1 F hτ0F (measurableSet_singleton ⊤))
      refine eExp_eq_bot_of_ae M.P hBm hT ?_
      filter_upwards [hX0] with ω h1 hω
      show -φ (ℓs ω) ω = ⊥
      rw [h1 hω.1, show φ (τ0 ω) ω = ⊤ from hω.2]
      rfl
    have hreal : ∀ᵐ ω ∂M.P, ω ∈ C → φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
        (φ (ℓbar ω) ω).toReal + d ≤ (φ (τ0 ω) ω).toReal := by
      rw [measure_eq_zero_iff_ae_notMem] at hT
      filter_upwards [hT] with ω h1 hc
      rcases (hA' ω (hCA ω hc)).2.2 with h2 | h2
      · exact absurd ⟨hc, h2⟩ h1
      · exact h2
    set Y : Set Ω := (C ∩ {ω | τ0 ω ≤ ℓs ω}) ∩ {ω | ℓs ω ≤ ℓbar ω} with hYdef
    have hYτ0 : MeasurableSet[stopSigma F.F τ0] (C ∩ {ω | τ0 ω ≤ ℓs ω}) :=
      (C_mem_stopSigma S hfin hτ0 hCm).inter (leS hτ0F hℓsF)
    have hY1 : MeasurableSet[stopSigma F.F ℓs] (C ∩ {ω | τ0 ω ≤ ℓs ω}) := by
      have := measurableSet_stopSigma_inter_le' hτ0F hℓsF hYτ0
      have e : C ∩ {ω | τ0 ω ≤ ℓs ω} ∩ {ω | τ0 ω ≤ ℓs ω} = C ∩ {ω | τ0 ω ≤ ℓs ω} := by
        rw [inter_assoc, inter_self]
      rwa [e] at this
    have hY : MeasurableSet[stopSigma F.F ℓs] Y := hY1.inter (leS hℓsF hτF)
    set P1 : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓs ω with hP1def
    have hP1F : IsStopLevel F.F P1 := isStopLevel_piece2 hℓsF hτF hY fun ω hω => hω.2
    have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [hP1def]
      split_ifs with hy
      · exact h1.trans hy.2
      · exact h1
    have hP1C : ∀ᵐ ω ∂M.P, ω ∈ C → P1 ω = ℓbar ω := by
      filter_upwards [hX0] with ω h1 hc
      have hy : ω ∈ Y := ⟨⟨hc, show τ0 ω ≤ ℓs ω by rw [h1 hc]⟩,
        show ℓs ω ≤ ℓbar ω by rw [h1 hc]; exact hτ0b ω⟩
      simp only [hP1def, if_pos hy]
    have hopt := hρs.1.2.2 P1 hP1F hP1h
    rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)] at hopt
    set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
    change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
      ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
    set p0 : Ω → ℝ := fun ω => (φ (τ0 ω) ω).toReal
    set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
    have hp0I : Integrable p0 M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ0, hτ0⟩)
    have hpbI : Integrable pb M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hτ⟩)
    have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
      funext ω; by_cases h' : ω ∈ Cᶜ
      · have hy : ω ∉ Y := fun hy => h' hy.1.1
        simp only [indicator_of_mem h', Φ, hP1def, if_neg hy]
      · simp only [indicator_of_notMem h']
    obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, -⟩ := reveal_decompG S hτ0 hCm hℓsF
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
      (eExp_negphi_ne_top_dec hφ hninf hs'G hs''G hs'eq hs''eq Cᶜ)
    have hx1 : eExp M.P (C.indicator (Φ P1)) = ((∫ ω, C.indicator (fun ω => -pb ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hpbI.neg.indicator hCm) ?_
      filter_upwards [hP1C] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    have hx2 : eExp M.P (C.indicator (Φ ℓs)) = ((∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hp0I.neg.indicator hCm) ?_
      filter_upwards [hX0, hreal] with ω hω hr
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hr h').1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1, hx2, hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hJd := J_diff_C M huW (measurable_stop hP1F) hℓsm (C := C) (ℓ1' := ℓbar) (ℓ2' := τ0)
      (ae_of_all _ fun ω hc => by
        have hy : ω ∉ Y := fun hy => hc hy.1.1
        simp only [hP1def, if_neg hy]) hP1C hX0
    have hI1 : Integrable (C.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω)) M.P :=
      ((integrable_rv M huW hτm).sub (integrable_rv M huW hτ0m)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -pb ω)) M.P := hpbI.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun ω => -p0 ω)) M.P := hp0I.neg.indicator hCm
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hlo : ∀ᵐ ω ∂M.P, d / 2 * C.indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) ω + C.indicator (fun ω => -pb ω) ω -
          C.indicator (fun ω => -p0 ω) ω := by
      filter_upwards [hreal] with ω hre
      by_cases h' : ω ∈ C
      · have hθ := hCθ ω h'
        have hr : ∀ (w : StatePayoff) (ℓ : Ω → L.Lvl), rv M w ℓ ω = w.bad (ℓ ω) :=
          fun w ℓ => rv_zero w hθ
        simp only [indicator_of_mem h', hr, hub, mul_one]
        have k := mul_le_mul_of_nonneg_left (hC1 (τ0 ω) (ℓbar ω)) hεpos.le
        have k2 := (hre h').2
        simp only [p0, pb] at k2 ⊢
        nlinarith
      · simp only [indicator_of_notMem h']; norm_num
    have hint := integral_mono_ae (hc1.const_mul (d / 2)) ((hI1.add hI2).sub hI3) hlo
    have e2 := integral_sub (hI1.add hI2) hI3
    have e3 := integral_add hI1 hI2
    simp only [Pi.sub_apply, Pi.add_apply] at hint e2 e3
    rw [e2, e3, integral_const_mul, integral_indicator_const _ hCm, ← hJd] at hint
    simp only [smul_eq_mul, mul_one] at hint
    have hPC : 0 < M.P.real C := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
    nlinarith

  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  have hbge := sb_ge0 hℓbar huniq hfin hu hτ0 hτ0b hCm
  set W : Set Ω := R ∩ {ω | h ω < ℓb ω} with hWdef
  have hWh : MeasurableSet[stopSigma F.F h] W := hRF.inter (ltS hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh

  have hP : ∫ ω in W, rv M M.v ℓb ω ∂M.P ≤ ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    have h1 := hW F u hu R hR
    have eW : R ∩ contEvent S (sandbox ℓbar) h F u = W := rfl
    rw [eW] at h1
    have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
      unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
    have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
      measurableSet_stopSigma_inter_le' hhF hℓsF hWh
    have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
      filter_upwards [hℓh] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    exact h1

  set ℓs3 : Ω → L.Lvl := fun ω => min (max (ℓs ω) (h ω)) (ℓbar ω) with hℓs3def
  have hℓs3F : IsStopLevel F.F ℓs3 := isStopLevel_min (isStopLevel_max hℓsF hhF) hτF
  set ℓ3 : Ω → L.Lvl := fun ω => if ω ∈ C then min (τ0 ω) (ℓs3 ω) else ℓs3 ω with hℓ3def
  have hℓ3F : IsStopLevel F.F ℓ3 := by
    refine isStopLevel_iff.2 fun l => ?_
    have e : {ω | ℓ3 ω ≤ l} = {ω | ℓs3 ω ≤ l} ∪ (C ∩ {ω | τ0 ω ≤ l}) := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, hℓ3def]
      by_cases h' : ω ∈ C
      · rw [if_pos h', min_le_iff]; tauto
      · rw [if_neg h']; tauto
    rw [e]; exact (measurableSet_stop_le hℓs3F l).union (reveal_C S (τ := τ0) C l)
  have hℓ3le : ∀ ω, ℓ3 ω ≤ ℓbar ω := fun ω => by
    simp only [hℓ3def]; split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓ3 ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hℓ3F hℓbF hWh hWb fun ω hω => by
    have h2 : h ω ≤ ℓs3 ω := le_min (le_max_right _ _) (hRle ω hω.1)
    simp only [hℓ3def]
    split_ifs with hc
    · exact le_min (hτ0h ω hω.1) h2
    · exact h2
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hmdef]; split_ifs
    · exact hℓ3le ω
    · exact h1
  have hsbopt := hLb.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
    EReal.coe_le_coe_iff, hJu, hJu] at hsbopt
  have hJv : J M M.v m ≤ J M M.v ℓb := le_of_mul_le_mul_left hsbopt hεpos
  have hJm := J_diff_C M hvW (measurable_stop hmF) (measurable_stop hℓbF) (C := W) (ℓ1' := ℓ3)
    (ℓ2' := ℓb) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hI3 := integrable_rv M hvW (measurable_stop hℓ3F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  have hIs := integrable_rv M hvW hℓsm
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIb.integrableOn] at hJm

  have hD : 0 < ∫ ω, W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) := by
      filter_upwards [hℓh, hle, hge0] with ω h1 h2 h3
      by_cases hω : ω ∈ W
      · simp only [Pi.zero_apply, indicator_of_mem hω, sub_nonneg]
        have hs3 : ℓs3 ω = ℓs ω := by
          simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hω.1)]
        by_cases hc : ω ∈ C
        · have hθ := hCθ ω hc
          have e3 : ℓ3 ω = τ0 ω := by
            simp only [hℓ3def, if_pos hc]; rw [hs3]; exact min_eq_left (h3 hω.1)
          rw [rv_zero M.v hθ, rv_zero M.v hθ, e3]
          exact bad_le M.hv (h3 hω.1)
        · have e3 : ℓ3 ω = ℓs ω := by simp only [hℓ3def, if_neg hc]; exact hs3
          show M.v.ind (M.θ ω) (ℓs ω) ≤ M.v.ind (M.θ ω) (ℓ3 ω)
          rw [e3]
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω)) M.P :=
      (hI3.sub hIs).indicator hWm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hstep1) (measure_mono_ae ?_)
    filter_upwards [hℓh, hle, hge0, hbge] with ω h1 h2 h3 h4 hω
    obtain ⟨hc, hlt⟩ := hω
    have hR' := hCR ω hc
    have hb : h ω < ℓb ω := lt_of_lt_of_le (hA' ω (hCA ω hc)).1 h4
    have hw : ω ∈ W := ⟨hR', hb⟩
    have hs3 : ℓs3 ω = ℓs ω := by
      simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hR')]
    have e3 : ℓ3 ω = τ0 ω := by
      simp only [hℓ3def, if_pos hc]; rw [hs3]; exact min_eq_left (h3 hR')
    show W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ≠ 0
    rw [indicator_of_mem hw]
    have hθ := hCθ ω hc
    rw [rv_zero M.v hθ, rv_zero M.v hθ, e3]
    exact (sub_pos.2 (bad_lt M.hv hlt)).ne'
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIs.integrableOn] at hD
  linarith

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma rv_max_min' (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  simp only [rv]
  rcases le_total (a ω) (b ω) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

end T3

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
open scoped ENNReal NNReal

namespace RobustTechReg

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open PathAux in

theorem debut_stop_glb (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl m0) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (E : Set (L.Lvl × Ω)) (hE : ProgMeasurableSet E G) :
    ∃ s : Ω → L.Lvl, IsStopLevel G s ∧ ∀ᵐ ω ∂P,
      (∀ l, (l, ω) ∈ E → s ω ≤ l) ∧
      ((∃ l, (l, ω) ∈ E) → ∀ l' : L.Lvl, (∀ l, (l, ω) ∈ E → l' ≤ l) → l' ≤ s ω) := by
  classical
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  haveI : L.carrier.OrdConnected := by rw [hL]; exact ordConnected_Icc
  haveI : Inhabited L.carrier := ⟨L.bot⟩
  haveI : PolishSpace L.Lvl := L.isCompact.isClosed.polishSpace
  haveI : G.IsRightContinuous := isRightContinuous_mathlib G hG
  set topL : L.Lvl := ⟨L.top, PathAux.topMem L⟩ with htopL
  set Sec : Ω → Set L.Lvl := fun ω => {j | L.bot ≤ j ∧ (j, ω) ∈ E} with hSec
  have hSecb : ∀ ω, BddBelow (Sec ω) := fun ω => ⟨L.bot, fun j hj => hj.1⟩
  set s : Ω → L.Lvl := fun ω => if (Sec ω).Nonempty then sInf (Sec ω) else topL with hs
  have hsle : ∀ ω l, l ∈ Sec ω → s ω ≤ l := fun ω l hl => by
    have hne : (Sec ω).Nonempty := ⟨l, hl⟩
    simp only [hs, if_pos hne]
    exact csInf_le (hSecb ω) hl
  have hsge : ∀ ω (l' : L.Lvl), (Sec ω).Nonempty → (∀ l, l ∈ Sec ω → l' ≤ l) → l' ≤ s ω :=
    fun ω l' hne hl' => by
      simp only [hs, if_pos hne]
      exact le_csInf hne hl'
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
  filter_upwards [hs'eq] with ω heq
  rw [heq]
  refine ⟨fun l hl => hsle ω l ⟨PathAux.bot_le' l, hl⟩, fun ⟨l0, hl0⟩ l' hl' => ?_⟩
  exact hsge ω l' ⟨l0, PathAux.bot_le' l0, hl0⟩ fun l hl => hl' l hl.2

lemma lt_prog {G : Filtration L.Lvl m0} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) (c : EReal) :
    ProgMeasurableSet {p : L.Lvl × Ω | φ p.1 p.2 < c} G := by
  intro t
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G t)]
      (fun p : Set.Iic t × Ω => φ p.1 p.2) := (hprog t).measurable
  have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      ((fun p : Set.Iic t × Ω => φ p.1 p.2) ⁻¹' Iio c) := hφm measurableSet_Iio
  convert ((stronglyMeasurable_const (b := (1 : ℕ))).indicator hm) using 1
  ext p
  simp only [Function.curry, Set.indicator, mem_setOf_eq, mem_preimage, mem_Iio]

lemma toReal_gt_of {x : EReal} {r : ℝ} {n : ℕ} (h1 : (r : EReal) < x) (h2 : x ≤ (n : EReal)) :
    r < x.toReal := by
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (by exact_mod_cast h2)
  have hxb : x ≠ ⊥ := ne_bot_of_gt h1
  rw [← EReal.coe_toReal hxt hxb] at h1
  exact EReal.coe_lt_coe_iff.1 h1

theorem exists_fin_stop (hinf : ¬ L.carrier.Finite) {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ∃ ρ : Ω → L.Lvl, IsStopLevel S.G ρ ∧ (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) ∧
      ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
  classical
  haveI := M.isProb
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  have htopb : L.top = b := by unfold TechSpace.top; rw [hL]; exact csSup_Icc hab
  have hlsc := hφ.1.2.1
  have hprog : IsStronglyProgressive S.G φ := hφ.2.1
  set ψ : L.Lvl → Ω → EReal := locR φ h univ with hψdef
  have hψprog : IsStronglyProgressive S.G ψ := locR_prog hprog hh MeasurableSet.univ
  have hψlsc := locR_lsc hlsc h univ
  have hψ : ∀ l ω, ψ l ω = if h ω ≤ l then φ l ω else ⊤ := fun l ω => by
    simp only [hψdef, locR, mem_univ, true_and]

  obtain ⟨s, hsG, hsae⟩ := debut_stop_glb hinf S.G S.G_rc M.P
    {p : L.Lvl × Ω | ψ p.1 p.2 < ⊤} (lt_prog hψprog ⊤)

  have hρ : ∀ n : ℕ, ∃ ρ : Ω → L.Lvl, IsStopLevel S.G ρ ∧ ∀ᵐ ω ∂M.P,
      ∀ l, ψ l ω ≤ (n : EReal) → ψ (ρ ω) ω ≤ (n : EReal) ∧ ρ ω ≤ l := fun n => by
    obtain ⟨ρ, hρG, hρae⟩ := debut_stop hinf S.G S.G_rc M.P _ (le_prog hψprog (n : EReal))
      (le_closed hψlsc (n : EReal))
    exact ⟨ρ, hρG, hρae⟩
  choose ρ hρG hρae using hρ
  have hρall := ae_all_iff.2 hρae

  obtain ⟨C, hC⟩ := hφ.1.2.2.2.2
  have hmarkov : ∀ n : ℕ, ∀ Mr : ℝ, 0 < Mr →
      ENNReal.ofReal Mr * M.P {ω | Mr < (φ (ρ n ω) ω).toReal} ≤ C := by
    intro n Mr hMr
    have hb := hC ⟨ρ n, hρG n⟩
    rw [eLpNorm_one_eq_lintegral_enorm] at hb
    have hmeas : AEMeasurable (fun ω => ‖(φ (ρ n ω) ω).toReal‖ₑ) M.P :=
      ((phi_stop_measurable hφ.2.1 ⟨S.G, S.G_rc, fun _ => le_rfl⟩ (hρG n)).ereal_toReal).enorm.aemeasurable
    refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal Mr)).trans hb)
    have hsub : {ω | Mr < (φ (ρ n ω) ω).toReal} ⊆
        {ω | ENNReal.ofReal Mr ≤ ‖(φ (ρ n ω) ω).toReal‖ₑ} := fun ω hω => by
      simp only [mem_setOf_eq] at hω ⊢
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))
    gcongr _ * ?_
    exact measure_mono hsub

  have hQae : ∀ᵐ ω ∂M.P, ∃ l, h ω ≤ l ∧ φ l ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    by_contra hno; push_neg at hno
    exact hω hno
  have hpath : ∀ᵐ ω ∂M.P, h ω ≤ s ω ∧ (φ (s ω) ω = ⊤ →
      ∀ Mr : ℝ, ∃ n0 : ℕ, ∀ n, n0 ≤ n → Mr < (φ (ρ n ω) ω).toReal) := by
    filter_upwards [hsae, hρall, hQae] with ω hs1 hρ1 hq
    obtain ⟨hlow, hglb⟩ := hs1
    obtain ⟨l0, hl0h, hl0f⟩ := hq
    have hl0E : ψ l0 ω < ⊤ := by rw [hψ, if_pos hl0h]; exact lt_top_iff_ne_top.2 hl0f
    have hex : ∃ l, ((l, ω) : L.Lvl × Ω) ∈ {p : L.Lvl × Ω | ψ p.1 p.2 < ⊤} := ⟨l0, hl0E⟩
    have hhs : h ω ≤ s ω := hglb hex (h ω) fun l hl => by
      by_contra hc
      have : ψ l ω = ⊤ := by rw [hψ, if_neg hc]
      exact absurd hl (by simp only [mem_setOf_eq, this, lt_self_iff_false, not_false_eq_true])
    refine ⟨hhs, fun htop Mr => ?_⟩
    have hev := hψlsc ω (s ω) (Mr : EReal) (by
      show (Mr : EReal) < ψ (s ω) ω
      rw [hψ, if_pos hhs, htop]; exact EReal.coe_lt_top _)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev

    have hnear : ∃ l, ψ l ω < ⊤ ∧ (l : ℝ) < (s ω : ℝ) + δ := by
      by_contra hno
      push_neg at hno
      by_cases hst : (s ω : ℝ) < L.top
      · set x : ℝ := min ((s ω : ℝ) + δ / 2) L.top
        have hsL : (s ω : ℝ) ∈ Icc a b := by rw [← hL]; exact (s ω).2
        have hxL : x ∈ L.carrier := by
          rw [hL]
          refine ⟨hsL.1.trans (le_min (by linarith) hst.le), ?_⟩
          rw [← htopb]; exact min_le_right _ _
        have h1 := hglb hex ⟨x, hxL⟩ fun l hl => by
          have := hno l hl
          show x ≤ (l : ℝ)
          exact (min_le_left _ _).trans (by linarith)
        have h2 : x ≤ (s ω : ℝ) := h1
        have : (s ω : ℝ) < x := lt_min (by linarith) hst
        linarith
      · have h1 := hlow l0 hl0E
        have h2 := hno l0 hl0E
        have h3 : (l0 : ℝ) ≤ L.top := PathAux.le_top' l0.2
        have h4 : (s ω : ℝ) ≤ l0 := h1
        push_neg at hst
        linarith
    obtain ⟨l1, hl1E, hl1δ⟩ := hnear
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, ψ l1 ω ≤ (n0 : EReal) := by
      by_cases hb : ψ l1 ω = ⊥
      · exact ⟨0, by rw [hb]; exact bot_le⟩
      · obtain ⟨n0, hn0⟩ := exists_nat_ge (ψ l1 ω).toReal
        refine ⟨n0, ?_⟩
        rw [← EReal.coe_toReal hl1E.ne hb]
        exact_mod_cast hn0
    refine ⟨n0, fun n hn => ?_⟩
    have hle : ψ l1 ω ≤ (n : EReal) := hn0.trans (by exact_mod_cast hn)
    obtain ⟨hρn, hρl⟩ := hρ1 n l1 hle
    have hρE : ψ (ρ n ω) ω < ⊤ := lt_of_le_of_lt hρn (EReal.coe_lt_top _)
    have hsρ : s ω ≤ ρ n ω := hlow _ hρE
    have hdist : dist (ρ n ω) (s ω) < δ := by
      have e1 : (s ω : ℝ) ≤ ρ n ω := hsρ
      have e2 : (ρ n ω : ℝ) ≤ l1 := hρl
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hgt := hball hdist
    exact toReal_gt_of (show (Mr : EReal) < φ (ρ n ω) ω by
        have hhρ : h ω ≤ ρ n ω := by
          by_contra hc
          have : ψ (ρ n ω) ω = ⊤ := by rw [hψ, if_neg hc]
          rw [this] at hρE; exact absurd hρE (lt_irrefl _)
        have : (Mr : EReal) < ψ (ρ n ω) ω := hgt
        rwa [hψ, if_pos hhρ] at this)
      (show φ (ρ n ω) ω ≤ (n : EReal) by
        have hhρ : h ω ≤ ρ n ω := by
          by_contra hc
          have : ψ (ρ n ω) ω = ⊤ := by rw [hψ, if_neg hc]
          rw [this] at hρE; exact absurd hρE (lt_irrefl _)
        have := hρn; rwa [hψ, if_pos hhρ] at this)
  refine ⟨s, hsG, ?_, ?_⟩
  · filter_upwards [hpath] with ω hω; exact hω.1

  set N : Set Ω := {ω | h ω ≤ s ω ∧ (φ (s ω) ω = ⊤ →
      ∀ Mr : ℝ, ∃ n0 : ℕ, ∀ n, n0 ≤ n → Mr < (φ (ρ n ω) ω).toReal)} ∩ {ω | φ (s ω) ω = ⊤}
  have hNbound : ∀ k : ℕ, ((k : ℝ≥0∞) + 1) * M.P N ≤ C := by
    intro k
    set Mr : ℝ := (k : ℝ) + 1
    have hMr : 0 < Mr := by positivity
    have hsub : N ⊆ ⋃ n0 : ℕ, ⋂ n ∈ Ici n0, {ω | Mr < (φ (ρ n ω) ω).toReal} := fun ω hω => by
      obtain ⟨n0, hn0⟩ := hω.1.2 hω.2 Mr
      exact mem_iUnion.2 ⟨n0, mem_iInter₂.2 fun n hn => hn0 n hn⟩
    have hmono : Monotone fun n0 : ℕ => ⋂ n ∈ Ici n0, {ω | Mr < (φ (ρ n ω) ω).toReal} :=
      fun i j hij => biInter_subset_biInter_left fun n hn => le_trans hij hn
    have hU : M.P (⋃ n0 : ℕ, ⋂ n ∈ Ici n0, {ω | Mr < (φ (ρ n ω) ω).toReal}) ≤
        C / ENNReal.ofReal Mr := by
      rw [hmono.measure_iUnion]
      refine iSup_le fun n0 => ?_
      refine (measure_mono (biInter_subset_of_mem (mem_Ici.2 le_rfl))).trans ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp [hMr])) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact hmarkov n0 Mr hMr
    have e : ENNReal.ofReal Mr = (k : ℝ≥0∞) + 1 := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [← e, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simp [hMr]))
      (Or.inl ENNReal.ofReal_ne_top)]
    exact (measure_mono hsub).trans hU
  have hN0 : M.P N = 0 := by
    by_contra hpos
    have hfinC : (C : ℝ≥0∞) / M.P N ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hpos
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hfinC
    have h1 := hNbound k
    have h2 : (C : ℝ≥0∞) < ((k : ℝ≥0∞) + 1) * M.P N := by
      rw [ENNReal.div_lt_iff (Or.inl hpos) (Or.inl (measure_ne_top _ _))] at hk
      refine hk.trans_le ?_
      gcongr
      exact le_self_add
    exact absurd h1 (not_le.2 h2)
  rw [measure_eq_zero_iff_ae_notMem] at hN0
  filter_upwards [hN0, hpath] with ω h1 h2 htop
  exact h1 ⟨h2, htop⟩

end T3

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

namespace T3

open Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma cond_fin_bar_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥) :
    ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≠ ⊤ := by
  classical
  by_contra hcon
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  set ℓc := contLStar S G0 u φ h
  have hB : MeasurableSet {ω | φ (ℓc ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 G0 hρc.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓc ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hK0u) h0)
    simp only [mem_setOf_eq, _root_.not_imp, ne_eq, not_not] at hω
    by_cases he : ℓc ω = ℓbar ω
    · right; show φ (ℓc ω) ω = ⊤; rw [he]; exact hω.2
    · left; simp only [mem_setOf_eq, _root_.not_imp]; exact ⟨hω.1, he⟩
  apply hcbot
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

open Classical in
theorem cond_option_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := ltS hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (cond_hard_limit hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hτ hR hRle hK0 hlim F hu
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => hndA u hu
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar_nd hφ hwp hh hu1 (hK0 _ hu1) (hndA _ hu1)
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hlev : ∀ sa : Ω → L.Lvl, IsStopLevel S.G sa → (∀ ω ∈ R, h ω ≤ sa ω ∧ sa ω ≤ ℓbar ω) →
      ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≤ φ (sa ω) ω := by
    intro sa hsa hsaR
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) (sa ω)) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh hsa) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (fun ω => φ (sa ω) ω) := phi_stop_meas_G hφ.2.1 hsa
    have hsaG := measurable_stop_G hsa
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω ≤ sa ω} ∩ {ω | sa ω < ℓbar ω} ∩
      ({ω | φ (sa ω) ω ≠ ⊤ ∧ φ (sa ω) ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥}) ∩
      {ω | ((((φ (sa ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ (ℓbar ω) ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (measurableSet_le hhG hsaG)).inter (measurableSet_lt hsaG hτG)).inter
        (((hφa (measurableSet_singleton ⊤).compl).inter (hφa (measurableSet_singleton ⊥).compl)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl)))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφa.ereal_toReal.add measurable_const)) hφτ
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_option_core hℓbar huniq hp0 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = sa ω := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2, min_eq_left hω.1.1.2.le]
      rw [hta]
      exact ⟨hω.1.1.2, (EReal.coe_toReal hω.1.2.1.1 hω.1.2.1.2).symm,
        (EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2).symm, by
          have h1 := hω.2
          simp only [mem_setOf_eq] at h1
          rw [← EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2] at h1
          exact EReal.coe_le_coe_iff.1 h1⟩
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb, hninf _ hsa] with ω hω hf hb hab hR'
    obtain ⟨hha, hsle⟩ := hsaR ω hR'
    rcases eq_or_lt_of_le hsle with e | ha
    · rw [e]
    by_contra hne
    have hgt : φ (sa ω) ω < φ (ℓbar ω) ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    have hat : φ (sa ω) ω ≠ ⊤ := ne_top_of_lt hgt
    set x := (φ (sa ω) ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ (sa ω) ω = (x : EReal) := (EReal.coe_toReal hat hab).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    rw [hx, hy] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    apply hω
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, ⟨hat, hab⟩, ⟨hft, hb⟩⟩, ?_⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [pathwise_le_R hfin hφ hh hτ hR hRle hlev] with ω hω hR' l hl1 hl2
  exact hω l hR' hl1 hl2

open Classical in
theorem cond_flat_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω ∧
      ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := ltS hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (cond_hard_limit hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hτ hR hRle hK0 hlim F hu
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => hndA u hu
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar_nd hφ hwp hh hu1 (hK0 _ hu1) (hndA _ hu1)
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hopt := cond_option_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hndA hW
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω < a → a ≤ ℓbar ω → φ a ω ≤ φ (ℓbar ω) ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω < a} ∩ {ω | a ≤ ℓbar ω} ∩
      {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
      {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iio)).inter (hτG measurableSet_Ici)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφτ.ereal_toReal.add measurable_const)) hφa
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_reverse_core hℓbar huniq hp0 hp1 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2.le, min_eq_left hω.1.1.2]
      rw [hta]
      have h1 : ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω := hω.2
      refine ⟨hω.1.1.1.2, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
      by_cases htop : φ a ω = ⊤
      · exact Or.inl htop
      · have hbot : φ a ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
        right
        refine ⟨(EReal.coe_toReal htop hbot).symm, ?_⟩
        rw [← EReal.coe_toReal htop hbot] at h1
        have := EReal.coe_le_coe_iff.1 h1
        linarith
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb] with ω hω hf hb hR' hha ha
    by_contra hne
    have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    set y := (φ (ℓbar ω) ω).toReal
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    apply hω
    by_cases htop : φ a ω = ⊤
    · refine mem_iUnion.2 ⟨0, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
      show _ ≤ φ a ω
      rw [htop]; exact le_top
    have hab : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
    set x := (φ a ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal htop hab).symm
    rw [hx, hy] at hgt
    have hxy : y < x := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - y))
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
    show ((y + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
    rw [hx]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < x - y := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ x - y := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  obtain ⟨Dd, hDdc, hDd⟩ := PathAux.exists_rightDense L
  haveI : Countable Dd := hDdc.to_subtype
  have hlevD : ∀ᵐ ω ∂M.P, ∀ a : Dd, ω ∈ R → h ω < (a : L.Lvl) → (a : L.Lvl) ≤ ℓbar ω →
      φ a ω ≤ φ (ℓbar ω) ω := ae_all_iff.2 fun a => hlev a
  have hlsc := hφ.1.2.1
  filter_upwards [hlevD, hopt] with ω hω ho hR'
  refine ⟨ho hR' (h ω) le_rfl hR'.le, fun l hl1 hl2 => le_antisymm ?_ (ho hR' l hl1.le hl2)⟩
  by_contra hne
  have hgt : φ (ℓbar ω) ω < φ l ω := lt_of_not_ge hne
  have hlb : l < ℓbar ω := by
    rcases hl2.lt_or_eq with e | e
    · exact e
    · rw [e] at hgt; exact absurd hgt (lt_irrefl _)
  have hev := hlsc ω l _ hgt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlb' : (l : ℝ) < (ℓbar ω : ℝ) := hlb
  obtain ⟨d, hdD, hld, hdl⟩ := hDd l (min ε ((ℓbar ω : ℝ) - l)) (lt_min hε (by linarith))
  have hd1 : (d : ℝ) < l + ε := hdl.trans_le (by linarith [min_le_left ε ((ℓbar ω : ℝ) - l)])
  have hd2 : (d : ℝ) < (ℓbar ω : ℝ) := hdl.trans_le (by linarith [min_le_right ε ((ℓbar ω : ℝ) - l)])
  have hld' : (l : ℝ) ≤ d := hld
  have hdist : dist d l < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have h1 := hball hdist
  have h2 := hω ⟨d, hdD⟩ hR' (lt_of_lt_of_le hl1 hld) (le_of_lt (show d < ℓbar ω from hd2))
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

open Classical in
theorem cond_cont_between_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < lstar S F u (sandbox ℓbar) ω →
      lstar S F u (sandbox ℓbar) ω ≤ contLStar S F u φ h ω ∧ contLStar S F u φ h ω ≤ ℓbar ω := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hτm := measurable_stop hτ
  have huW : ContW L u := contW_of_prefs L M.hv hu
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S G0 u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hnd : agentObj S G0 u φ (contLStar S G0 u φ h) ≠ ⊥ :=
    hndA u hu
  have hflat := cond_flat_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hndA hW
  have hcor := (cond_corollary2 hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf).1 hW F u hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hhF := hFG hh
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'

  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]

  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hℓbm := measurable_stop hℓbF
  have hble := sb_le hτ F hu
  set E : Set Ω := {ω | h ω < ℓb ω} with hEdef
  have hEh : MeasurableSet[stopSigma F.F h] E := ltS hhF hℓbF
  have hEb : MeasurableSet[stopSigma F.F ℓb] E := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hEh
    have e : E ∩ {ω | h ω ≤ ℓb ω} = E := inter_eq_left.2 fun ω (hω : ω ∈ E) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω).le
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hEh

  have hEfacts : ∀ᵐ ω ∂M.P, ω ∈ E → h ω < ℓbar ω ∧ ℓb ω ≤ ℓbar ω ∧ h ω ≤ ℓs ω ∧ ℓs ω ≤ ℓbar ω ∧
      φ (ℓbar ω) ω ≤ φ (h ω) ω ∧ ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
    filter_upwards [hble, hℓh, hcor, hflat] with ω h1 h2 h3 h4 hE
    have hR : h ω < ℓbar ω := lt_of_lt_of_le hE h1
    exact ⟨hR, h1, h2, h3 hR, (h4 hR).1, (h4 hR).2⟩

  have hsb : ∀ m : Ω → L.Lvl, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      J M u m ≤ J M u ℓb := by
    intro m hmF hmle
    have := hLb.1.2 m hmF
    rwa [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at this
  have hIs := integrable_rv M huW hℓsm
  have hIb := integrable_rv M huW hℓbm
  have hImax := integrable_rv M huW (measurable_stop (isStopLevel_max hℓsF hℓbF))
  have hImin := integrable_rv M huW (measurable_stop (isStopLevel_min hℓsF hℓbF))
  have hid := rv_max_min' (M := M) u ℓs ℓb

  have hA : ∀ᵐ ω ∂M.P, ω ∈ E → ℓb ω ≤ ℓs ω := by
    set ν0 : Ω → L.Lvl := fun ω => if ω ∈ E then ℓb ω else h ω with hν0def
    have hν0F : IsStopLevel F.F ν0 :=
      isStopLevel_ite_mixed hhF hℓbF hhF hEh hEh fun ω hω => (show h ω < ℓb ω from hω).le
    set σ : Ω → L.Lvl := fun ω => max (ℓs ω) (ν0 ω) with hσdef
    have hσF : IsStopLevel F.F σ := isStopLevel_max hℓsF hν0F
    have hσh : ∀ᵐ ω ∂M.P, h ω ≤ σ ω := by
      filter_upwards [hℓh] with ω h1; exact h1.trans (le_max_left _ _)

    set κ : Ω → L.Lvl := fun ω => if ω ∈ E then max (h ω) (min (ℓs ω) (ℓb ω)) else ℓb ω with hκdef
    have hκF : IsStopLevel F.F κ := isStopLevel_ite_mixed hhF
      (isStopLevel_max hhF (isStopLevel_min hℓsF hℓbF)) hℓbF hEh hEb fun ω _ => le_max_left _ _
    have hκle : ∀ᵐ ω ∂M.P, κ ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hκdef]
      split_ifs with hE
      · exact max_le ((show h ω < ℓb ω from hE).le.trans h1) ((min_le_right _ _).trans h1)
      · exact h1
    have hJκ := hsb κ hκF hκle
    have hdκ := J_diff_C M huW (measurable_stop hκF) hℓbm (C := E)
      (ℓ1' := fun ω => min (ℓs ω) (ℓb ω)) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hω => by simp only [hκdef, if_neg hω])
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hκdef, if_pos hE]
          exact max_eq_right (le_min h1 (show h ω < ℓb ω from hE).le))
      (ae_of_all _ fun _ _ => rfl)
    have hdσ := J_diff_C M huW (measurable_stop hσF) hℓsm (C := E)
      (ℓ1' := fun ω => max (ℓs ω) (ℓb ω)) (ℓ2' := ℓs)
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1)
      (ae_of_all _ fun ω hE => by simp only [hσdef, hν0def, if_pos hE])
      (ae_of_all _ fun _ _ => rfl)
    have heq : (fun ω => E.indicator (fun ω => rv M u (fun ω => max (ℓs ω) (ℓb ω)) ω - rv M u ℓs ω) ω) =
        fun ω => -E.indicator (fun ω => rv M u (fun ω => min (ℓs ω) (ℓb ω)) ω - rv M u ℓb ω) ω := by
      funext ω
      by_cases hE : ω ∈ E
      · simp only [indicator_of_mem hE]; have := hid ω; linarith
      · simp only [indicator_of_notMem hE, neg_zero]
    rw [heq, integral_neg, ← hdκ] at hdσ
    have hJσ : J M u ℓs ≤ J M u σ := by linarith

    have hφσ : ∀ᵐ ω ∂M.P, -φ (ℓs ω) ω ≤ -φ (σ ω) ω := by
      filter_upwards [hEfacts, hℓh] with ω hf h1
      rw [EReal.neg_le_neg_iff]
      by_cases hE : ω ∈ E
      · obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
        have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
        rw [hσω]
        rcases le_total (ℓb ω) (ℓs ω) with hc | hc
        · rw [max_eq_left hc]
        · rw [max_eq_right hc, hfl _ hE hb]
          rcases eq_or_lt_of_le hs with e | e
          · rw [← e]; exact hh'
          · rw [hfl _ e hsb']
      · have hσω : σ ω = ℓs ω := by simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1
        rw [hσω]
    have hge : agentObj S F u φ ℓs ≤ agentObj S F u φ σ := by
      rw [agentObj_eq F huW hσF (hmeasF _ hσF), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)]
      exact add_le_add (EReal.coe_le_coe_iff.2 hJσ) (eExp_mono_ae M.P hφσ)
    have hopt : IsContOpt S F u φ h σ :=
      ⟨hσF, hσh, fun m hm hmh => (hρs.1.2.2 m hm hmh).trans hge⟩
    filter_upwards [hρs.2 σ hopt] with ω h1 hE
    have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
    rw [hσω] at h1
    exact (le_max_right _ _).trans h1
  filter_upwards [hA, hEfacts] with ω h1 h2 hE
  exact ⟨h1 hE, (h2 hE).2.2.2.1⟩

lemma cont_top_of_Q_pos {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} ≠ 0) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩ := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hbot : ∀ ℓ, IsStopLevel F.F ℓ → (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = ⊥ := by
    intro ℓ hℓ hhℓ
    have hB : MeasurableSet {ω | φ (ℓ ω) ω = ⊤} :=
      phi_stop_measurable hφ.2.1 F hℓ (measurableSet_singleton ⊤)
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hB ?_ (ae_of_all _ fun ω hω => ?_)
    · intro h0; apply hQ
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hhℓ) h0)
      by_cases hle : h ω ≤ ℓ ω
      · right; exact hω _ hle
      · left; exact hle
    · simp only [mem_setOf_eq] at hω; rw [hω]; exact EReal.sub_top _
  have hcF : IsStopLevel F.F (fun _ => topL) := isStopLevel_const _ _
  have hopt : IsContOpt S F u φ h (fun _ => topL) :=
    ⟨hcF, ae_of_all _ fun ω => le_top' (h ω), fun ℓ' hℓ' hh' => by
      rw [hbot ℓ' hℓ' hh', hbot _ hcF (ae_of_all _ fun ω => le_top' (h ω))]⟩
  filter_upwards [hρ.2 _ hopt] with ω hω
  exact le_antisymm (le_top' _) hω

lemma cont_nd_of_Q_null_c {S : Setting M L} (hfin : ¬ L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ := by
  classical
  haveI := M.isProb
  intro u hu
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  obtain ⟨ρ, hρG, hρh, hρfin⟩ := exists_fin_stop hfin hφ hh hQ
  have hρI : Integrable (fun ω => (φ (ρ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ρ, hρG⟩)
  have hρe : eExp M.P (fun ω => -φ (ρ ω) ω) =
      ((∫ ω, -(φ (ρ ω) ω).toReal ∂M.P : ℝ) : EReal) := by
    refine eExp_eq_coe_of_ae M.P hρI.neg ?_
    filter_upwards [hρfin, hninf ρ hρG] with ω h1 h2
    rw [EReal.coe_neg, EReal.coe_toReal h1 h2]
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp G0 u hu h hh)
  have hge := hρ.1.2.2 ρ hρG hρh
  rw [agentObj_eq G0 huW hρG (phi_stop_measurable hφ.2.1 G0 hρG)] at hge
  intro hbot
  rw [hbot, hρe, ← EReal.coe_add] at hge
  exact absurd hge (not_le.2 (EReal.bot_lt_coe _))

theorem cont_top_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : ¬ L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have heq : ∀ᵐ ω ∂M.P, h ω < lstar S F u (sandbox ℓbar) ω →
      lstar S F u (sandbox ℓbar) ω ≤ contLStar S F u φ h ω ∧ contLStar S F u φ h ω ≤ ℓbar ω := by
    by_cases hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0
    · exact cond_cont_between_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf
        (cont_nd_of_Q_null_c hfin hφ hwp hninf hh hQ) hW F hu
    · have htopae := measure_eq_zero_iff_ae_notMem.1 htop
      filter_upwards [cont_top_of_Q_pos hφ hwp hh hQ F hu, sb_le hτ F hu, htopae] with ω h1 h2 h3 hlt
      have hR : h ω < ℓbar ω := lt_of_lt_of_le hlt h2
      have hbt : ¬ (((ℓbar ω : L.Lvl) : ℝ) < L.top) := fun hc => h3 ⟨hR, hc⟩
      have hbe : ℓbar ω = ⟨L.top, top_mem L⟩ :=
        le_antisymm (le_top' _) (show L.top ≤ ((ℓbar ω : L.Lvl) : ℝ) from not_lt.1 hbt)
      rw [h1, hbe]
      exact ⟨le_top' _, le_rfl⟩
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  set W : Set Ω := A ∩ contEvent S (sandbox ℓbar) h F u with hWdef
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hWh : MeasurableSet[stopSigma F.F h] W := hAF.inter (ltS hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  change ∫ ω in W, princRV M F.F ℓb ω ∂M.P < ∫ ω in W, princRV M F.F ℓs ω ∂M.P at hlt
  have hle := noStrict_between hτ F hu hℓsF hWb (by
    filter_upwards [heq] with ω h1 hω
    exact h1 hω.2)
  linarith

end T3

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) :=
  RobustTechReg.T3.cont_top_noDom hℓbar huniq hLinf hp0 hp1 hh hφ hwp hninf htop
