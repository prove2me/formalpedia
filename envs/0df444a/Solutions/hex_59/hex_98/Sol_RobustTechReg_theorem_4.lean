-- Prove2me | solution 1 for RobustTechReg.theorem_4
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:38:34.50816+00:00
-- url     : https://prove2.me/submissions/ecf0baff-87c6-4c6f-a65d-a52aafd3aa12

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

namespace T4Counter

/-- the two-point technology space `{0, max x 0}`, whose maximum is `x` for `x > 0` -/
def Ls (x : ℝ) : TechSpace where
  carrier := {0, max x 0}
  isCompact := (Set.Finite.insert 0 (Set.finite_singleton _)).isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact Set.mem_Ici.mpr le_rfl
    · exact Set.mem_Ici.mpr (le_max_right _ _)
  discrete_or_continuous := Or.inl (Set.Finite.insert 0 (Set.finite_singleton _))

lemma Ls_top (x : ℝ) (hx : 0 < x) : (Ls x).top = x := by
  simp only [TechSpace.top, Ls]
  rw [csSup_pair, max_eq_left hx.le]
  exact max_eq_right hx.le

def v1 : StatePayoff where
  good := id
  bad := fun l => -(l * l)

lemma hv1 : IsPrincipalPayoff v1 where
  good_strictMono := fun _ _ _ _ h => h
  bad_strictAnti := fun a ha b hb h => by
    simp only [v1, neg_lt_neg_iff]
    exact mul_self_lt_mul_self (Set.mem_Ici.mp ha) h
  good_C1 := contDiffOn_id
  bad_C1 := (contDiffOn_id.mul contDiffOn_id).neg
  good_zero := rfl
  bad_zero := by simp [v1]

noncomputable def P0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProb_P0 : IsProbabilityMeasure P0 := by
  constructor
  rw [P0, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

/-- the state is good almost surely: `θ ≡ 1` -/
noncomputable def M1 : Model ℝ where
  P := P0
  isProb := isProb_P0
  θ := fun _ => 1
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inr rfl
  v := v1
  hv := hv1

lemma M1_prior : M1.prior = 1 := by simp [Model.prior, M1]

def Gb (L : TechSpace) : Filtration L.Lvl (inferInstance : MeasurableSpace ℝ) where
  seq := fun _ => ⊥
  mono' := fun _ _ _ => le_rfl
  le' := fun _ => bot_le

noncomputable def SG (L : TechSpace) : Setting M1 L where
  G := Gb L
  G_rc := by
    intro l
    refine iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)
    exact iSup₂_le fun _ _ => le_rfl
  signal := by
    refine ⟨1, fun _ _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, fun l => ?_⟩
    change (⊥ : MeasurableSpace ℝ) = _
    symm
    refine le_antisymm (iSup₂_le fun l' _ => ?_) bot_le
    rw [MeasurableSpace.comap_const]
  absCont := by intro _ h; rw [M1_prior] at h; exact absurd h (lt_irrefl 1)
  adverse := by intro _ h; rw [M1_prior] at h; exact absurd h (lt_irrefl 1)
  rich := by
    refine ⟨id, measurable_id, by simp [M1, P0], ?_⟩
    have h1 : MeasurableSpace.comap M1.θ (inferInstance : MeasurableSpace ℝ) = ⊥ :=
      MeasurableSpace.comap_const _
    have h2 : Filtration.top' (Gb L) = ⊥ := by
      change (⨆ _ : L.Lvl, (⊥ : MeasurableSpace ℝ)) = ⊥
      exact iSup_const
    change Indep _ (MeasurableSpace.comap M1.θ inferInstance ⊔ Filtration.top' (Gb L)) M1.P
    rw [h1, h2, sup_bot_eq]
    have : IsProbabilityMeasure M1.P := isProb_P0
    exact indep_bot_right _

lemma npl (L : TechSpace) : NoPrincipalLearning (SG L) := fun _ => rfl

lemma ui_zero {ι : Type*} :
    UniformIntegrable (fun (_ : ι) (_ : ℝ) => (0 : ℝ)) 1 P0 := by
  refine ⟨fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro ε _
    refine ⟨1, one_pos, fun _ _ _ _ => ?_⟩
    simp
  · refine ⟨0, fun _ => ?_⟩
    simp

lemma inPhi_zero (L : TechSpace) : InPhi (SG L) (fun _ _ => (0 : EReal)) := by
  refine ⟨fun _ => measurable_const, fun _ => lowerSemicontinuous_const, ?_⟩
  have htr : (fun ℓ : {ℓ : ℝ → L.Lvl // IsStopLevel (SG L).G ℓ} =>
      fun _ : ℝ => ((0 : EReal)).toReal) = fun _ _ => (0 : ℝ) := by
    ext _ _; exact EReal.toReal_zero
  rw [htr]
  exact ui_zero

lemma no_hard_limit (L : TechSpace) : ¬ ImposesHardLimit (SG L) (fun _ _ => (0 : EReal)) := by
  rintro ⟨lb, hlt, h⟩
  let ltop : L.Lvl := ⟨L.top, L.isCompact.sSup_mem L.nonempty⟩
  have h1 := h ltop hlt
  have : ∀ᵐ ω ∂M1.P, False := h1.mono fun ω hω => EReal.zero_ne_top hω
  rw [ae_iff] at this
  simp only [not_false_eq_true, Set.setOf_true] at this
  change P0 Set.univ = 0 at this
  rw [measure_univ] at this
  exact one_ne_zero this

lemma stopSigma_le' {L : TechSpace} (F : Filtration L.Lvl (inferInstance : MeasurableSpace ℝ))
    (ℓ : ℝ → L.Lvl) : stopSigma F ℓ ≤ (inferInstance : MeasurableSpace ℝ) :=
  MeasurableSpace.generateFrom_le fun _ hs => Filtration.top'_le F _ hs.1

lemma payVal_nonneg {L : TechSpace} (F : Filtration L.Lvl (inferInstance : MeasurableSpace ℝ))
    (ℓ : ℝ → L.Lvl) : 0 ≤ payVal M1 F M1.v ℓ := by
  have hb : belief M1 F ℓ = fun _ => 1 := by
    have : IsProbabilityMeasure M1.P := isProb_P0
    exact condExp_const (stopSigma_le' F ℓ) (1 : ℝ)
  unfold payVal
  refine integral_nonneg fun ω => ?_
  rw [hb]
  simp only [StatePayoff.ind, M1, v1, id, one_mul, sub_self, zero_mul, add_zero]
  exact L.nonneg (ℓ ω).2

lemma worstD_nonneg (L : TechSpace) (φ : L.Lvl → ℝ → EReal) : (0 : EReal) ≤ worstD (SG L) φ := by
  refine le_iInf fun F => le_iInf fun u => le_iInf fun _ => ?_
  unfold outcome
  split_ifs
  · exact EReal.coe_nonneg.mpr (payVal_nonneg _ _)
  · exact le_rfl

lemma ratio_tendsto : Tendsto (fun x => |M1.v.bad x / M1.v.good x|) atTop atTop := by
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [M1, v1, id]
  rw [neg_div, mul_div_assoc, div_self hx.ne', mul_one, abs_neg, abs_of_pos hx]

end T4Counter

open T4Counter in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace},
    (∀ S : Setting M L, NoPrincipalLearning S → ∀ u ∈ AgentPrefs M.v,
      ∀ φ : L.Lvl → Ω → EReal, InPhi S φ →
      ∀ g : ℝ → ℝ, StrictMono g → ConvexOn ℝ Set.univ g →
      (∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
        ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)) →
      Monotone (woPath (M.v.comp g) L M.prior) →
      (∀ l, ContinuousWithinAt (woPath (M.v.comp g) L M.prior) (Set.Ici l) l) →
      ∃ F : Learning S, InducesWeakOptimism S F (M.v.comp g) ∧
        ∀ F' : Learning S, outcome S F u φ ≤ outcome S F' u φ) ∧
    (∀ Ls : ℝ → TechSpace, (∀ x, 0 < x → (Ls x).top = x) →
      ∀ S : (x : ℝ) → Setting M (Ls x), (∀ x, NoPrincipalLearning (S x)) →
      ∀ φ : (x : ℝ) → (Ls x).Lvl → Ω → EReal, (∀ x, InPhi (S x) (φ x)) →
      (∀ x, ¬ ImposesHardLimit (S x) (φ x)) →
      Tendsto (fun x => |M.v.bad x / M.v.good x|) atTop atTop →
      Tendsto (fun x => worstD (S x) (φ x)) atTop (𝓝 ⊥))) := by
  intro h
  have ht := (@h ℝ inferInstance M1 (Ls 1)).2 Ls Ls_top (fun x => SG (Ls x)) (fun x => npl _)
    (fun _ _ _ => 0) (fun x => inPhi_zero _) (fun x => no_hard_limit _) ratio_tendsto
  have hev : ∀ᶠ x in atTop, worstD (SG (Ls x)) (fun _ _ => (0 : EReal)) < 0 :=
    ht (Iio_mem_nhds (EReal.bot_lt_zero))
  obtain ⟨x, hx⟩ := hev.exists
  exact absurd (worstD_nonneg _ _) (not_le.mpr hx)
