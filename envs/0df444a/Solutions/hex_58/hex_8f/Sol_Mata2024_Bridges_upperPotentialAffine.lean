-- Prove2me | solution 1 for Mata2024.Bridges.upperPotentialAffine
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:43:54.148281+00:00
-- url     : https://prove2.me/submissions/a686247a-1228-4d22-9d1c-278c2cf2a653

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

-- PROVE2ME TARGET PREAMBLE END
private theorem drawdownOccupationData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞))) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      ∀ᵐ ω ∂P, ∀ a ≥ 0, (∀ t, upper M a a t ω = a-D t ω) ∧
        strictBelow (upper M a a) 0 ω = Noba2021.firstAbove D a ω := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hM,hC,hB,hEq⟩ := Noba2021.Bridges.drawdownRegularVersion N
  obtain ⟨Ev,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hQ : Measurable (fun ω => fun t => D t ω) := measurable_pi_lambda _ hM
  have hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) := by
    have H := hEm.comp ((hQ.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    convert H using 1
    funext p
    exact (hE (fun t => D t p.1) (hC p.1) p.2.toNNReal).symm
  refine ⟨D,hDJ,fun a => Noba2021.Bridges.strictPositivePassageMeasurable D a hM hC,hB,?_⟩
  filter_upwards [hEq] with ω ho
  intro a ha
  have hU (t : ℝ≥0) : upper M a a t ω = a-D t ω := by
    simp [upper,ho t,N]
  have hZ : upper M a a 0 ω = a := by
    simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
  refine ⟨hU,?_⟩
  unfold strictBelow Noba2021.firstAbove
  congr 1
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 < t := by
      by_contra hn
      have hh : t = 0 := le_antisymm (le_of_not_gt hn) bot_le
      rw [hh,hZ] at ht
      exact ht.not_ge ha
    rw [hU] at ht
    exact ⟨t,ht0,sub_neg.mp ht,rfl⟩
  · rintro ⟨t,ht0,ht,rfl⟩
    exact ⟨t,by rw [hU]; exact sub_neg.mpr ht,rfl⟩

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ b A r C : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, |f x| ≤ C) :
    Hres M θ b (fun y => A-r*f y) b =
      A*Hres M θ b (fun _ => 1) b - r*Hres M θ b f b := by
  obtain ⟨D,hDJ,hTm,_,hData⟩ := drawdownOccupationData M
  let T (ω : Ω) := Noba2021.firstAbove D b ω
  let μ := volume.restrict (Ici (0:ℝ))
  let G (u : ℝ → ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : WithTop ℝ≥0) < T p.1 then Real.exp (-θ*p.2)*u (b-D p.2.toNNReal p.1) else 0
  have hc : MeasurableSet {p : Ω×ℝ | (p.2.toNNReal : ℝ≥0∞) < (T p.1 : ℝ≥0∞)} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal) ((hTm b).comp measurable_fst)
  have he : Integrable (fun t : ℝ => Real.exp (-θ*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0)
  have hGi (u : ℝ → ℝ) (hu : Measurable u) (B : ℝ) (hB : 0 ≤ B)
      (hbu : ∀ x, |u x| ≤ B) : Integrable (G u) (P.prod μ) := by
    have hm : Measurable (G u) :=
      Measurable.ite hc ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_snd)).mul (hu.comp (measurable_const.sub hDJ))) measurable_const
    refine ((he.mul_const B).comp_snd P).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    unfold G
    split_ifs
    · rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hbu _) (Real.exp_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (Real.exp_nonneg _) hB
  have hEq (u : ℝ → ℝ) (hu : Integrable (G u) (P.prod μ)) :
      Hres M θ b u b = ∫ p, G u p ∂(P.prod μ) := by
    rw [integral_prod _ hu]
    unfold Hres occupation
    apply integral_congr_ae
    filter_upwards [hData] with ω ho
    obtain ⟨hU,hT⟩ := ho b hb
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    simp only [G, hU, hT, T]
  let e (_ : ℝ) : ℝ := 1
  let U (y : ℝ) := A-r*f y
  have hi := hGi f hf C ((abs_nonneg _).trans (hF 0)) hF
  have h1 := hGi e measurable_const 1 (by norm_num) (fun _ => by norm_num [e])
  have hU := hGi U (measurable_const.sub (measurable_const.mul hf)) (|A|+|r| * C)
    (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hF 0))))
    (fun z => by
      unfold U
      exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact hF z))
  rw [hEq U hU,hEq e h1,hEq f hi]
  rw [←integral_const_mul,←integral_const_mul,←integral_sub (h1.const_mul A) (hi.const_mul r)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only [G]
  split_ifs <;> simp [U,e] <;> ring
