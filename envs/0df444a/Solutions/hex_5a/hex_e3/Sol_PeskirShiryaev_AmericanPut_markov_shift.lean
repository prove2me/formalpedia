-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.markov_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:17.268414+00:00
-- url     : https://prove2.me/submissions/55fd3fc0-0261-4b36-9818-25a83df6d847

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

theorem markov_shift_law {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0) :
    M.P.map (fun ω (u : ℝ≥0) => M.B (s + u) ω - M.B s ω) = M.P.map (fun ω (u : ℝ≥0) => M.B u ω) := by
  haveI := M.probability
  have hW := M.brownian.toIsPreBrownianReal.shift s
  have hB := M.brownian.toIsPreBrownianReal
  rw [map_eq_iff_forall_finset_map_restrict_eq (X := fun u ω => M.B (s + u) ω - M.B s ω)
    (Y := fun u ω => M.B u ω)]
  · intro I
    rw [(hW.hasLaw I).map_eq, (hB.hasLaw I).map_eq]
  · exact (measurable_pi_lambda _ fun u =>
      ((M.measurable _).measurable.sub (M.measurable _).measurable)).aemeasurable
  · exact (measurable_pi_lambda _ fun u => (M.measurable _).measurable).aemeasurable

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0)
    (Φ : ℝ × (ℝ≥0 → ℝ) → ℝ) (hΦ : Measurable Φ) (C : ℝ) (hΦC : ∀ p, |Φ p| ≤ C)
    (Y : Ω → ℝ) (hY : Measurable[M.filtration s] Y)
    (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, Φ (Y ω, fun u => M.B (s + u) ω - M.B s ω) ∂M.P =
      ∫ ω in A, (∫ ω', Φ (Y ω, fun u => M.B u ω') ∂M.P) ∂M.P := by
  haveI := M.probability
  set W : Ω → (ℝ≥0 → ℝ) := fun ω u => M.B (s + u) ω - M.B s ω with hWdef
  set Bp : Ω → (ℝ≥0 → ℝ) := fun ω u => M.B u ω with hBpdef
  set Pi : Ω → (Set.Iic s → ℝ) := fun ω j => M.B j ω with hPidef
  have hWm : Measurable W := measurable_pi_lambda _ fun u =>
    ((M.measurable _).measurable.sub (M.measurable _).measurable)
  have hBm : Measurable Bp := measurable_pi_lambda _ fun u => (M.measurable _).measurable
  have hfilt : M.filtration s = MeasurableSpace.comap Pi inferInstance := by
    unfold Model.filtration
    exact Filtration.natural_eq_comap _ _ s
  have hind0 : IndepFun W Pi M.P := M.brownian.toIsPreBrownianReal.indepFun_shift s
  let Z : Ω → ℝ × ℝ := fun ω => (Y ω, A.indicator (fun _ => (1:ℝ)) ω)
  have hZs : Measurable[M.filtration s] Z := by
    refine Measurable.prodMk hY ?_
    exact (measurable_const.indicator hA)
  have hZm : Measurable Z := hZs.mono (M.filtration.le s) le_rfl
  have hind : IndepFun Z W M.P := by
    rw [IndepFun_iff_Indep]
    have h1 := (IndepFun_iff_Indep _ _ _).1 hind0
    have h2 : Indep (MeasurableSpace.comap Pi inferInstance) (MeasurableSpace.comap W inferInstance) M.P :=
      h1.symm
    refine indep_of_indep_of_le_left h2 ?_
    rw [← hfilt]
    exact hZs.comap_le
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hWm.aemeasurable).1 hind
  have hlaw : M.P.map W = M.P.map Bp := markov_shift_law M s
  let g : (ℝ × ℝ) × (ℝ≥0 → ℝ) → ℝ := fun p => max (-1) (min 1 p.1.2) * Φ (p.1.1, p.2)
  have hgm : Measurable g := by
    apply Measurable.mul
    · fun_prop
    · exact hΦ.comp (by fun_prop)
  have hgb : ∀ p, ‖g p‖ ≤ |C| := by
    intro p; simp only [g, Real.norm_eq_abs, abs_mul]
    have h1 : |max (-1) (min 1 p.1.2)| ≤ 1 := by
      rw [abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    calc |max (-1) (min 1 p.1.2)| * |Φ (p.1.1, p.2)| ≤ 1 * |C| :=
          mul_le_mul h1 ((hΦC _).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
      _ = |C| := one_mul _
  have hA' : MeasurableSet A := (M.filtration.le s) _ hA
  have hL : ∫ ω in A, Φ (Y ω, W ω) ∂M.P = ∫ ω, g (Z ω, W ω) ∂M.P := by
    rw [← integral_indicator hA']
    congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [g, Z, h, Set.indicator]
  have hR : ∫ ω in A, (∫ ω', Φ (Y ω, Bp ω') ∂M.P) ∂M.P =
      ∫ ω, (∫ w, g (Z ω, w) ∂(M.P.map Bp)) ∂M.P := by
    rw [← integral_indicator hA']
    congr 1; funext ω
    rw [integral_map (f := fun w => g (Z ω, w)) hBm.aemeasurable
      (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    by_cases h : ω ∈ A
    · simp [g, Z, h, Set.indicator]
    · simp [g, Z, h, Set.indicator]
  change ∫ ω in A, Φ (Y ω, W ω) ∂M.P = ∫ ω in A, (∫ ω', Φ (Y ω, Bp ω') ∂M.P) ∂M.P
  rw [hL, hR, ← hlaw]
  have hgi : Integrable g ((M.P.map Z).prod (M.P.map W)) :=
    Integrable.of_bound hgm.aestronglyMeasurable |C| (Filter.Eventually.of_forall hgb)
  rw [← integral_map (f := g) (hZm.prodMk hWm).aemeasurable hgm.aestronglyMeasurable, hprod,
    integral_prod g hgi, integral_map hZm.aemeasurable]
  exact (hgm.stronglyMeasurable.integral_prod_right' (ν := M.P.map W)).aestronglyMeasurable
