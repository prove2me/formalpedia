-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:55:24.66973+00:00
-- url     : https://prove2.me/submissions/d09574f4-b065-42a8-b065-030015bf8a16

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_49.hex_5b.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_density
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

lemma F5_sum_prod {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι)
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (ν : Measure β) [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have : IsFiniteMeasure (∑ i ∈ s, μ i) := by
      constructor; rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.2 (fun i _ => measure_lt_top _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]

lemma F5_map_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι)
    (μ : ι → Measure α) (f : α → β) (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

lemma F5_blockLaw_eq {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) :
    blockLaw S τ = (S.card : ℝ≥0∞)⁻¹ •
      ∑ y ∈ S, (stdGaussian (E m)).map (fun z => vertex y + τ • z) := by
  have hf : Measurable (fun p : E m × E m => p.1 + τ • p.2) := by fun_prop
  unfold blockLaw smoothLaw codePrior uniformFinset
  rw [Measure.map_smul, F5_map_sum _ _ _ (measurable_of_countable _), Measure.prod_smul_left,
    F5_sum_prod, Measure.map_smul, F5_map_sum _ _ _ hf]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Measure.map_dirac' (measurable_of_countable (vertex (m := m))), Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
  rfl

lemma F5_vertex_inj {m : ℕ} : Function.Injective (vertex (m := m)) := by
  intro a b h
  funext i
  have := congrArg (fun v : E m => v i) h
  simp only [vertex] at this
  by_cases ha : a i <;> by_cases hb : b i <;> simp_all <;> norm_num at this

lemma F5_gd_pos {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (u : E m) : 0 < gaussianDensity m τ u := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * τ := by positivity
  positivity

lemma F5_gd_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (u : E m) :
    gaussianDensity m τ u ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := by
  unfold gaussianDensity
  have h0 : 0 < Real.sqrt (2 * Real.pi) * τ := by positivity
  have h1 : Real.exp (-‖u‖ ^ 2 / (2 * τ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖u‖ ^ 2 / (2 * τ ^ 2) := by positivity
    rw [neg_div]; linarith
  have h2 : 0 < (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := zpow_pos h0 _
  nlinarith

lemma F5_gd_smul {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (z : E m) :
    gaussianDensity m τ (τ • z) = (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) *
      Real.exp (-‖z‖ ^ 2 / 2) := by
  unfold gaussianDensity
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
  field_simp

lemma F5_gd_meas {m : ℕ} (τ : ℝ) (c : E m) : Measurable (fun x : E m => gaussianDensity m τ (x - c)) := by
  unfold gaussianDensity; fun_prop

/-- the dummy layout, used to instantiate `infra_uniform_laws` -/
def F5_L : Layout := ⟨1, 1, 0, by norm_num, by norm_num⟩

lemma F5_codePrior {m : ℕ} (T : Finset (Cube m)) : codePrior T = uniformFinset (T.image vertex) :=
  (infra_uniform_laws F5_L (fun _ => ∅) (fun _ => 0) m T).1

lemma F5_cubePrior (m : ℕ) : cubePrior m = uniformFinset ((Finset.univ : Finset (Cube m)).image vertex) :=
  (infra_uniform_laws F5_L (fun _ => ∅) (fun _ => 0) m ∅).2.1

/-- explicit formula for the cube density -/
lemma F5_q_eq {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    smoothDensity (cubePrior m) τ x =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : Cube m, gaussianDensity m τ (x - vertex y) := by
  rw [F5_cubePrior, (infra_smoothLaw_density _ τ hτ).2, Finset.card_image_of_injective _ F5_vertex_inj,
    Finset.sum_image (fun a _ b _ h => F5_vertex_inj h)]
  simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

lemma F5_q_pos {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) : 0 < smoothDensity (cubePrior m) τ x := by
  rw [F5_q_eq hτ]
  have : 0 < ∑ y : Cube m, gaussianDensity m τ (x - vertex y) :=
    Finset.sum_pos (fun y _ => F5_gd_pos hτ _) Finset.univ_nonempty
  positivity

lemma F5_q_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    smoothDensity (cubePrior m) τ x ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) := by
  rw [F5_q_eq hτ]
  have h := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Cube m))) => F5_gd_le hτ (x - vertex y))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ y : Cube m, gaussianDensity m τ (x - vertex y)
      ≤ ((2 : ℝ) ^ m)⁻¹ * (2 ^ m * (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ))) := by gcongr
    _ = _ := by field_simp

lemma F5_lik_eq {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) :
    (fun x => likelihood τ y x) = fun x => gaussianDensity m τ (x - vertex y) /
      (((2 : ℝ) ^ m)⁻¹ * ∑ y' : Cube m, gaussianDensity m τ (x - vertex y')) := by
  funext x; unfold likelihood; rw [F5_q_eq hτ]

lemma F5_lik_meas {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) : Measurable (fun x => likelihood τ y x) := by
  rw [F5_lik_eq hτ]
  exact (F5_gd_meas τ _).div (measurable_const.mul (Finset.measurable_sum _ (fun y' _ => F5_gd_meas τ _)))

lemma F5_lik_le {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (x : E m) : likelihood τ y x ≤ 2 ^ m := by
  have h := (infra_logLikelihood_coord m τ hτ).2.1 x
  rw [← h]
  exact Finset.single_le_sum (fun y' _ => ((infra_logLikelihood_coord m τ hτ).1 y' x).1.le) (Finset.mem_univ y)

lemma F5_lik_lower {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : Cube m) (z : E m) :
    Real.exp (-‖z‖ ^ 2 / 2) ≤ likelihood τ y (vertex y + τ • z) := by
  unfold likelihood
  rw [add_sub_cancel_left, F5_gd_smul hτ, le_div_iff₀ (F5_q_pos hτ _)]
  have := F5_q_le hτ (vertex y + τ • z)
  have : 0 < Real.exp (-‖z‖ ^ 2 / 2) := Real.exp_pos _
  nlinarith

lemma F5_isProb_uniform {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (C : Finset α)
    (hC : C.Nonempty) : IsProbabilityMeasure (uniformFinset C) := by
  constructor
  unfold uniformFinset
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  have : (C.card : ℝ≥0∞) ≠ 0 := by simp [hC.ne_empty]
  exact ENNReal.inv_mul_cancel this (by simp)

lemma F5_isProb_smooth {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F5_isProb_block {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) :
    IsProbabilityMeasure (blockLaw S τ) := by
  unfold blockLaw
  rw [F5_codePrior]
  haveI := F5_isProb_uniform _ (hS.image vertex)
  exact F5_isProb_smooth _ _

lemma F5_isProb_null (m : ℕ) (τ : ℝ) : IsProbabilityMeasure (nullLaw m τ) := by
  unfold nullLaw
  rw [F5_cubePrior]
  haveI := F5_isProb_uniform _ ((Finset.univ_nonempty (α := Cube m)).image vertex)
  exact F5_isProb_smooth _ _

/-- the likelihood ratio `p^S/q` -/
def F5_r {m : ℕ} (S : Finset (Cube m)) (τ : ℝ) (x : E m) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x

lemma F5_r_meas {m : ℕ} (S : Finset (Cube m)) {τ : ℝ} (hτ : 0 < τ) : Measurable (F5_r S τ) := by
  unfold F5_r
  exact measurable_const.mul (Finset.measurable_sum _ (fun y _ => F5_lik_meas hτ y))

lemma F5_r_pos {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) (x : E m) :
    0 < F5_r S τ x := by
  unfold F5_r
  have : 0 < ∑ y ∈ S, likelihood τ y x :=
    Finset.sum_pos (fun y _ => ((infra_logLikelihood_coord m τ hτ).1 y x).1) hS
  have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  positivity

lemma F5_log_r_bound {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {y : Cube m} (hy : y ∈ S) (z : E m) :
    ‖Real.log (F5_r S τ (vertex y + τ • z))‖ ≤
      (m * Real.log 2 + Real.log S.card) + ‖z‖ ^ 2 / 2 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hn1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  set x := vertex y + τ • z
  have hpos := F5_r_pos hS hτ x
  have hup : F5_r S τ x ≤ 2 ^ m := by
    unfold F5_r
    have h := Finset.sum_le_sum (fun y' (_ : y' ∈ S) => F5_lik_le hτ y' x)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x ≤ (S.card : ℝ)⁻¹ * (S.card * 2 ^ m) := by gcongr
      _ = 2 ^ m := by field_simp
  have hlow : (S.card : ℝ)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) ≤ F5_r S τ x := by
    unfold F5_r
    gcongr
    exact (F5_lik_lower hτ y z).trans
      (Finset.single_le_sum (fun y' _ => ((infra_logLikelihood_coord m τ hτ).1 y' x).1.le) hy)
  have hl1 : Real.log (F5_r S τ x) ≤ m * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log hpos hup
  have hl2 : -Real.log S.card - ‖z‖ ^ 2 / 2 ≤ Real.log (F5_r S τ x) := by
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp] at this
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogn : 0 ≤ Real.log S.card := Real.log_nonneg hn1
  have : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
  have : (0 : ℝ) ≤ m * Real.log 2 := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma F5_integrable_log_r {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x => Real.log (F5_r S τ x)) (blockLaw S τ) := by
  rw [F5_blockLaw_eq]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simp [hS.ne_empty]))
  refine (integrable_finsetSum_measure).2 (fun y hy => ?_)
  have hmeas : Measurable (fun x => Real.log (F5_r S τ x)) := (F5_r_meas S hτ).log
  rw [integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  refine Integrable.mono' (g := fun z : E m => (m * Real.log 2 + Real.log S.card) + ‖z‖ ^ 2 / 2) ?_
    (hmeas.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ (fun z => F5_log_r_bound hS hτ hy z))
  exact (integrable_const _).add ((IsGaussian.memLp_two_id.integrable_norm_pow' (μ := stdGaussian (E m))).div_const 2)

lemma F5_null_eq (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    nullLaw m τ = volume.withDensity (fun x => ENNReal.ofReal (smoothDensity (cubePrior m) τ x)) := by
  unfold nullLaw
  conv_lhs => rw [F5_cubePrior]
  rw [(infra_smoothLaw_density _ τ hτ).1, ← F5_cubePrior]

lemma F5_block_eq_withDensity {m : ℕ} (S : Finset (Cube m)) {τ : ℝ} (hτ : 0 < τ) :
    blockLaw S τ = (nullLaw m τ).withDensity (fun x => ENNReal.ofReal (F5_r S τ x)) := by
  have hqm : Measurable (fun x => ENNReal.ofReal (smoothDensity (cubePrior m) τ x)) := by
    simp_rw [F5_q_eq hτ]
    exact (measurable_const.mul (Finset.measurable_sum _ (fun y _ => F5_gd_meas τ _))).ennreal_ofReal
  rw [F5_null_eq m hτ, ← withDensity_mul _ hqm (F5_r_meas S hτ).ennreal_ofReal]
  unfold blockLaw
  rw [F5_codePrior, (infra_smoothLaw_density _ τ hτ).1]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (F5_q_pos hτ x).le, (infra_smoothLaw_density _ τ hτ).2,
    Finset.card_image_of_injective _ F5_vertex_inj, Finset.sum_image (fun a _ b _ h => F5_vertex_inj h)]
  congr 1
  unfold F5_r likelihood
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have := F5_q_pos hτ x
  field_simp

theorem F5_klDiv {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x => Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x)) (blockLaw S τ) ∧
    InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) =
      ENNReal.ofReal (∫ x, Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x) ∂(blockLaw S τ)) := by
  have hint : Integrable (fun x => Real.log (F5_r S τ x)) (blockLaw S τ) := F5_integrable_log_r hS hτ
  refine ⟨hint, ?_⟩
  haveI := F5_isProb_block S hS τ
  haveI := F5_isProb_null m τ
  have hac : blockLaw S τ ≪ nullLaw m τ := by
    rw [F5_block_eq_withDensity S hτ]; exact withDensity_absolutelyContinuous _ _
  have h1 := Measure.rnDeriv_withDensity (nullLaw m τ) (F5_r_meas S hτ).ennreal_ofReal
  rw [← F5_block_eq_withDensity S hτ] at h1
  have hllr : llr (blockLaw S τ) (nullLaw m τ) =ᵐ[blockLaw S τ] fun x => Real.log (F5_r S τ x) := by
    filter_upwards [hac.ae_le h1] with x hx
    simp only [llr, hx, ENNReal.toReal_ofReal (F5_r_pos hS hτ x).le]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (hint.congr hllr.symm), integral_congr_ae hllr]
  simp [F5_r]

lemma F5_exchange {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) (f : Finset α → α → ℝ) :
    ∑ S ∈ s.powersetCard (k + 1), ∑ y ∈ S, f S y =
      ∑ y ∈ s, ∑ S' ∈ (s.erase y).powersetCard k, f (insert y S') y := by
  rw [Finset.sum_comm' (t' := s) (s' := fun y => (s.powersetCard (k + 1)).filter (fun S => y ∈ S))]
  · refine Finset.sum_congr rfl (fun y hy => ?_)
    refine Finset.sum_nbij' (fun S => S.erase y) (fun S' => insert y S') ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase _ hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]; rfl
    · intro S' hS'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      have hyS' : y ∉ S' := fun h => by simpa using hS'.1 h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hy (hS'.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hyS', hS'.2]
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter] at hS
      exact Finset.insert_erase hS.2
    · intro S' hS'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      have hyS' : y ∉ S' := fun h => by simpa using hS'.1 h
      exact Finset.erase_insert hyS'
    · intro S hS
      simp only [Finset.mem_filter] at hS
      rw [Finset.insert_erase hS.2]
  · intro S y
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h1 h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, _⟩; exact ⟨⟨h1, h2⟩, h3⟩

lemma F5_count {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) (g : α → ℝ) :
    ∑ S ∈ s.powersetCard (k + 1), ∑ y ∈ S, g y = ((s.card - 1).choose k : ℝ) * ∑ y ∈ s, g y := by
  rw [F5_exchange s k (fun _ y => g y), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem hy, nsmul_eq_mul]

lemma F5_B_le {α : Type*} [Fintype α] [DecidableEq α] (L : α → ℝ) (hL : ∀ a, 0 ≤ L a)
    (hsum : ∑ a, L a = Fintype.card α) (y : α) (n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ Fintype.card α) :
    ∑ S' ∈ ((Finset.univ : Finset α).erase y).powersetCard (n - 1), ∑ y' ∈ S', L y' ≤
      n * (((Finset.univ : Finset α).erase y).powersetCard (n - 1)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases k with _ | k
  · simp
  · have hrw : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hrw, F5_count, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ]
    set M := Fintype.card α with hM
    have hM2 : k + 2 ≤ M := by omega
    have hsr : ∑ a ∈ (Finset.univ : Finset α).erase y, L a = M - L y := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]; ring
    rw [hsr]
    have hid := Nat.add_one_mul_choose_eq (M - 2) k
    have e1 : M - 2 + 1 = M - 1 := by omega
    have e2 : M - 1 - 1 = M - 2 := by omega
    rw [e1] at hid
    rw [e2]
    have hidR : ((M : ℝ) - 1) * ((M - 2).choose k : ℝ) = ((M - 1).choose (k + 1) : ℝ) * (k + 1) := by
      have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast hid
    have hc0 : (0 : ℝ) ≤ (M - 2).choose k := by positivity
    have hc1 : (0 : ℝ) ≤ (M - 1).choose (k + 1) := by positivity
    have hLy := hL y
    have hMr : (k : ℝ) + 2 ≤ M := by exact_mod_cast hM2
    push_cast
    -- c0*(M - L y) ≤ c0*M ≤ (k+2) c1
    have h1 : ((M - 2).choose k : ℝ) * (M - L y) ≤ ((M - 2).choose k : ℝ) * M := by nlinarith
    have h2 : ((M - 2).choose k : ℝ) * M ≤ (k + 1 + 1) * ((M - 1).choose (k + 1) : ℝ) := by
      nlinarith
    linarith

lemma F5_jensen {α : Type*} [Fintype α] [DecidableEq α] (L : α → ℝ) (hL : ∀ a, 0 ≤ L a)
    (hsum : ∑ a, L a = Fintype.card α) (y : α) (hLy : 0 < L y) (n : ℕ) (hn : 1 ≤ n)
    (hnM : n ≤ Fintype.card α) :
    ((((Finset.univ : Finset α).erase y).powersetCard (n - 1)).card : ℝ)⁻¹ *
      ∑ S' ∈ ((Finset.univ : Finset α).erase y).powersetCard (n - 1),
        Real.log ((n : ℝ)⁻¹ * (L y + ∑ y' ∈ S', L y')) ≤ Real.log (1 + L y / n) := by
  set P := ((Finset.univ : Finset α).erase y).powersetCard (n - 1)
  have hPpos : 0 < P.card := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    exact Nat.choose_pos (by omega)
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast hPpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ S' ∈ P, (0 : ℝ) < (n : ℝ)⁻¹ * (L y + ∑ y' ∈ S', L y') := by
    intro S' _
    have : 0 ≤ ∑ y' ∈ S', L y' := Finset.sum_nonneg (fun a _ => hL a)
    positivity
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := P) (w := fun _ => ((P.card : ℝ))⁻¹)
    (p := fun S' => (n : ℝ)⁻¹ * (L y + ∑ y' ∈ S', L y')) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun S' hS' => hpos S' hS')
  simp only [smul_eq_mul] at hJ
  rw [Finset.mul_sum]
  refine hJ.trans (Real.log_le_log ?_ ?_)
  · rw [← Finset.mul_sum]
    have : 0 < ∑ S' ∈ P, (n : ℝ)⁻¹ * (L y + ∑ y' ∈ S', L y') := Finset.sum_pos hpos ⟨_,
      Finset.powersetCard_nonempty.2 (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega) |>.choose_spec⟩
    positivity
  · have hB := F5_B_le L hL hsum y n hn hnM
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [show ((P.card : ℝ))⁻¹ * ((n : ℝ)⁻¹ * (P.card * L y + ∑ S' ∈ P, ∑ y' ∈ S', L y')) =
      (n : ℝ)⁻¹ * L y + (n : ℝ)⁻¹ * ((P.card : ℝ)⁻¹ * ∑ S' ∈ P, ∑ y' ∈ S', L y') by field_simp]
    have : (P.card : ℝ)⁻¹ * ∑ S' ∈ P, ∑ y' ∈ S', L y' ≤ n := by
      rw [inv_mul_le_iff₀ hPr]; linarith
    have : (n : ℝ)⁻¹ * ((P.card : ℝ)⁻¹ * ∑ S' ∈ P, ∑ y' ∈ S', L y') ≤ 1 := by
      rw [inv_mul_le_iff₀ hnr]; linarith
    rw [div_eq_inv_mul]; linarith


lemma F5_int_comp {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) {y : Cube m}
    (hy : y ∈ S) : Integrable (fun z => Real.log (F5_r S τ (vertex y + τ • z))) (stdGaussian (E m)) := by
  have hmeas : Measurable (fun x => Real.log (F5_r S τ x)) := (F5_r_meas S hτ).log
  refine Integrable.mono' (g := fun z : E m => (m * Real.log 2 + Real.log S.card) + ‖z‖ ^ 2 / 2) ?_
    (hmeas.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ (fun z => F5_log_r_bound hS hτ hy z))
  exact (integrable_const _).add ((IsGaussian.memLp_two_id.integrable_norm_pow' (μ := stdGaussian (E m))).div_const 2)

lemma F5_integral_log_r {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, Real.log (F5_r S τ x) ∂(blockLaw S τ) =
      (S.card : ℝ)⁻¹ * ∑ y ∈ S, ∫ z, Real.log (F5_r S τ (vertex y + τ • z)) ∂(stdGaussian (E m)) := by
  have hmeas : Measurable (fun x => Real.log (F5_r S τ x)) := (F5_r_meas S hτ).log
  rw [F5_blockLaw_eq, integral_smul_measure, integral_finsetSum_measure]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  · intro y hy
    rw [integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
    exact F5_int_comp hS hτ hy

lemma F5_a_nonneg {m : ℕ} {S : Finset (Cube m)} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ ∫ x, Real.log (F5_r S τ x) ∂(blockLaw S τ) := by
  have hint : Integrable (fun x => Real.log (F5_r S τ x)) (blockLaw S τ) := F5_integrable_log_r hS hτ
  haveI := F5_isProb_block S hS τ
  haveI := F5_isProb_null m τ
  have hac : blockLaw S τ ≪ nullLaw m τ := by
    rw [F5_block_eq_withDensity S hτ]; exact withDensity_absolutelyContinuous _ _
  have h1 := Measure.rnDeriv_withDensity (nullLaw m τ) (F5_r_meas S hτ).ennreal_ofReal
  rw [← F5_block_eq_withDensity S hτ] at h1
  have hllr : llr (blockLaw S τ) (nullLaw m τ) =ᵐ[blockLaw S τ] fun x => Real.log (F5_r S τ x) := by
    filter_upwards [hac.ae_le h1] with x hx
    simp only [llr, hx, ENNReal.toReal_ofReal (F5_r_pos hS hτ x).le]
  have := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac (hint.congr hllr.symm)
  rw [integral_congr_ae hllr] at this
  simpa using this

lemma F5_lintegral_uniform {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (C : Finset α)
    (f : α → ℝ≥0∞) : ∫⁻ a, f a ∂(uniformFinset C) = (C.card : ℝ≥0∞)⁻¹ * ∑ c ∈ C, f c := by
  unfold uniformFinset
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp [lintegral_dirac]

lemma F5_card_cube (m : ℕ) : Fintype.card (Cube m) = 2 ^ m := by simp

/-- the per-point Jensen step, integrated over the Gaussian noise -/
lemma F5_point {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) {τ : ℝ} (hτ : 0 < τ) (y : Cube m) :
    ∑ S' ∈ ((Finset.univ : Finset (Cube m)).erase y).powersetCard (n - 1),
      ∫ z, Real.log (F5_r (insert y S') τ (vertex y + τ • z)) ∂(stdGaussian (E m)) ≤
    ((((Finset.univ : Finset (Cube m)).erase y).powersetCard (n - 1)).card : ℝ) *
      ∫ z, Real.log (1 + likelihood τ y (vertex y + τ • z) / n) ∂(stdGaussian (E m)) := by
  set P := ((Finset.univ : Finset (Cube m)).erase y).powersetCard (n - 1)
  have hPpos : 0 < P.card := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      F5_card_cube]
    exact Nat.choose_pos (by omega)
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast hPpos
  have hyS : ∀ S' ∈ P, y ∉ S' := by
    intro S' hS' h
    have := (Finset.mem_powersetCard.1 hS').1 h
    simp at this
  have hcard : ∀ S' ∈ P, (insert y S').card = n := by
    intro S' hS'
    rw [Finset.card_insert_of_notMem (hyS S' hS'), (Finset.mem_powersetCard.1 hS').2]; omega
  have hmeasL : Measurable (fun z : E m => Real.log (1 + likelihood τ y (vertex y + τ • z) / n)) :=
    (((F5_lik_meas hτ y).comp (by fun_prop)).div_const _ |>.const_add 1).log
  have hintL : Integrable (fun z : E m => Real.log (1 + likelihood τ y (vertex y + τ • z) / n))
      (stdGaussian (E m)) := by
    refine Integrable.mono' (integrable_const (Real.log (1 + 2 ^ m))) hmeasL.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    have h0 := ((infra_logLikelihood_coord m τ hτ).1 y (vertex y + τ • z)).1
    have h1 := F5_lik_le hτ y (vertex y + τ • z)
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq : likelihood τ y (vertex y + τ • z) / n ≤ 2 ^ m := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by have := div_nonneg h0.le (by linarith : (0:ℝ) ≤ n); linarith))]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [← integral_finset_sum _ (fun S' hS' => F5_int_comp ⟨y, Finset.mem_insert_self _ _⟩ hτ
    (Finset.mem_insert_self y S')), ← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ (fun S' hS' => F5_int_comp ⟨y, Finset.mem_insert_self _ _⟩ hτ
    (Finset.mem_insert_self y S'))) (hintL.const_mul _) (fun z => ?_)
  set x := vertex y + τ • z
  have hJ := F5_jensen (fun y' => likelihood τ y' x)
    (fun a => ((infra_logLikelihood_coord m τ hτ).1 a x).1.le)
    (by rw [(infra_logLikelihood_coord m τ hτ).2.1 x, F5_card_cube]; push_cast; rfl) y
    ((infra_logLikelihood_coord m τ hτ).1 y x).1 n hn (by rw [F5_card_cube]; exact hnm)
  have heq : ∀ S' ∈ P, F5_r (insert y S') τ x = (n : ℝ)⁻¹ * (likelihood τ y x + ∑ y' ∈ S', likelihood τ y' x) := by
    intro S' hS'
    unfold F5_r
    rw [hcard S' hS', Finset.sum_insert (hyS S' hS')]
  dsimp only
  rw [Finset.sum_congr rfl (fun S' hS' => by rw [heq S' hS'])]
  rw [inv_mul_le_iff₀ hPr] at hJ
  exact hJ

lemma F5_ofReal_natinv (k : ℕ) (hk : 0 < k) (a : ℝ) :
    (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal a = ENNReal.ofReal ((k : ℝ)⁻¹ * a) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hk),
    ENNReal.ofReal_natCast]

theorem F5_A6 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m)
    (τ u : ℝ) (hτ : 0 < τ) (hu : 0 ≤ u) :
    (∫⁻ S, InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) ∂(codebookLaw m n)) ≤
      (∫⁻ yz, ENNReal.ofReal (Real.log (1 + likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n))
        ∂((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))) ∧
    (∫⁻ yz, ENNReal.ofReal (Real.log (1 + likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n))
        ∂((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))) ≤
      ENNReal.ofReal (Real.exp (-u)) + ENNReal.ofReal (Real.log (1 + (2 : ℝ) ^ m)) *
        ((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))
          {yz | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)} := by

  classical
  set U := uniformFinset (Finset.univ : Finset (Cube m))
  haveI hU : IsProbabilityMeasure U := F5_isProb_uniform _ Finset.univ_nonempty
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set h : Cube m × E m → ℝ := fun yz => Real.log (1 + likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n)
    with hh
  have hLpos : ∀ y x, 0 < likelihood τ y x := fun y x => ((infra_logLikelihood_coord m τ hτ).1 y x).1
  have hnonneg : ∀ yz, 0 ≤ h yz := by
    intro yz
    have h0 : (0 : ℝ) ≤ likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n :=
      div_nonneg (hLpos yz.1 (vertex yz.1 + τ • yz.2)).le (by linarith)
    exact Real.log_nonneg (by linarith)
  have hle : ∀ yz, h yz ≤ Real.log (1 + 2 ^ m) := by
    intro yz
    have h0 := hLpos yz.1 (vertex yz.1 + τ • yz.2)
    have h1 := F5_lik_le hτ yz.1 (vertex yz.1 + τ • yz.2)
    have hq : likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n ≤ 2 ^ m := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact Real.log_le_log (by positivity) (by linarith)
  have hmeas_z : ∀ y, Measurable (fun z => h (y, z)) := fun y =>
    (((F5_lik_meas hτ y).comp (by fun_prop)).div_const _ |>.const_add 1).log
  have hmeas : Measurable h := measurable_from_prod_countable_right hmeas_z
  have hint_z : ∀ y, Integrable (fun z => h (y, z)) (stdGaussian (E m)) := by
    intro y
    refine Integrable.mono' (integrable_const (Real.log (1 + 2 ^ m))) (hmeas_z y).aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]; exact hle _
  have hcardU : (Finset.univ : Finset (Cube m)).card = 2 ^ m := by rw [Finset.card_univ, F5_card_cube]
  -- right-hand side as a real number
  have hR : (∫⁻ yz, ENNReal.ofReal (h yz) ∂(U.prod (stdGaussian (E m)))) =
      ENNReal.ofReal (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ y : Cube m, ∫ z, h (y, z) ∂(stdGaussian (E m))) := by
    rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable, F5_lintegral_uniform, hcardU]
    rw [Finset.sum_congr rfl (fun y _ => (ofReal_integral_eq_lintegral_ofReal (hint_z y)
      (ae_of_all _ (fun z => hnonneg _))).symm), ← ENNReal.ofReal_sum_of_nonneg
      (fun y _ => integral_nonneg (fun z => hnonneg _)), F5_ofReal_natinv _ (by positivity)]
  refine ⟨?_, ?_⟩
  · -- first inequality
    set T := (Finset.univ : Finset (Cube m)).powersetCard n
    have hTmem : ∀ S ∈ T, S.card = n := fun S hS => (Finset.mem_powersetCard.1 hS).2
    have hTne : ∀ S ∈ T, S.Nonempty := fun S hS => Finset.card_pos.1 (by rw [hTmem S hS]; omega)
    have hTpos : 0 < T.card := by
      rw [Finset.card_powersetCard, hcardU]; exact Nat.choose_pos hnm
    have hL : (∫⁻ S, InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) ∂(codebookLaw m n)) =
        ENNReal.ofReal ((T.card : ℝ)⁻¹ * ∑ S ∈ T, ∫ x, Real.log (F5_r S τ x) ∂(blockLaw S τ)) := by
      unfold codebookLaw
      rw [F5_lintegral_uniform, Finset.sum_congr rfl (fun S hS => (F5_klDiv S (hTne S hS) τ hτ).2),
        ← F5_ofReal_natinv _ hTpos, ENNReal.ofReal_sum_of_nonneg (fun S hS => F5_a_nonneg (hTne S hS) hτ)]
      rfl
    rw [hL, hR]
    apply ENNReal.ofReal_le_ofReal
    -- the real inequality
    set G : Finset (Cube m) → Cube m → ℝ :=
      fun S y => ∫ z, Real.log (F5_r S τ (vertex y + τ • z)) ∂(stdGaussian (E m))
    have hsum1 : ∑ S ∈ T, ∫ x, Real.log (F5_r S τ x) ∂(blockLaw S τ) =
        (n : ℝ)⁻¹ * ∑ S ∈ T, ∑ y ∈ S, G S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [F5_integral_log_r (hTne S hS) hτ, hTmem S hS]
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hex : ∑ S ∈ T, ∑ y ∈ S, G S y =
        ∑ y : Cube m, ∑ S' ∈ ((Finset.univ : Finset (Cube m)).erase y).powersetCard (n - 1),
          G (insert y S') y := by
      have := F5_exchange (Finset.univ : Finset (Cube m)) k G
      rw [← hk] at this
      rw [this, show n - 1 = k by omega]
    set c1 : ℕ := (2 ^ m - 1).choose (n - 1)
    have hc1 : ∀ y : Cube m,
        (((Finset.univ : Finset (Cube m)).erase y).powersetCard (n - 1)).card = c1 := by
      intro y
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ y), hcardU]
    have hpt : ∑ S ∈ T, ∑ y ∈ S, G S y ≤ (c1 : ℝ) * ∑ y : Cube m, ∫ z, h (y, z) ∂(stdGaussian (E m)) := by
      rw [hex, Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have := F5_point hn hnm hτ y
      rw [hc1 y] at this
      exact this
    have hTc : T.card = (2 ^ m).choose n := by rw [Finset.card_powersetCard, hcardU]
    have hid := Nat.add_one_mul_choose_eq (2 ^ m - 1) (n - 1)
    have e1 : 2 ^ m - 1 + 1 = 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
    have e2 : n - 1 + 1 = n := by omega
    rw [e1, e2] at hid
    have hidR : ((2 ^ m : ℕ) : ℝ) * c1 = (T.card : ℝ) * n := by
      rw [hTc]; exact_mod_cast hid
    have hc1pos : (0 : ℝ) < c1 := by
      have : 0 < c1 := Nat.choose_pos (by omega)
      exact_mod_cast this
    have hTr : (0 : ℝ) < T.card := by exact_mod_cast hTpos
    have hnr0 : (0 : ℝ) < n := by linarith
    have hMr : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    rw [hsum1]
    set X := ∑ y : Cube m, ∫ z, h (y, z) ∂(stdGaussian (E m))
    calc (T.card : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ S ∈ T, ∑ y ∈ S, G S y)
        ≤ (T.card : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ((c1 : ℝ) * X)) := by gcongr
      _ = ((2 ^ m : ℕ) : ℝ)⁻¹ * X := by
        field_simp
        linear_combination X * hidR
  · -- second inequality
    have hpt : ∀ yz : Cube m × E m, ENNReal.ofReal (h yz) ≤ ENNReal.ofReal (Real.exp (-u)) +
        {yz | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)}.indicator
          (fun _ => ENNReal.ofReal (Real.log (1 + (2 : ℝ) ^ m))) yz := by
      intro yz
      by_cases hmem : yz ∈ {yz : Cube m × E m | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)}
      · rw [Set.indicator_of_mem hmem]
        exact (ENNReal.ofReal_le_ofReal (hle yz)).trans le_add_self
      · rw [Set.indicator_of_notMem hmem, add_zero]
        apply ENNReal.ofReal_le_ofReal
        simp only [Set.mem_ofPred_eq, not_le] at hmem
        set Lv := likelihood τ yz.1 (vertex yz.1 + τ • yz.2)
        have hLv : 0 < Lv := hLpos _ _
        have hlt : Lv < n * Real.exp (-u) := by
          have : Real.log Lv < Real.log (n * Real.exp (-u)) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
            unfold logLikelihood at hmem; linarith
          exact (Real.log_lt_log_iff hLv (by positivity)).1 this
        have h1 : h yz ≤ Lv / n := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Lv / n)
          simp only [hh]; linarith
        have h2 : Lv / n < Real.exp (-u) := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
    calc (∫⁻ yz, ENNReal.ofReal (h yz) ∂(U.prod (stdGaussian (E m))))
        ≤ ∫⁻ yz, (ENNReal.ofReal (Real.exp (-u)) +
          {yz | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)}.indicator
            (fun _ => ENNReal.ofReal (Real.log (1 + (2 : ℝ) ^ m))) yz) ∂(U.prod (stdGaussian (E m))) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (-u)) + ∫⁻ yz,
          {yz | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)}.indicator
            (fun _ => ENNReal.ofReal (Real.log (1 + (2 : ℝ) ^ m))) yz ∂(U.prod (stdGaussian (E m))) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr; exact lintegral_indicator_const_le _ _

theorem solution (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m)
    (τ u : ℝ) (hτ : 0 < τ) (hu : 0 ≤ u) :
    (∫⁻ S, InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) ∂(codebookLaw m n)) ≤
      (∫⁻ yz, ENNReal.ofReal (Real.log (1 + likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n))
        ∂((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))) ∧
    (∫⁻ yz, ENNReal.ofReal (Real.log (1 + likelihood τ yz.1 (vertex yz.1 + τ • yz.2) / n))
        ∂((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))) ≤
      ENNReal.ofReal (Real.exp (-u)) + ENNReal.ofReal (Real.log (1 + (2 : ℝ) ^ m)) *
        ((uniformFinset (Finset.univ : Finset (Cube m))).prod (stdGaussian (E m)))
          {yz | Real.log n - u ≤ logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2)} :=
  F5_A6 m n hm hn hnm τ u hτ hu
