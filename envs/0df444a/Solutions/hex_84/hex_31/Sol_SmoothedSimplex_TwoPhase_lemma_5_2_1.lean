-- Prove2me | solution 1 for SmoothedSimplex.TwoPhase.lemma_5_2_1
-- status  : ACCEPTED   (disprove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:22:46.164296+00:00
-- url     : https://prove2.me/submissions/726505db-0a66-4235-90c2-fa45afffd288

import Mathlib
import Definitions.hex_0b.hex_4f.Def_SmoothedSimplex_TwoPhase_kappaZero
import Definitions.hex_8d.hex_61.Def_SmoothedSimplex_TwoPhase_shadowBoundD

/-!
The free sum of simplices construction and its stability estimates below are
adapted from Nickrobbins95's Prove2Me disproof of `smoothed_complexity_polynomial`
(submission 50cb7637-9671-4865-9a38-ccaa99af6a4d).
-/

set_option autoImplicit false

namespace FirstPhaseCounterexample
open SmoothedSimplex.TwoPhase MeasureTheory

/-- vertex `i = (k, j)`: `j < b` gives `e_(k,j)`, `j = b` gives `-(sum_j e_(k,j))`. -/
private noncomputable def ctr (m b : ℕ) (i : Fin (m * (b + 1))) : Point (m * b) :=
  WithLp.toLp 2 (fun q : Fin (m * b) =>
    if (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm i).1 then
      (if ((finProdFinEquiv.symm i).2 : ℕ) = ((finProdFinEquiv.symm q).2 : ℕ) then 1
       else if ((finProdFinEquiv.symm i).2 : ℕ) = b then -1 else 0)
    else 0)

/-- the good `d`-set omitting vertex `f k` of every block `k`. -/
private def goodSet (m b : ℕ) (f : Fin m → Fin (b + 1)) : Finset (Fin (m * (b + 1))) :=
  Finset.univ.filter (fun i => (finProdFinEquiv.symm i).2 ≠ f (finProdFinEquiv.symm i).1)

/-- the closeness event. -/
private def close (m b : ℕ) (θ : ℝ) (p : (Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ)) : Prop :=
  (∀ i q, |p.1 i q - ctr m b i q| ≤ θ) ∧ ∀ i, |p.2 i| ≤ θ

/-- the good-draw event. -/
private def goodDraw (m b : ℕ) (draw : Fin (sampleCount (m * (b + 1)) (m * b)) → DSet (m * (b + 1)) (m * b)) : Prop :=
  ∃ t f, (draw t).1 = goodSet m b f

private noncomputable def θ0 (m b : ℕ) : ℝ := 1 / (1000 * ((m * b : ℕ) + 1 : ℝ) ^ 8)

/-- noise standard deviation actually used. -/
private noncomputable def σ' (m b : ℕ) : ℝ := θ0 m b / (4 * ((m * b : ℕ) + 1 : ℝ))

private theorem gv_prob {d : ℕ} (c : Point d) (σ : ℝ) : IsProbabilityMeasure (gaussianVector c σ) := by
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (c k) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun k => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have h1 : IsProbabilityMeasure (Measure.pi fun k : Fin d =>
      ProbabilityTheory.gaussianReal (c k) ⟨σ ^ 2, sq_nonneg σ⟩) := Measure.pi.instIsProbabilityMeasure _
  unfold gaussianVector
  exact Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by fun_prop))

private theorem gi_prob {n d : ℕ} (c : Fin n → Point d) (y : Fin n → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianInput c y σ) := by
  have : ∀ i, IsProbabilityMeasure (gaussianVector (c i) σ) := fun i => gv_prob _ _
  have h1 : IsProbabilityMeasure (Measure.pi fun i => gaussianVector (c i) σ) := inferInstance
  have : ∀ i, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun i => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have h2 : IsProbabilityMeasure (Measure.pi fun i : Fin n =>
      ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) := Measure.pi.instIsProbabilityMeasure _
  unfold gaussianInput gaussianFamily
  infer_instance

private theorem alg_prob (n d : ℕ) (hdn : d ≤ n) : IsFiniteMeasure (algorithmLaw n d) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
  have : IsFiniteMeasure ((1 / (Nat.choose n d : ENNReal)) • (Measure.count : Measure (DSet n d))) :=
    Measure.smul_finite _ (by simp; exact_mod_cast (Nat.choose_pos hdn).ne')
  unfold algorithmLaw sampleLaw
  infer_instance

private theorem gauss_tail (c σ θ : ℝ) (hθ : 0 < θ) :
    (ProbabilityTheory.gaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩).real {x | θ ≤ |x - c|} ≤ σ ^ 2 / θ ^ 2 := by
  have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := ProbabilityTheory.gaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩) (X := id)
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)) hθ
  have hv : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩) = σ ^ 2 := by
    have := ProbabilityTheory.variance_id_gaussianReal (μ := c) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
    exact this
  have hi : ∫ x, id x ∂(ProbabilityTheory.gaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩) = c :=
    ProbabilityTheory.integral_id_gaussianReal
  rw [hv, hi] at h
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using h)

private theorem marg1 {n d : ℕ} (c : Fin n → Point d) (y : Fin n → ℝ) (σ : ℝ) (i : Fin n) (q : Fin d)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (gaussianInput c y σ) {p | p.1 i q ∈ B} =
      ProbabilityTheory.gaussianReal (c i q) ⟨σ ^ 2, sq_nonneg σ⟩ B := by
  have : ∀ i, IsProbabilityMeasure (gaussianVector (c i) σ) := fun i => gv_prob _ _
  have : ∀ i, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun i => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : ∀ k, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (c i k) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun k => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have h2 : IsProbabilityMeasure (Measure.pi fun i : Fin n =>
      ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) := Measure.pi.instIsProbabilityMeasure _
  have hS : MeasurableSet {v : Point d | v q ∈ B} := (PiLp.continuous_apply 2 _ q).measurable hB
  have hset : {p : (Fin n → Point d) × (Fin n → ℝ) | p.1 i q ∈ B} =
      (Function.eval i ⁻¹' {v : Point d | v q ∈ B}) ×ˢ Set.univ := by
    ext p; simp
  rw [hset]
  unfold gaussianInput gaussianFamily
  rw [Measure.prod_prod, measure_univ, mul_one,
    (measurePreserving_eval (fun i => gaussianVector (c i) σ) i).measure_preimage hS.nullMeasurableSet]
  unfold gaussianVector
  rw [Measure.map_apply (by fun_prop) hS]
  have hpre : (WithLp.toLp 2 ⁻¹' {v : Point d | v q ∈ B}) = Function.eval q ⁻¹' B := by
    ext f; simp
  rw [hpre, (measurePreserving_eval (fun k : Fin d =>
    ProbabilityTheory.gaussianReal (c i k) ⟨σ ^ 2, sq_nonneg σ⟩) q).measure_preimage hB.nullMeasurableSet]

private theorem marg2 {n d : ℕ} (c : Fin n → Point d) (y : Fin n → ℝ) (σ : ℝ) (i : Fin n)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (gaussianInput c y σ) {p | p.2 i ∈ B} =
      ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩ B := by
  have : ∀ i, IsProbabilityMeasure (gaussianVector (c i) σ) := fun i => gv_prob _ _
  have : ∀ i, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun i => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have h1 : IsProbabilityMeasure (Measure.pi fun i => gaussianVector (c i) σ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hset : {p : (Fin n → Point d) × (Fin n → ℝ) | p.2 i ∈ B} =
      Set.univ ×ˢ (Function.eval i ⁻¹' B) := by
    ext p; simp
  rw [hset]
  unfold gaussianInput gaussianFamily
  rw [Measure.prod_prod, measure_univ, one_mul,
    (measurePreserving_eval (fun i : Fin n =>
      ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩) i).measure_preimage hB.nullMeasurableSet]

/-- probability of a good draw, for `b` large in terms of `m`. -/
private theorem card_DSet (n d : ℕ) : Fintype.card (DSet n d) = n.choose d := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun I : Finset (Fin n) =>
    (Finset.mem_powersetCard_univ (s := I) (k := d)).symm)), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem mem_goodSet (m b : ℕ) (f : Fin m → Fin (b + 1)) (k : Fin m) (j : Fin (b + 1)) :
    finProdFinEquiv (k, j) ∈ goodSet m b f ↔ j ≠ f k := by
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem goodSet_card (m b : ℕ) (f : Fin m → Fin (b + 1)) : (goodSet m b f).card = m * b := by
  have h1 : goodSet m b f = (Finset.univ.filter (fun x : Fin m × Fin (b + 1) => x.2 ≠ f x.1)).map
      finProdFinEquiv.toEmbedding := by
    ext i
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [mem_goodSet]
    simp
  rw [h1, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
  have h2 : ∀ k : Fin m, (∑ j : Fin (b + 1), if j ≠ f k then 1 else 0) = b := by
    intro k
    rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem goodSet_inj (m b : ℕ) : Function.Injective (goodSet m b) := by
  intro f g h
  funext k
  by_contra hne
  have h1 : finProdFinEquiv (k, f k) ∉ goodSet m b f := by rw [mem_goodSet]; simp
  have h2 : finProdFinEquiv (k, f k) ∈ goodSet m b g := by rw [mem_goodSet]; exact hne
  rw [h] at h1
  exact h1 h2

/-- the good sets as elements of `DSet`. -/
private def goodD (m b : ℕ) (f : Fin m → Fin (b + 1)) : DSet (m * (b + 1)) (m * b) := ⟨goodSet m b f, goodSet_card m b f⟩

set_option maxHeartbeats 1000000 in
private theorem prob_goodDraw (m : ℕ) (hm : 1 ≤ m) : ∃ B : ℕ, ∀ b, B ≤ b →
    (1 / 2 : ENNReal) ≤ sampleLaw (m * (b + 1)) (m * b) {draw | goodDraw m b draw} := by
  refine ⟨m ^ m + 3, fun b hb => ?_⟩
  set n := m * (b + 1) with hn
  set d := m * b with hd
  have hdn : d ≤ n := Nat.mul_le_mul_left m (Nat.le_succ b)
  have hC : 0 < n.choose d := Nat.choose_pos hdn
  set u : Measure (DSet n d) := (1 / (Nat.choose n d : ENNReal)) • (Measure.count : Measure (DSet n d)) with hu
  have huniv : u Set.univ = 1 := by
    rw [hu, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, card_DSet]
    simp only [smul_eq_mul, ENat.toENNReal_coe]
    rw [one_div, ENNReal.inv_mul_cancel (by exact_mod_cast hC.ne') (ENNReal.natCast_ne_top _)]
  have : IsProbabilityMeasure u := ⟨huniv⟩
  set S : Set (DSet n d) := {J | ∃ f, J.1 = goodSet m b f} with hS
  -- lower bound on u S
  have hSge : ((b + 1 : ℝ) ^ m) / (n.choose d : ℝ) ≤ u.real S := by
    have hsub : ((Finset.univ.image (goodD m b) : Finset (DSet n d)) : Set (DSet n d)) ⊆ S := by
      intro J hJ
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hJ
      obtain ⟨f, rfl⟩ := hJ
      exact ⟨f, rfl⟩
    have hinj : Function.Injective (goodD m b) := by
      intro f g h
      exact goodSet_inj m b (congrArg Subtype.val h)
    have hval : u ((Finset.univ.image (goodD m b) : Finset (DSet n d)) : Set (DSet n d)) =
        (1 / (n.choose d : ENNReal)) * ((b + 1) ^ m : ℕ) := by
      rw [hu, Measure.smul_apply, Measure.count_apply_finset, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    calc ((b + 1 : ℝ) ^ m) / (n.choose d : ℝ)
        = u.real ((Finset.univ.image (goodD m b) : Finset (DSet n d)) : Set (DSet n d)) := by
          rw [measureReal_def, hval, ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          push_cast; ring
      _ ≤ u.real S := measureReal_mono hsub
  have hSm : MeasurableSet S := (Set.toFinite S).measurableSet
  set T := sampleCount n d with hT
  have hcomp : {draw : Fin T → DSet n d | goodDraw m b draw}ᶜ = Set.pi Set.univ (fun _ => Sᶜ) := by
    ext draw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, goodDraw, hS,
      not_exists]
    exact Iff.rfl
  have hlaw : sampleLaw n d = Measure.pi (fun _ : Fin T => u) := rfl
  have hcompv : (sampleLaw n d).real {draw : Fin T → DSet n d | goodDraw m b draw}ᶜ = (u.real Sᶜ) ^ T := by
    rw [hcomp, hlaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, measureReal_def]
  have hSc : u.real Sᶜ = 1 - u.real S := by rw [measureReal_compl hSm, probReal_univ]
  -- g T ≥ 1
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by
    have : 4 ≤ n := by rw [hn]; nlinarith [Nat.one_le_pow m m (by omega)]
    exact_mod_cast this
  have hCle : (n.choose d : ℝ) ≤ (m : ℝ) ^ m * ((b : ℝ) + 1) ^ m := by
    have h1 : n.choose d = n.choose m := by
      rw [Nat.choose_symm_of_eq_add]; rw [hn, hd]; ring
    have h2 : n.choose m ≤ n ^ m := Nat.choose_le_pow n m
    have h3 : ((n ^ m : ℕ) : ℝ) = (m : ℝ) ^ m * ((b : ℝ) + 1) ^ m := by
      rw [hn, ← mul_pow]; push_cast; ring
    rw [h1, ← h3]; exact_mod_cast h2
  have hCpos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast hC
  have hmm : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hm)
  have hg : 1 / (m : ℝ) ^ m ≤ ((b + 1 : ℝ) ^ m) / (n.choose d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hCpos]; linarith
  have hTge : (m : ℝ) ^ m ≤ (T : ℝ) := by
    have hlog : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      have : 1 ≤ d := by rw [hd]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact_mod_cast this
    have hmb : (m : ℝ) ^ m ≤ (n : ℝ) := by
      have : m ^ m ≤ n := by rw [hn]; nlinarith
      exact_mod_cast this
    have hc : 3 * (n : ℝ) * (d : ℝ) * Real.log n ≤ (T : ℝ) := by
      rw [hT]; unfold sampleCount; exact Nat.le_ceil _
    have : (n : ℝ) ≤ 3 * (n : ℝ) * (d : ℝ) * Real.log n := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
      have : (1 : ℝ) ≤ 3 * (d : ℝ) * Real.log n := by nlinarith
      nlinarith
    linarith
  set g' := u.real S with hg'
  have hg'1 : g' ≤ 1 := by rw [hg']; exact measureReal_le_one
  have hgT : 1 ≤ g' * (T : ℝ) := by
    have h1 : 1 / (m : ℝ) ^ m ≤ g' := le_trans hg hSge
    have h2 : 1 / (m : ℝ) ^ m * (m : ℝ) ^ m = 1 := by field_simp
    have h3 : 0 ≤ 1 / (m : ℝ) ^ m := by positivity
    nlinarith
  have hpow : (1 - g') ^ T ≤ Real.exp (-1) := by
    calc (1 - g') ^ T ≤ (Real.exp (-g')) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-g')]) T
      _ = Real.exp (-(g' * T)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hmeas : MeasurableSet {draw : Fin T → DSet n d | goodDraw m b draw} := (Set.toFinite _).measurableSet
  have : IsProbabilityMeasure (sampleLaw n d) := by rw [hlaw]; infer_instance
  have hge : (1 / 2 : ℝ) ≤ (sampleLaw n d).real {draw | goodDraw m b draw} := by
    have hc := measureReal_compl (μ := sampleLaw n d) hmeas
    rw [probReal_univ, hcompv, hSc] at hc
    linarith
  rw [← ofReal_measureReal (measure_ne_top (sampleLaw n d) _)]
  have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [this]
  exact ENNReal.ofReal_le_ofReal hge

private theorem ctr_apply (m b : ℕ) (k : Fin m) (j : Fin (b + 1)) (k' : Fin m) (j' : Fin b) :
    ctr m b (finProdFinEquiv (k, j)) (finProdFinEquiv (k', j')) =
      if k' = k then (if (j : ℕ) = (j' : ℕ) then 1 else if (j : ℕ) = b then -1 else 0) else 0 := by
  show (if (finProdFinEquiv.symm (finProdFinEquiv (k', j'))).1 =
          (finProdFinEquiv.symm (finProdFinEquiv (k, j))).1 then
        (if ((finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 : ℕ) =
            ((finProdFinEquiv.symm (finProdFinEquiv (k', j'))).2 : ℕ) then (1 : ℝ)
         else if ((finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 : ℕ) = b then -1 else 0) else 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- every coordinate of a centre has absolute value at most one. -/
private theorem ctr_abs_le (m b : ℕ) (i : Fin (m * (b + 1))) (q : Fin (m * b)) : |ctr m b i q| ≤ 1 := by
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k', j'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [ctr_apply]
  split_ifs <;> norm_num

private theorem norm_ctr_le (m b : ℕ) (i : Fin (m * (b + 1))) : ‖ctr m b i‖ ≤ ((m * b : ℕ) : ℝ) := by
  have hsq : ‖ctr m b i‖ ^ 2 ≤ ((m * b : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ q, ‖ctr m b i q‖ ^ 2 ≤ ∑ _q : Fin (m * b), (1 : ℝ) := by
          apply Finset.sum_le_sum; intro q _
          have h := ctr_abs_le m b i q
          rw [Real.norm_eq_abs]
          have h0 := abs_nonneg (ctr m b i q)
          nlinarith
      _ = ((m * b : ℕ) : ℝ) := by simp
  by_cases h0 : m * b = 0
  · have : ‖ctr m b i‖ ^ 2 ≤ 0 := by simpa [h0] using hsq
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    rw [this]; positivity
  · have h1 : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hn := norm_nonneg (ctr m b i)
    nlinarith

/-- the data norm of the centres. -/
private theorem mdn_ctr (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    1 ≤ maxDataNorm (ctr m b) (fun _ => 0) ∧ maxDataNorm (ctr m b) (fun _ => 0) ≤ ((m * b : ℕ) : ℝ) := by
  unfold maxDataNorm
  have hfun : (fun i : Fin (m * (b + 1)) => Real.sqrt (((fun _ => (0 : ℝ)) i) ^ 2 + ‖ctr m b i‖ ^ 2)) =
      fun i => ‖ctr m b i‖ := by
    funext i; simp [Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  have hbdd : BddAbove (Set.range fun i : Fin (m * (b + 1)) => ‖ctr m b i‖) := (Set.finite_range _).bddAbove
  have hm0 : 0 < m := hm
  have hb0 : 0 < b := hb
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (m * (b + 1)), i0 = finProdFinEquiv (⟨0, hm0⟩, ⟨0, by omega⟩) := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : Fin (m * b), q0 = finProdFinEquiv (⟨0, hm0⟩, ⟨0, hb0⟩) := ⟨_, rfl⟩
  refine ⟨?_, ?_⟩
  · have hq : ctr m b i0 q0 = 1 := by
      rw [hi0, hq0, ctr_apply]; simp
    have hle : |ctr m b i0 q0| ≤ ‖ctr m b i0‖ := by
      have := PiLp.norm_apply_le (ctr m b i0) q0
      simpa [Real.norm_eq_abs] using this
    rw [hq, abs_one] at hle
    exact le_trans hle (le_csSup hbdd ⟨i0, rfl⟩)
  · have : Nonempty (Fin (m * (b + 1))) := ⟨i0⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact norm_ctr_le m b i)

private theorem measurableSet_close (m b : ℕ) (θ : ℝ) : MeasurableSet {p | close m b θ p} := by
  have h1 : ∀ i q, Measurable (fun p : (Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ) =>
      |p.1 i q - ctr m b i q|) := by
    intro i q
    have : Continuous (fun p : (Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ) =>
        |p.1 i q - ctr m b i q|) := by
      have hc : Continuous (fun v : Point (m * b) => v q) := PiLp.continuous_apply 2 _ q
      fun_prop
    exact this.measurable
  have h2 : ∀ i, Measurable (fun p : (Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ) =>
      |p.2 i|) := by
    intro i
    have : Continuous (fun p : (Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ) => |p.2 i|) := by
      fun_prop
    exact this.measurable
  have : {p | close m b θ p} = (⋂ i, ⋂ q, {p | |p.1 i q - ctr m b i q| ≤ θ}) ∩ ⋂ i, {p | |p.2 i| ≤ θ} := by
    ext p; simp [close]
  rw [this]
  exact MeasurableSet.inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => measurableSet_le (h1 i q) measurable_const)
    (MeasurableSet.iInter fun i => measurableSet_le (h2 i) measurable_const)

set_option maxHeartbeats 1000000 in
/-- probability of the closeness event. -/
private theorem prob_close (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    (1 / 2 : ENNReal) ≤ gaussianInput (ctr m b) (fun _ => 0) (σ' m b) {p | close m b (θ0 m b) p} := by
  have := gi_prob (ctr m b) (fun _ => 0) (σ' m b)
  set μ := gaussianInput (ctr m b) (fun _ => 0) (σ' m b) with hμ
  set θ := θ0 m b with hθdef
  have hθ : 0 < θ := by rw [hθdef]; unfold θ0; positivity
  set s : ℝ := (σ' m b) ^ 2 / θ ^ 2 with hs
  have hBm : ∀ c : ℝ, MeasurableSet {x : ℝ | θ ≤ |x - c|} := fun c =>
    measurableSet_le measurable_const (by fun_prop)
  set A : Fin (m * (b + 1)) × Fin (m * b) → Set ((Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ)) :=
    fun iq => {p | p.1 iq.1 iq.2 ∈ {x : ℝ | θ ≤ |x - ctr m b iq.1 iq.2|}} with hA
  set Bs : Fin (m * (b + 1)) → Set ((Fin (m * (b + 1)) → Point (m * b)) × (Fin (m * (b + 1)) → ℝ)) :=
    fun i => {p | p.2 i ∈ {x : ℝ | θ ≤ |x - 0|}} with hBs
  have hAle : ∀ iq, μ.real (A iq) ≤ s := by
    intro iq
    rw [measureReal_def, hμ, hA]
    simp only
    rw [marg1 _ _ _ _ _ _ (hBm _), ← measureReal_def]
    exact gauss_tail _ _ _ hθ
  have hBle : ∀ i, μ.real (Bs i) ≤ s := by
    intro i
    rw [measureReal_def, hμ, hBs]
    simp only
    rw [marg2 _ _ _ _ _ (hBm _), ← measureReal_def]
    exact gauss_tail _ _ _ hθ
  have hsub : {p | close m b θ p}ᶜ ⊆ (⋃ iq, A iq) ∪ ⋃ i, Bs i := by
    intro p hp
    by_contra h
    apply hp
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, hA, hBs, Set.mem_ofPred_eq,
      not_le, sub_zero] at h
    exact ⟨fun i q => (h.1 (i, q)).le, fun i => (h.2 i).le⟩
  have hc1 : μ.real {p | close m b θ p}ᶜ ≤
      (Fintype.card (Fin (m * (b + 1)) × Fin (m * b)) : ℝ) * s + (Fintype.card (Fin (m * (b + 1))) : ℝ) * s := by
    calc μ.real {p | close m b θ p}ᶜ ≤ μ.real ((⋃ iq, A iq) ∪ ⋃ i, Bs i) := measureReal_mono hsub
      _ ≤ μ.real (⋃ iq, A iq) + μ.real (⋃ i, Bs i) := measureReal_union_le _ _
      _ ≤ (∑ iq, μ.real (A iq)) + ∑ i, μ.real (Bs i) :=
          add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
      _ ≤ (∑ _iq : Fin (m * (b + 1)) × Fin (m * b), s) + ∑ _i : Fin (m * (b + 1)), s :=
          add_le_add (Finset.sum_le_sum fun iq _ => hAle iq) (Finset.sum_le_sum fun i _ => hBle i)
      _ = _ := by simp
  have hcard : (Fintype.card (Fin (m * (b + 1)) × Fin (m * b)) : ℝ) * s +
      (Fintype.card (Fin (m * (b + 1))) : ℝ) * s ≤ 1 / 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hN : (0 : ℝ) < ((m * b : ℕ) : ℝ) + 1 := by positivity
    have hsv : s = 1 / (16 * (((m * b : ℕ) : ℝ) + 1) ^ 2) := by
      rw [hs]; unfold σ'; rw [← hθdef]; field_simp; ring
    have hn : ((m * (b + 1) : ℕ) : ℝ) ≤ 2 * ((m * b : ℕ) : ℝ) := by
      have : m * (b + 1) ≤ 2 * (m * b) := by nlinarith
      exact_mod_cast this
    rw [hsv]
    push_cast [Nat.cast_mul] at hN hn ⊢
    have hmb0 : (0 : ℝ) ≤ (m : ℝ) * (b : ℝ) := by positivity
    have key : (m : ℝ) * ((b : ℝ) + 1) * ((m : ℝ) * (b : ℝ)) * (1 / (16 * ((m : ℝ) * (b : ℝ) + 1) ^ 2)) +
        (m : ℝ) * ((b : ℝ) + 1) * (1 / (16 * ((m : ℝ) * (b : ℝ) + 1) ^ 2)) =
        (m : ℝ) * ((b : ℝ) + 1) / (16 * ((m : ℝ) * (b : ℝ) + 1)) := by
      field_simp
    rw [key, div_le_iff₀ (by positivity)]
    nlinarith
  have hmeas := measurableSet_close m b θ
  have hcl : μ.real {p | close m b θ p} = 1 - μ.real {p | close m b θ p}ᶜ := by
    rw [measureReal_compl hmeas, probReal_univ]; ring
  have hge : (1 / 2 : ℝ) ≤ μ.real {p | close m b θ p} := by rw [hcl]; linarith
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [this]
  exact ENNReal.ofReal_le_ofReal hge

/-! ## O1 sub-lemmas (geometry of the perturbed free sum) -/

/-- near-identity bound: if `ψ l (v i)` is within `ε` of the identity matrix, coefficients are
controlled by the functionals. -/
private theorem near_id {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E] (v : ι → E)
    (ψ : ι → E →ₗ[ℝ] ℝ) (ε : ℝ) (hε : (Fintype.card ι : ℝ) * ε ≤ 1 / 2)
    (hψ : ∀ l i, |ψ l (v i) - if l = i then 1 else 0| ≤ ε) (c : ι → ℝ) (K : ℝ)
    (hK : ∀ l, |ψ l (∑ i, c i • v i)| ≤ K) (l : ι) : |c l| ≤ 2 * K := by
  have : Nonempty ι := ⟨l⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |c i|)
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hψ l l)
  have hgen : ∀ l', |c l'| ≤ K + |c i0| / 2 := by
    intro l'
    have hexp : c l' = ψ l' (∑ i, c i • v i) -
        ∑ i, c i * (ψ l' (v i) - if l' = i then 1 else 0) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [hexp]
    have h1 : |∑ i, c i * (ψ l' (v i) - if l' = i then 1 else 0)| ≤
        (Fintype.card ι : ℝ) * ε * |c i0| := by
      calc _ ≤ ∑ i, |c i * (ψ l' (v i) - if l' = i then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, |c i0| * ε := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul (hi0 i) (hψ l' i) (abs_nonneg _) (abs_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h2 : (Fintype.card ι : ℝ) * ε * |c i0| ≤ |c i0| / 2 := by nlinarith [abs_nonneg (c i0)]
    calc _ ≤ |ψ l' (∑ i, c i • v i)| + |∑ i, c i * (ψ l' (v i) - if l' = i then 1 else 0)| :=
          abs_sub _ _
      _ ≤ K + |c i0| / 2 := by linarith [hK l']
  have h3 := hgen i0
  have h4 : |c i0| ≤ 2 * K := by linarith
  linarith [hi0 l]


private theorem θ0_le (m b : ℕ) : 0 < θ0 m b ∧ (((m * b : ℕ) : ℝ) + 1) * θ0 m b ≤ 1 / 1000 := by
  have hN : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) + 1 := by have : (0 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by positivity
                                                  linarith
  refine ⟨by unfold θ0; positivity, ?_⟩
  unfold θ0
  rw [show (((m * b : ℕ) : ℝ) + 1) * (1 / (1000 * (((m * b : ℕ) : ℝ) + 1) ^ 8)) =
    1 / (1000 * (((m * b : ℕ) : ℝ) + 1) ^ 7) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ (((m * b : ℕ) : ℝ) + 1) ^ 7 := one_le_pow₀ hN
  linarith

/-! ## dual functionals for the good sets -/

/-- coordinate functional `x ↦ x_(k,j)` (zero for `j = b`). -/
private noncomputable def cfL (m b : ℕ) (k : Fin m) (j : Fin (b + 1)) : Point (m * b) →ₗ[ℝ] ℝ where
  toFun x := if h : (j : ℕ) < b then x (finProdFinEquiv (k, ⟨j, h⟩)) else 0
  map_add' x y := by split_ifs <;> simp
  map_smul' c x := by split_ifs <;> simp

private theorem cfL_apply (m b : ℕ) (k : Fin m) (j : Fin (b + 1)) (x : Point (m * b)) :
    cfL m b k j x = if h : (j : ℕ) < b then x (finProdFinEquiv (k, ⟨j, h⟩)) else 0 := rfl

/-- the dual functional attached to the good index `l`. -/
private noncomputable def psi (m b : ℕ) (f : Fin m → Fin (b + 1)) (l : Fin (m * (b + 1))) :
    Point (m * b) →ₗ[ℝ] ℝ :=
  cfL m b (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 -
    cfL m b (finProdFinEquiv.symm l).1 (f (finProdFinEquiv.symm l).1)

private theorem cfL_abs (m b : ℕ) (k : Fin m) (j : Fin (b + 1)) (x : Point (m * b)) (M : ℝ) (hM0 : 0 ≤ M)
    (hx : ∀ q, |x q| ≤ M) : |cfL m b k j x| ≤ M := by
  rw [cfL_apply]
  split_ifs
  · exact hx _
  · simpa using hM0

private theorem psi_abs (m b : ℕ) (f : Fin m → Fin (b + 1)) (l : Fin (m * (b + 1))) (x : Point (m * b))
    (M : ℝ) (hM0 : 0 ≤ M) (hx : ∀ q, |x q| ≤ M) : |psi m b f l x| ≤ 2 * M := by
  have h1 := cfL_abs m b (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 x M hM0 hx
  have h2 := cfL_abs m b (finProdFinEquiv.symm l).1 (f (finProdFinEquiv.symm l).1) x M hM0 hx
  simp only [psi, LinearMap.sub_apply]
  calc _ ≤ |cfL m b (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 x| +
        |cfL m b (finProdFinEquiv.symm l).1 (f (finProdFinEquiv.symm l).1) x| := abs_sub _ _
    _ ≤ 2 * M := by linarith

private theorem psi_ctr (m b : ℕ) (f : Fin m → Fin (b + 1)) (l i : Fin (m * (b + 1)))
    (hl : l ∈ goodSet m b f) (hi : i ∈ goodSet m b f) :
    psi m b f l (ctr m b i) = if l = i then 1 else 0 := by
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨⟨k', j'⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [mem_goodSet] at hl hi
  have hl' : (j : ℕ) ≠ (f k : ℕ) := fun h => hl (Fin.ext h)
  have hi' : (j' : ℕ) ≠ (f k' : ℕ) := fun h => hi (Fin.ext h)
  have hj := j.isLt
  have hj' := j'.isLt
  have hfk := (f k).isLt
  simp only [psi, LinearMap.sub_apply, Equiv.symm_apply_apply, cfL_apply, ctr_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    simp only [true_and, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hk' : k' ≠ k := Ne.symm hk
    simp [hk]

private theorem psi_near (m b : ℕ) (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (θ : ℝ) (hc : close m b θ (a, y)) (f : Fin m → Fin (b + 1)) (l i : Fin (m * (b + 1)))
    (hl : l ∈ goodSet m b f) (hi : i ∈ goodSet m b f) :
    |psi m b f l (a i) - (if l = i then 1 else 0)| ≤ 2 * θ := by
  rw [← psi_ctr m b f l i hl hi, ← map_sub]
  have hθ : 0 ≤ θ := le_trans (abs_nonneg _) (hc.2 i)
  exact psi_abs m b f l _ θ hθ (fun q => by simpa using hc.1 i q)

private theorem psi_near' (m b : ℕ) (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (θ : ℝ) (hc : close m b θ (a, y)) (f : Fin m → Fin (b + 1)) (l i : goodSet m b f) :
    |psi m b f l.1 (a i.1) - (if l = i then 1 else 0)| ≤ 2 * θ := by
  have h := psi_near m b a y θ hc f l.1 i.1 l.2 i.2
  by_cases hli : l = i
  · subst hli; simpa using h
  · have : l.1 ≠ i.1 := fun h' => hli (Subtype.ext h')
    simpa [hli, this] using h

private theorem card_good_eps (m b : ℕ) (f : Fin m → Fin (b + 1)) :
    (Fintype.card (goodSet m b f) : ℝ) * (2 * θ0 m b) ≤ 1 / 2 := by
  rw [Fintype.card_coe, goodSet_card]
  obtain ⟨h0, h1⟩ := θ0_le m b
  nlinarith

private theorem cfL_sum_ctr (m b : ℕ) (k k0 : Fin m) (j0 : Fin (b + 1)) :
    ∑ j : Fin (b + 1), cfL m b k0 j0 (ctr m b (finProdFinEquiv (k, j))) = 0 := by
  simp only [cfL_apply]
  split_ifs with h
  · simp only [ctr_apply]
    by_cases hk : k0 = k
    · simp only [hk, if_true]
      rw [Fin.sum_univ_castSucc]
      have hc : ∀ i : Fin b, (if ((Fin.castSucc i : Fin (b + 1)) : ℕ) = (j0 : ℕ) then (1 : ℝ)
          else if ((Fin.castSucc i : Fin (b + 1)) : ℕ) = b then -1 else 0) =
          if i = ⟨j0, h⟩ then 1 else 0 := by
        intro i
        have := i.isLt
        simp only [Fin.val_castSucc, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | norm_num
      rw [Finset.sum_congr rfl (fun i _ => hc i), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, Fin.val_last]
      have : b ≠ (j0 : ℕ) := by omega
      simp [this]
    · simp [hk]
  · simp

private theorem psi_sum_ctr (m b : ℕ) (f : Fin m → Fin (b + 1)) (l : Fin (m * (b + 1))) (k : Fin m) :
    ∑ j : Fin (b + 1), psi m b f l (ctr m b (finProdFinEquiv (k, j))) = 0 := by
  simp only [psi, LinearMap.sub_apply, Finset.sum_sub_distrib, cfL_sum_ctr, sub_self]

set_option maxHeartbeats 1000000 in
/-- the smallest singular value of a good set is bounded below on the closeness event. -/
private theorem sMin_good (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (hc : close m b (θ0 m b) (a, y)) (f : Fin m → Fin (b + 1)) :
    1 / (4 * ((m * b : ℕ) : ℝ)) ≤ sMin a (goodSet m b f) := by
  have hd : 0 < m * b := Nat.mul_pos hm hb
  have hcard : Fintype.card (goodSet m b f) = m * b := by rw [Fintype.card_coe, goodSet_card]
  have hne : (goodSet m b f).Nonempty := by
    rw [← Finset.card_pos, goodSet_card]; exact hd
  obtain ⟨i0, hi0⟩ := hne
  apply le_csInf
  · exact ⟨_, EuclideanSpace.single (⟨i0, hi0⟩ : goodSet m b f) (1 : ℝ), by simp, rfl⟩
  · rintro r ⟨u, hu, rfl⟩
    have hK : ∀ l : goodSet m b f, |psi m b f l.1 (∑ i : goodSet m b f, u i • a i.1)| ≤
        2 * ‖∑ i : goodSet m b f, u i • a i.1‖ := fun l =>
      psi_abs m b f l.1 _ _ (norm_nonneg _) (fun q => by
        have := PiLp.norm_apply_le (∑ i : goodSet m b f, u i • a i.1) q
        simpa [Real.norm_eq_abs] using this)
    have hu' : ∀ l : goodSet m b f, |u l| ≤ 2 * (2 * ‖∑ i : goodSet m b f, u i • a i.1‖) := fun l =>
      near_id (fun i : goodSet m b f => a i.1) (fun l => psi m b f l.1) (2 * θ0 m b)
        (card_good_eps m b f) (psi_near' m b a y _ hc f) (fun i => u i) _ hK l
    set X := ‖∑ i : goodSet m b f, u i • a i.1‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have hsq : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) * (4 * X) ^ 2 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      rw [← h1]
      calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : goodSet m b f, (4 * X) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            rw [Real.norm_eq_abs]
            have := hu' i
            exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hd1 : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by exact_mod_cast hd
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- a functional equal to one on `S` and below one on `T` exposes `conv S` in `conv (S ∪ T)`. -/
private theorem exposed_of_functional {d : ℕ} (S T : Set (Point d)) (φ : Point d →L[ℝ] ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hS1 : ∀ x ∈ S, φ x = 1) (hT1 : ∀ x ∈ T, φ x < 1) :
    IsExposed ℝ (convexHull ℝ (S ∪ T)) (convexHull ℝ S) := by
  have hlin : IsLinearMap ℝ (φ : Point d → ℝ) := φ.toLinearMap.isLinear
  have hSle : convexHull ℝ S ⊆ {x | φ x = 1} := by
    intro x hx
    have h1 := convexHull_min (fun z hz => (show φ z ≤ 1 from (hS1 z hz).le))
      (convex_halfSpace_le hlin 1) hx
    have h2 := convexHull_min (fun z hz => (show 1 ≤ φ z from (hS1 z hz).ge))
      (convex_halfSpace_ge hlin 1) hx
    exact le_antisymm h1 h2
  have hTlt : convexHull ℝ T ⊆ {x | φ x < 1} := convexHull_min hT1 (convex_halfSpace_lt hlin 1)
  have hAle : convexHull ℝ (S ∪ T) ⊆ {x | φ x ≤ 1} := convexHull_min (by
      rintro z (hz | hz)
      exacts [(hS1 z hz).le, (hT1 z hz).le]) (convex_halfSpace_le hlin 1)
  intro _
  refine ⟨φ, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨convexHull_mono Set.subset_union_left hx, fun z hz => ?_⟩
    have := hSle hx
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; exact hAle hz
  · rintro x ⟨hx, hmax⟩
    have ⟨s0, hs0⟩ := hS
    have hge : 1 ≤ φ x := by
      have := hmax s0 (subset_convexHull ℝ _ (Or.inl hs0)); rwa [hS1 s0 hs0] at this
    rw [convexHull_union hS hT, mem_convexJoin] at hx
    obtain ⟨p, hp, r, hr, α, β, hα, hβ, hαβ, rfl⟩ := hx
    have hp1 := hSle hp
    have hr1 := hTlt hr
    simp only [Set.mem_ofPred_eq] at hp1 hr1
    simp only [map_add, map_smul, smul_eq_mul, hp1] at hge
    have hβ0 : β = 0 := by nlinarith
    subst hβ0
    have : α = 1 := by linarith
    subst this
    simpa using hp

set_option maxHeartbeats 1000000 in
/-- the facet lemma: on the closeness event, with well-balanced right-hand sides,
every good set is an exposed simplicial facet. -/
private theorem facet_core (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (hc : close m b (θ0 m b) (a, y)) (y' : Fin (m * (b + 1)) → ℝ) (Ylo Yhi : ℝ) (hlo : 0 < Ylo)
    (hy : ∀ i, Ylo ≤ y' i ∧ y' i ≤ Yhi)
    (hr : 4 * ((m * b : ℕ) : ℝ) * ((b : ℝ) + 1) * θ0 m b * Yhi < Ylo) (f : Fin m → Fin (b + 1)) :
    goodSet m b f ∈ optSimp a y' 0 := by
  classical
  have hd : 0 < m * b := Nat.mul_pos hm hb
  have hθ := (θ0_le m b).1
  have hcardG : Fintype.card (goodSet m b f) = m * b := by rw [Fintype.card_coe, goodSet_card]
  have hε := card_good_eps m b f
  have hnear := psi_near' m b a y _ hc f
  have hli : LinearIndependent ℝ (fun i : goodSet m b f => a i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have h := near_id (fun i : goodSet m b f => a i.1) (fun l => psi m b f l.1) _ hε hnear g 0
      (fun l => by simp only [hg, map_zero, abs_zero, le_refl]) l
    have : |g l| ≤ 0 := by linarith
    exact abs_nonpos_iff.mp this
  have hcardF : Fintype.card (goodSet m b f) = Module.finrank ℝ (Point (m * b)) := by
    rw [hcardG, finrank_euclideanSpace_fin]
  set B := basisOfLinearIndependentOfCardEqFinrank' _ hli hcardF with hBdef
  have hB : ∀ i, B i = a i.1 := fun i => by simp [B, basisOfLinearIndependentOfCardEqFinrank']
  set φ : Point (m * b) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (∑ l : goodSet m b f, y' l.1 • B.coord l) with hφdef
  have hφ : ∀ x, φ x = ∑ l : goodSet m b f, y' l.1 * B.repr x l := by
    intro x; simp [φ]
  have hφG : ∀ i (hi : i ∈ goodSet m b f), φ (a i) = y' i := by
    intro i hi
    rw [hφ, ← hB ⟨i, hi⟩, B.repr_self]
    simp [Finsupp.single_apply]
  have hyp : ∀ i, 0 < y' i := fun i => lt_of_lt_of_le hlo (hy i).1
  have hφoff : ∀ j, j ∉ goodSet m b f → φ (a j) < y' j := by
    intro j hj
    obtain ⟨⟨k, jj⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [mem_goodSet, not_not] at hj
    subst hj
    set e := ∑ j'' : Fin (b + 1), a (finProdFinEquiv (k, j'')) with he
    have hKe : ∀ l : goodSet m b f, |psi m b f l.1 e| ≤ ((b : ℝ) + 1) * (2 * θ0 m b) := by
      intro l
      have h0 := psi_sum_ctr m b f l.1 k
      have hpe : psi m b f l.1 e = ∑ jj, psi m b f l.1
          (a (finProdFinEquiv (k, jj)) - ctr m b (finProdFinEquiv (k, jj))) := by
        simp only [he, map_sum, map_sub, Finset.sum_sub_distrib, h0, sub_zero]
      rw [hpe]
      calc _ ≤ ∑ jj : Fin (b + 1), |psi m b f l.1
            (a (finProdFinEquiv (k, jj)) - ctr m b (finProdFinEquiv (k, jj)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _jj : Fin (b + 1), 2 * θ0 m b := Finset.sum_le_sum fun jj _ =>
            psi_abs m b f l.1 _ _ hθ.le (fun q => by simpa using hc.1 _ q)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hsum : ∑ l : goodSet m b f, B.repr e l • a l.1 = e := by
      conv_rhs => rw [← B.sum_repr e]
      simp only [hB]
    have hcoef : ∀ l, |B.repr e l| ≤ 2 * (((b : ℝ) + 1) * (2 * θ0 m b)) := fun l =>
      near_id (fun i : goodSet m b f => a i.1) (fun l => psi m b f l.1) _ hε hnear
        (fun l => B.repr e l) _ (fun l => by rw [hsum]; exact hKe l) l
    have hφe : φ e < Ylo := by
      rw [hφ]
      calc _ ≤ |∑ l : goodSet m b f, y' l.1 * B.repr e l| := le_abs_self _
        _ ≤ ∑ l : goodSet m b f, |y' l.1 * B.repr e l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : goodSet m b f, Yhi * (2 * (((b : ℝ) + 1) * (2 * θ0 m b))) :=
            Finset.sum_le_sum fun l _ => by
              rw [abs_mul, abs_of_pos (hyp _)]
              exact mul_le_mul (hy _).2 (hcoef l) (abs_nonneg _) (le_trans (hyp l.1).le (hy l.1).2)
        _ = 4 * ((m * b : ℕ) : ℝ) * ((b : ℝ) + 1) * θ0 m b * Yhi := by
            rw [Finset.sum_const, Finset.card_univ, hcardG, nsmul_eq_mul]; ring
        _ < Ylo := hr
    have hsplit : φ e = φ (a (finProdFinEquiv (k, f k))) +
        ∑ jj ∈ Finset.univ.erase (f k), y' (finProdFinEquiv (k, jj)) := by
      rw [he, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f k))]
      congr 1
      apply Finset.sum_congr rfl
      intro jj hjj
      exact hφG _ ((mem_goodSet m b f k jj).mpr (Finset.ne_of_mem_erase hjj))
    have hlow : Ylo ≤ ∑ jj ∈ Finset.univ.erase (f k), y' (finProdFinEquiv (k, jj)) := by
      have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase (f k))
        (fun jj => y' (finProdFinEquiv (k, jj))) Ylo (fun jj _ => (hy _).1)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have hb1 : (1 : ℝ) ≤ ((b + 1 - 1 : ℕ) : ℝ) := by
        rw [Nat.add_sub_cancel]; exact_mod_cast hb
      nlinarith
    have := hyp (finProdFinEquiv (k, f k))
    linarith
  set sc : Fin (m * (b + 1)) → Point (m * b) := fun i => (y' i)⁻¹ • a i with hsc
  have hS1 : ∀ x ∈ sc '' (goodSet m b f : Set (Fin (m * (b + 1)))), φ x = 1 := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [hsc, map_smul, smul_eq_mul, hφG i hi]
    exact inv_mul_cancel₀ (hyp i).ne'
  have hT1 : ∀ x ∈ ({0} ∪ sc '' (goodSet m b f : Set (Fin (m * (b + 1))))ᶜ), φ x < 1 := by
    rintro x (h0 | ⟨j, hj, rfl⟩)
    · rw [Set.mem_singleton_iff] at h0; rw [h0, map_zero]; norm_num
    · simp only [hsc, map_smul, smul_eq_mul]
      have := hφoff j hj
      rw [inv_mul_lt_iff₀ (hyp j)]; linarith
  have hSne : (sc '' (goodSet m b f : Set (Fin (m * (b + 1))))).Nonempty := by
    obtain ⟨i0, hi0⟩ : (goodSet m b f).Nonempty := by
      rw [← Finset.card_pos, goodSet_card]; exact hd
    exact ⟨_, i0, hi0, rfl⟩
  have hunion : ({0} ∪ Set.range sc : Set (Point (m * b))) =
      sc '' (goodSet m b f : Set (Fin (m * (b + 1)))) ∪
        ({0} ∪ sc '' (goodSet m b f : Set (Fin (m * (b + 1))))ᶜ) := by
    rw [← Set.image_univ, ← Set.union_compl_self (goodSet m b f : Set (Fin (m * (b + 1)))),
      Set.image_union, Set.union_left_comm]
  have hexp := exposed_of_functional _ _ φ hSne ⟨0, Or.inl rfl⟩ hS1 hT1
  rw [← hunion] at hexp
  have hlin : IsLinearMap ℝ (φ : Point (m * b) → ℝ) := φ.toLinearMap.isLinear
  have hne : convexHull ℝ (sc '' (goodSet m b f : Set (Fin (m * (b + 1))))) ≠
      convexHull ℝ ({0} ∪ Set.range sc) := by
    intro heq
    have h0 : (0 : Point (m * b)) ∈ convexHull ℝ (sc '' (goodSet m b f : Set (Fin (m * (b + 1))))) := by
      rw [heq]; exact subset_convexHull ℝ _ (Or.inl rfl)
    have := convexHull_min (fun z hz => (show 1 ≤ φ z from (hS1 z hz).ge))
      (convex_halfSpace_ge hlin 1) h0
    have h1 : (1 : ℝ) ≤ φ 0 := this
    rw [map_zero] at h1
    norm_num at h1
  unfold optSimp
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨goodSet_card m b f, hli, hexp, hSne.mono (subset_convexHull ℝ _), hne,
    ⟨0, fun _ => le_refl _, fun _ _ => rfl, by simp⟩⟩


private theorem fold_spec {n d : ℕ} (a : Fin n → Point d) (L : List (DSet n d)) (b0 : Finset (Fin n))
    (hb0 : b0.card = d) :
    (L.foldl (fun best J => if best.card = d ∧ sMin a J.1 ≤ sMin a best then best else J.1) b0).card = d ∧
    sMin a b0 ≤ sMin a (L.foldl (fun best J =>
      if best.card = d ∧ sMin a J.1 ≤ sMin a best then best else J.1) b0) ∧
    ∀ J ∈ L, sMin a J.1 ≤ sMin a (L.foldl (fun best J =>
      if best.card = d ∧ sMin a J.1 ≤ sMin a best then best else J.1) b0) := by
  induction L generalizing b0 with
  | nil => exact ⟨hb0, le_refl _, fun J hJ => absurd hJ (List.not_mem_nil)⟩
  | cons J L ih =>
    rw [List.foldl_cons]
    set b1 := (if b0.card = d ∧ sMin a J.1 ≤ sMin a b0 then b0 else J.1) with hb1
    have hb1c : b1.card = d ∧ sMin a b0 ≤ sMin a b1 ∧ sMin a J.1 ≤ sMin a b1 := by
      rw [hb1]
      split_ifs with h
      · exact ⟨hb0, le_refl _, h.2⟩
      · have : ¬ sMin a J.1 ≤ sMin a b0 := fun h' => h ⟨hb0, h'⟩
        exact ⟨J.2, le_of_lt (lt_of_not_ge this), le_refl _⟩
    obtain ⟨h1, h2, h3⟩ := ih b1 hb1c.1
    refine ⟨h1, le_trans hb1c.2.1 h2, fun J' hJ' => ?_⟩
    rcases List.mem_cons.mp hJ' with rfl | hJ'
    · exact le_trans hb1c.2.2 h2
    · exact h3 J' hJ'

/-- argmax property of `bestSample`. -/
private theorem bestSample_spec {n d : ℕ} (a : Fin n → Point d) (draw : Fin (sampleCount n d) → DSet n d)
    (hd : 1 ≤ d) (t : Fin (sampleCount n d)) :
    (bestSample a draw).card = d ∧ sMin a (draw t).1 ≤ sMin a (bestSample a draw) := by
  unfold bestSample
  have hmem : draw t ∈ List.ofFn draw := List.mem_ofFn.mpr ⟨t, rfl⟩
  obtain ⟨J, L, hL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  rw [hL] at hmem ⊢
  rw [List.foldl_cons]
  have h0 : ¬ ((∅ : Finset (Fin n)).card = d ∧ sMin a J.1 ≤ sMin a ∅) := by
    rintro ⟨h, -⟩; simp at h; omega
  rw [if_neg h0]
  obtain ⟨h1, h2, h3⟩ := fold_spec a L J.1 J.2
  refine ⟨h1, ?_⟩
  rcases List.mem_cons.mp hmem with h | h
  · rw [h]; exact h2
  · exact h3 _ h

/-- power-of-two scale bounds. -/
private theorem scaleK_bounds {n d : ℕ} (a : Fin n → Point d) (I : Finset (Fin n)) (h : 0 < sMin a I) :
    sMin a I / 2 < scaleK a I ∧ scaleK a I ≤ sMin a I := by
  unfold scaleK
  set s := sMin a I with hs
  set L := Real.logb 2 s with hL
  have hpow : (2 : ℝ) ^ L = s := Real.rpow_logb (by norm_num) (by norm_num) h
  have hk : (2 : ℝ) ^ (Int.floor L) = (2 : ℝ) ^ ((Int.floor L : ℝ)) := (Real.rpow_intCast 2 _).symm
  rw [hk]
  constructor
  · have h1 : (2 : ℝ) ^ L < (2 : ℝ) ^ ((Int.floor L : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one L)
    rw [Real.rpow_add_one (by norm_num), hpow] at h1
    linarith
  · calc (2 : ℝ) ^ ((Int.floor L : ℝ)) ≤ (2 : ℝ) ^ L :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le L)
      _ = s := hpow

private theorem scaleM_bounds {n d : ℕ} (a : Fin n → Point d) (y : Fin n → ℝ) (h : 0 < maxDataNorm a y) :
    4 * maxDataNorm a y ≤ scaleM a y ∧ scaleM a y ≤ 8 * maxDataNorm a y := by
  unfold scaleM
  set s := maxDataNorm a y with hs
  set L := Real.logb 2 s with hL
  have hpow : (2 : ℝ) ^ L = s := Real.rpow_logb (by norm_num) (by norm_num) h
  have hk : (2 : ℝ) ^ (Int.ceil L + 2) = (2 : ℝ) ^ ((Int.ceil L : ℝ) + 2) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hk]
  have e1 : (2 : ℝ) ^ (L + 2) = 4 * s := by
    rw [Real.rpow_add (by norm_num), hpow]; norm_num; ring
  have e2 : (2 : ℝ) ^ (L + 3) = 8 * s := by
    rw [Real.rpow_add (by norm_num), hpow]; norm_num; ring
  constructor
  · rw [← e1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Int.le_ceil L])
  · rw [← e2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Int.ceil_lt_add_one L])

/-- `sMin` is at most the norm of any selected column. -/
private theorem sMin_le_norm {n d : ℕ} (a : Fin n → Point d) (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    sMin a I ≤ ‖a i‖ := by
  classical
  unfold sMin
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨u, -, rfl⟩
    exact norm_nonneg _
  · refine ⟨EuclideanSpace.single (⟨i, hi⟩ : I) 1, by simp, ?_⟩
    simp [ite_smul]

private theorem dev_norm (m b : ℕ) (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (hc : close m b (θ0 m b) (a, y)) (i : Fin (m * (b + 1))) : ‖a i - ctr m b i‖ ≤ 1 := by
  obtain ⟨hθ, hθd⟩ := θ0_le m b
  have hd0 : (0 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by positivity
  have hθ1 : θ0 m b ≤ 1 := by nlinarith
  have hdθ : ((m * b : ℕ) : ℝ) * θ0 m b ≤ 1 := by nlinarith
  have hsq : ‖a i - ctr m b i‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ q, ‖(a i - ctr m b i) q‖ ^ 2 ≤ ∑ _q : Fin (m * b), θ0 m b ^ 2 := by
          apply Finset.sum_le_sum; intro q _
          rw [Real.norm_eq_abs, sq_abs]
          have h := hc.1 i q
          have : (a i - ctr m b i) q = a i q - ctr m b i q := rfl
          rw [this]
          have h0 := abs_nonneg (a i q - ctr m b i q)
          rw [← sq_abs]; nlinarith
      _ = ((m * b : ℕ) : ℝ) * θ0 m b ^ 2 := by simp
      _ ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (a i - ctr m b i)]

/-- data norm on the closeness event. -/
private theorem mdn_close (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (hc : close m b (θ0 m b) (a, y)) :
    (∀ i, ‖a i‖ ≤ maxDataNorm a y) ∧ maxDataNorm a y ≤ ((m * b : ℕ) : ℝ) + 2 := by
  unfold maxDataNorm
  have hbdd : BddAbove (Set.range fun i : Fin (m * (b + 1)) => Real.sqrt (y i ^ 2 + ‖a i‖ ^ 2)) :=
    (Set.finite_range _).bddAbove
  obtain ⟨hθ, hθd⟩ := θ0_le m b
  have hd0 : (0 : ℝ) ≤ ((m * b : ℕ) : ℝ) := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · refine le_trans ?_ (le_csSup hbdd ⟨i, rfl⟩)
    have := Real.sqrt_le_sqrt (show ‖a i‖ ^ 2 ≤ y i ^ 2 + ‖a i‖ ^ 2 by nlinarith [sq_nonneg (y i)])
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  · have hne : Nonempty (Fin (m * (b + 1))) := ⟨⟨0, by positivity⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have hy : |y i| ≤ 1 := le_trans (hc.2 i) (by nlinarith)
    have ha : ‖a i‖ ≤ ((m * b : ℕ) : ℝ) + 1 := by
      have h1 := norm_ctr_le m b i
      have h2 := dev_norm m b a y hc i
      have h3 : ‖a i‖ ≤ ‖a i - ctr m b i‖ + ‖ctr m b i‖ := by
        have := norm_add_le (a i - ctr m b i) (ctr m b i)
        simpa using this
      linarith
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : y i ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y i)]
    have h5 : ‖a i‖ ^ 2 ≤ (((m * b : ℕ) : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    nlinarith

/-- the final inequality on the scales. -/
private theorem hr_arith (X Bb sq M κ θ : ℝ) (hX : 1 ≤ X) (hB : 0 ≤ Bb) (hBX : Bb ≤ X) (hsq0 : 0 ≤ sq)
    (hsq : sq ≤ X) (hM0 : 0 < M) (hM : M ≤ 8 * (X + 2)) (hκ : 1 / (8 * X) < κ)
    (hθ : θ = 1 / (1000 * (X + 1) ^ 8)) :
    4 * X * (Bb + 1) * θ * (sq * M ^ 2 / (4 * κ)) < M := by
  have hκp : 0 < κ := lt_trans (by positivity) hκ
  have hθp : 0 < θ := by rw [hθ]; positivity
  have hX0 : 0 ≤ X := by linarith
  have k1 : X * (Bb + 1) * θ * sq * M ≤ X * (X + 1) * θ * X * (8 * (X + 2)) := by
    have a1 : X * (Bb + 1) ≤ X * (X + 1) := by nlinarith
    have a2 : X * (Bb + 1) * θ ≤ X * (X + 1) * θ := by nlinarith
    have a3 : X * (Bb + 1) * θ * sq ≤ X * (X + 1) * θ * X := by
      apply mul_le_mul a2 hsq hsq0 (by positivity)
    exact mul_le_mul a3 hM hM0.le (by positivity)
  have k2 : X * (X + 1) * θ * X * (8 * (X + 2)) < 1 / (8 * X) := by
    rw [hθ]
    have hp : (0 : ℝ) < (X + 1) := by linarith
    rw [show X * (X + 1) * (1 / (1000 * (X + 1) ^ 8)) * X * (8 * (X + 2)) =
      8 * X ^ 2 * (X + 2) / (1000 * (X + 1) ^ 7) by field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have q1 : X ^ 3 ≤ (X + 1) ^ 3 := pow_le_pow_left₀ hX0 (by linarith) 3
    have q2 : (X + 1) ^ 4 ≥ 1 := one_le_pow₀ (by linarith)
    have q3 : X + 2 ≤ 2 * (X + 1) := by linarith
    have q4 : 8 * X ^ 2 * (X + 2) * (8 * X) ≤ 128 * (X + 1) ^ 3 * (X + 1) := by
      have : 8 * X ^ 2 * (X + 2) * (8 * X) = 64 * X ^ 3 * (X + 2) := by ring
      rw [this]
      have : 64 * X ^ 3 * (X + 2) ≤ 64 * (X + 1) ^ 3 * (2 * (X + 1)) :=
        mul_le_mul (by nlinarith) q3 (by linarith) (by positivity)
      linarith
    have q5 : 128 * (X + 1) ^ 3 * (X + 1) < 1 * (1000 * (X + 1) ^ 7) := by
      have : (X + 1) ^ 7 = (X + 1) ^ 4 * (X + 1) ^ 3 := by ring
      rw [this]
      have : (X + 1) ^ 3 * (X + 1) ≤ (X + 1) ^ 4 * (X + 1) ^ 3 := by nlinarith [pow_pos hp 3]
      nlinarith [pow_pos hp 3, pow_pos hp 4]
    linarith
  have key : X * (Bb + 1) * θ * sq * M < κ := by linarith
  rw [show 4 * X * (Bb + 1) * θ * (sq * M ^ 2 / (4 * κ)) = (X * (Bb + 1) * θ * sq * M) * M / κ by
    field_simp]
  rw [div_lt_iff₀ hκp]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- geometry: on the closeness event, with a good draw, the first-phase shadow has `(b+1)^m` elements. -/
private theorem firstPhase_lb (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (a : Fin (m * (b + 1)) → Point (m * b)) (y : Fin (m * (b + 1)) → ℝ)
    (hc : close m b (θ0 m b) (a, y))
    (draw : Fin (sampleCount (m * (b + 1)) (m * b)) → DSet (m * (b + 1)) (m * b))
    (hg : goodDraw m b draw) (z : Point (m * b)) (w : Fin (m * (b + 1)) → ℝ) :
    ((b + 1) ^ m : ℕ) ≤ firstPhaseSteps a y z draw w := by
  have hd1 : 1 ≤ m * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨t0, f0, hf0⟩ := hg
  obtain ⟨hIc, hIs⟩ := bestSample_spec a draw hd1 t0
  set I := bestSample a draw with hI
  have hdpos : (0 : ℝ) < ((m * b : ℕ) : ℝ) := by exact_mod_cast hd1
  have hs0 : 1 / (4 * ((m * b : ℕ) : ℝ)) ≤ sMin a I := by
    have := sMin_good m b hm hb a y hc f0
    rw [← hf0] at this
    exact le_trans this hIs
  have hsp : 0 < sMin a I := lt_of_lt_of_le (by positivity) hs0
  obtain ⟨hk1, hk2⟩ := scaleK_bounds a I hsp
  obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  have hsn := sMin_le_norm a I i0 hi0
  obtain ⟨hDn, hDu⟩ := mdn_close m b hm hb a y hc
  have hD := hDn i0
  have hDp : 0 < maxDataNorm a y := by linarith
  obtain ⟨hM1, hM2⟩ := scaleM_bounds a y hDp
  set κ := scaleK a I with hκ
  set M := scaleM a y with hM
  set X : ℝ := ((m * b : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact_mod_cast hd1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hsqX : Real.sqrt X ≤ X := by
    have h1 := Real.sqrt_le_sqrt (show X ≤ X ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hκp : 0 < κ := by linarith
  have hMp : 0 < M := by linarith
  set Yhi : ℝ := Real.sqrt X * M ^ 2 / (4 * κ) with hYhi
  have hMY : M ≤ Yhi := by
    rw [hYhi, le_div_iff₀ (by positivity)]
    have h4 : 4 * κ ≤ M := by linarith
    have h5 : M ≤ Real.sqrt X * M := by nlinarith
    nlinarith
  have hy : ∀ i, M ≤ relaxedRhs (d := m * b) I κ M i ∧ relaxedRhs (d := m * b) I κ M i ≤ Yhi := by
    intro i
    unfold relaxedRhs
    split_ifs
    · exact ⟨le_refl _, hMY⟩
    · exact ⟨hMY, le_refl _⟩
  have hBX : (b : ℝ) ≤ X := by
    rw [hX]; push_cast
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : (0 : ℝ) ≤ (b : ℝ) := by positivity
    nlinarith
  have hr : 4 * X * ((b : ℝ) + 1) * θ0 m b * Yhi < M := by
    refine hr_arith X (b : ℝ) (Real.sqrt X) M κ (θ0 m b) hX1 (by positivity) hBX (Real.sqrt_nonneg _)
      hsqX hMp (by linarith) ?_ (by unfold θ0; rfl)
    have : 1 / (8 * X) = (1 / (4 * X)) / 2 := by field_simp; ring
    rw [this]; linarith
  have hmem : ∀ f : Fin m → Fin (b + 1), goodSet m b f ∈
      shadow a (relaxedRhs (d := m * b) I κ M)
        (∑ i ∈ I, (sampledCoefficients (d := m * b) I w i) • a i) z := by
    intro f
    classical
    unfold shadow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr (goodSet_card m b f), 0,
      Submodule.zero_mem _, ?_⟩
    exact facet_core m b hm hb a y hc _ M Yhi hMp hy hr f
  have hsub : Finset.univ.image (goodSet m b) ⊆
      shadow a (relaxedRhs (d := m * b) I κ M)
        (∑ i ∈ I, (sampledCoefficients (d := m * b) I w i) • a i) z := by
    intro J hJ
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hJ
    exact hmem f
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (goodSet_inj m b), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

end FirstPhaseCounterexample

namespace FirstPhaseCounterexample
open SmoothedSimplex.TwoPhase MeasureTheory
open scoped Pointwise

private theorem sMin_smul {n d : ℕ} {rscale : ℝ} (hrscale : 0 ≤ rscale) (a : Fin n → Point d)
    (I : Finset (Fin n)) : sMin (fun i => rscale • a i) I = rscale * sMin a I := by
  unfold sMin
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hrscale]
  congr 1
  have hnorm (u : EuclideanSpace ℝ I) :
      ‖∑ i : I, (u i) • (rscale • a i.1)‖ = rscale * ‖∑ i : I, (u i) • a i.1‖ := by
    simp only [smul_comm (u _) rscale]
    rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrscale]
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (hnorm u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hnorm u).symm⟩

private theorem maxDataNorm_smul {n d : ℕ} {rscale : ℝ} (hrscale : 0 ≤ rscale) (a : Fin n → Point d)
    (y : Fin n → ℝ) : maxDataNorm (fun i => rscale • a i) (fun i => rscale * y i) = rscale * maxDataNorm a y := by
  have hrow (i : Fin n) : Real.sqrt ((rscale * y i) ^ 2 + ‖rscale • a i‖ ^ 2) =
      rscale * Real.sqrt (y i ^ 2 + ‖a i‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrscale,
      show (rscale * y i) ^ 2 + (rscale * ‖a i‖) ^ 2 = rscale ^ 2 * (y i ^ 2 + ‖a i‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrscale]
  simp only [maxDataNorm, sSup_range, hrow]
  exact (Real.smul_iSup_of_nonneg hrscale _).symm

private theorem bestSample_smul {n d : ℕ} {rscale : ℝ} (hrscale : 0 < rscale) (a : Fin n → Point d)
    (draw : Fin (sampleCount n d) → DSet n d) : bestSample (fun i => rscale • a i) draw = bestSample a draw := by
  have htest (I J : Finset (Fin n)) : sMin (fun i => rscale • a i) J ≤ sMin (fun i => rscale • a i) I ↔
      sMin a J ≤ sMin a I := by simp [sMin_smul hrscale.le, mul_le_mul_iff_right₀ hrscale]
  simp only [bestSample, htest]

private theorem logb_two_zpow (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

private theorem scaleK_zpow {n d : ℕ} (k : ℤ) (a : Fin n → Point d) (I : Finset (Fin n))
    (hI : 0 < sMin a I) : scaleK (fun i => (2 : ℝ) ^ k • a i) I = (2 : ℝ) ^ k * scaleK a I := by
  rw [scaleK, scaleK, sMin_smul (by positivity), Real.logb_mul (zpow_ne_zero _ (by norm_num)) hI.ne',
    logb_two_zpow,
    Int.floor_intCast_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem scaleM_zpow {n d : ℕ} (k : ℤ) (a : Fin n → Point d) (y : Fin n → ℝ)
    (hdata : 0 < maxDataNorm a y) : scaleM (fun i => (2 : ℝ) ^ k • a i)
      (fun i => (2 : ℝ) ^ k * y i) = (2 : ℝ) ^ k * scaleM a y := by
  rw [scaleM, scaleM, maxDataNorm_smul (by positivity), Real.logb_mul (zpow_ne_zero _ (by norm_num)) hdata.ne',
    logb_two_zpow,
    Int.ceil_intCast_add, add_assoc, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem relaxedRhs_smul {n d : ℕ} (I : Finset (Fin n)) {rscale : ℝ} (hrscale : 0 < rscale) (κ M : ℝ) (i : Fin n) :
    relaxedRhs (d := d) I (rscale * κ) (rscale * M) i = rscale * relaxedRhs (d := d) I κ M i := by
  unfold relaxedRhs
  split_ifs
  · rfl
  · by_cases hκ : κ = 0
    · simp [hκ]
    · field_simp

private theorem mem_optSimp_zero_iff {n d : ℕ} (a : Fin n → Point d) (y : Fin n → ℝ)
    (I : Finset (Fin n)) {rscale : ℝ} (hrscale : 0 < rscale) :
    I ∈ optSimp (fun i => rscale • a i) (fun i => rscale * y i) 0 ↔ I ∈ optSimp a y 0 := by
  classical
  have hscale (i : Fin n) : (rscale * y i)⁻¹ • (rscale • a i) = (y i)⁻¹ • a i := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hrscale.ne', mul_one]
  have hcone (a' : Fin n → Point d) : inCone a' I 0 :=
    ⟨0, by simp, by simp, by simp⟩
  have hli : LinearIndependent ℝ (fun i : I => rscale • a i.1) ↔ LinearIndependent ℝ (fun i : I => a i.1) := by
    exact LinearIndependent.units_smul_iff (fun i : I => a i.1)
      (fun _ => Units.mk0 rscale hrscale.ne')
  simp only [optSimp, Finset.mem_filter, hscale, hli, hcone, and_true]

private theorem mem_shadow_iff {n d : ℕ} (a : Fin n → Point d) (y : Fin n → ℝ)
    (t z : Point d) (I : Finset (Fin n)) : I ∈ shadow a y t z ↔ I ∈ optSimp a y 0 := by
  classical
  have hcone : inCone a I 0 := ⟨0, by simp, by simp, by simp⟩
  constructor
  · intro h
    obtain ⟨_, q, _, hq⟩ := Finset.mem_filter.mp h
    unfold optSimp at hq ⊢
    rcases Finset.mem_filter.mp hq with ⟨hc, hli, hexp, hne, hproper, _⟩
    exact Finset.mem_filter.mpr ⟨hc, hli, hexp, hne, hproper, hcone⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, 0, Submodule.zero_mem _, h⟩

private theorem firstPhaseSteps_zpow {n d : ℕ} (k : ℤ) (a : Fin n → Point d) (y : Fin n → ℝ)
    (draw : Fin (sampleCount n d) → DSet n d) (z : Point d) (w : Fin n → ℝ)
    (hs : 0 < sMin a (bestSample a draw)) (hdata : 0 < maxDataNorm a y) :
    firstPhaseSteps (fun i => (2 : ℝ) ^ k • a i) (fun i => (2 : ℝ) ^ k * y i) z draw w =
      firstPhaseSteps a y z draw w := by
  simp only [firstPhaseSteps, bestSample_smul (by positivity : 0 < (2 : ℝ) ^ k),
    scaleK_zpow k a _ hs, scaleM_zpow k a y hdata, firstPhaseShadow]
  apply congrArg Finset.card
  ext I
  rw [mem_shadow_iff, mem_shadow_iff, show relaxedRhs (d := d) (bestSample a draw)
      ((2 : ℝ) ^ k * scaleK a (bestSample a draw)) ((2 : ℝ) ^ k * scaleM a y) =
      (fun i => (2 : ℝ) ^ k * relaxedRhs (d := d) (bestSample a draw) (scaleK a (bestSample a draw))
         (scaleM a y) i) from funext (relaxedRhs_smul _ (by positivity) _ _),
      mem_optSimp_zero_iff a _ I (by positivity)]

end FirstPhaseCounterexample

namespace FirstPhaseCounterexample
open SmoothedSimplex.TwoPhase MeasureTheory

private abbrev LPData (n d : ℕ) := (Fin n → Point d) × (Fin n → ℝ)

private def scaledInputs {n d : ℕ} (s : ℝ) (p : LPData n d) : LPData n d :=
  (fun i => s • p.1 i, fun i => s * p.2 i)

private theorem scaledInputs_measurable {n d : ℕ} (s : ℝ) : Measurable (scaledInputs (n := n) (d := d) s) := by
  unfold scaledInputs
  fun_prop

private theorem scaledInputs_mul {n d : ℕ} (s t : ℝ) (p : LPData n d) :
    scaledInputs s (scaledInputs t p) = scaledInputs (s * t) p := by
  simp [scaledInputs, smul_smul, mul_assoc]

private theorem scaledInputs_one {n d : ℕ} (p : LPData n d) : scaledInputs 1 p = p := by
  simp [scaledInputs]

private theorem gaussianReal_smul (s c σ : ℝ) :
    (ProbabilityTheory.gaussianReal c ⟨σ ^ 2, sq_nonneg σ⟩).map (fun x => s * x) =
      ProbabilityTheory.gaussianReal (s * c) ⟨(s * σ) ^ 2, sq_nonneg (s * σ)⟩ := by
  calc
    _ = ProbabilityTheory.gaussianReal (s * c)
        (NNReal.mk (s ^ 2) (sq_nonneg s) * NNReal.mk (σ ^ 2) (sq_nonneg σ)) :=
      ProbabilityTheory.gaussianReal_map_const_mul s
    _ = _ := by
      congr 1
      apply NNReal.eq
      exact (mul_pow s σ 2).symm

private theorem gaussianVector_smul {d : ℕ} (s : ℝ) (c : Point d) (σ : ℝ) :
    (gaussianVector c σ).map (fun p => s • p) = gaussianVector (s • c) (s * σ) := by
  let μ (k : Fin d) := ProbabilityTheory.gaussianReal (c k) ⟨σ ^ 2, sq_nonneg σ⟩
  have hm (k : Fin d) : Measurable (fun x : ℝ => s * x) := by fun_prop
  have instIn (k : Fin d) := ProbabilityTheory.instIsProbabilityMeasureGaussianReal
    (c k) ⟨σ ^ 2, sq_nonneg σ⟩
  have inst (k : Fin d) : SigmaFinite ((μ k).map (fun x => s * x)) := by
    rw [show (μ k).map (fun x => s * x) = _ from gaussianReal_smul s (c k) σ]
    have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal (s * c k)
      ⟨(s * σ) ^ 2, sq_nonneg (s * σ)⟩
    infer_instance
  have hcop : (fun (p : Fin d → ℝ) => s • WithLp.toLp 2 p) =
      (fun p => WithLp.toLp 2 (fun k => s * p k)) := rfl
  unfold gaussianVector
  rw [Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def, hcop,
    ← Function.comp_def (WithLp.toLp 2), ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (fun k => (hm k).aemeasurable)]
  simp_rw [gaussianReal_smul]
  rfl

private theorem gaussianInput_smul {n d : ℕ} (s : ℝ) (c : Fin n → Point d) (y : Fin n → ℝ) (σ : ℝ) :
    (gaussianInput c y σ).map (scaledInputs s) =
      gaussianInput (fun i => s • c i) (fun i => s * y i) (s * σ) := by
  have instVec (i : Fin n) := gv_prob (c i) σ
  have instVecMap (i : Fin n) : SigmaFinite ((gaussianVector (c i) σ).map (fun p => s • p)) := by
    rw [gaussianVector_smul]
    have := gv_prob (s • c i) (s * σ)
    infer_instance
  have instReal (i : Fin n) := ProbabilityTheory.instIsProbabilityMeasureGaussianReal
    (y i) ⟨σ ^ 2, sq_nonneg σ⟩
  have instRealMap (i : Fin n) : SigmaFinite
      ((ProbabilityTheory.gaussianReal (y i) ⟨σ ^ 2, sq_nonneg σ⟩).map (fun x => s * x)) := by
    rw [gaussianReal_smul]
    have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal (s * y i)
      ⟨(s * σ) ^ 2, sq_nonneg (s * σ)⟩
    infer_instance
  unfold gaussianInput gaussianFamily
  change Measure.map (Prod.map (fun (p : Fin n → Point d) i => s • p i)
      (fun (v : Fin n → ℝ) i => s * v i)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (fun _ => (show Measurable (fun p : Point d => s • p) by fun_prop).aemeasurable),
    Measure.pi_map_pi (fun _ => (show Measurable (fun x : ℝ => s * x) by fun_prop).aemeasurable)]
  simp_rw [gaussianVector_smul, gaussianReal_smul]

end FirstPhaseCounterexample

namespace FirstPhaseCounterexample
open SmoothedSimplex.TwoPhase

private noncomputable def phaseOneBound (n d : ℕ) (σ : ℝ) : ℝ :=
  326 * (n : ℝ) * d * Real.log n * Real.logb 2 ((d : ℝ) * n / min 1 σ) *
    shadowBoundD n d (min 1 (σ^4) /
      (12960 * (d : ℝ) ^ (8.5 : ℝ) * (n : ℝ)^14 * (Real.log n) ^ (2.5 : ℝ)))

private noncomputable def inverseCutoffCoeff : ℝ := 12960 * 8000 ^ (4 : ℕ) + 3

private noncomputable def boundCoeff : ℝ :=
  (326 * 16000) * (58888678 * inverseCutoffCoeff ^ (6 : ℕ))

private theorem phaseOneBound_le {n d : ℕ} (hd : 3 ≤ d) (hnd : d < n) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσinv : σ⁻¹ ≤ 8000 * (n : ℝ) ^ 10) :
    phaseOneBound n d σ ≤ boundCoeff * (n : ℝ) ^ 415 := by
  set N : ℝ := (n : ℝ)
  set D : ℝ := (d : ℝ)
  set L : ℝ := Real.log n
  have hN : 4 ≤ N := by dsimp [N]; exact_mod_cast (show 4 ≤ n by omega)
  have hN1 : 1 ≤ N := by linarith
  have hD : 3 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hDN : D ≤ N := by dsimp [D, N]; exact_mod_cast hnd.le
  have hL1 : 1 ≤ L := by
    change 1 ≤ Real.log N
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLN : L ≤ N := by
    change Real.log N ≤ N
    linarith [Real.log_le_sub_one_of_pos (show 0 < N by linarith)]
  have hdPow : D ^ (8.5 : ℝ) ≤ N ^ (9 : ℕ) := by
    calc
      _ ≤ D ^ (9 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        gcongr
  have hlPow : L ^ (2.5 : ℝ) ≤ N ^ (3 : ℕ) := by
    calc
      _ ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ ≤ _ := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        gcongr
  have hσ4 : σ ^ (4 : ℕ) ≤ 1 := pow_le_one₀ hσ.le hσ1
  let denom := 12960 * D ^ (8.5 : ℝ) * N ^ (14 : ℕ) * L ^ (2.5 : ℝ)
  let η := σ ^ (4 : ℕ) / denom
  let cap := 1 / (3 * Real.sqrt (D * L))
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  have hη : 0 < η := div_pos (pow_pos hσ _) hdenom
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hηinv : η⁻¹ ≤ (12960 * 8000 ^ (4 : ℕ)) * N ^ (66 : ℕ) := by
    calc
      η⁻¹ = 12960 * D ^ (8.5 : ℝ) * N ^ (14 : ℕ) * L ^ (2.5 : ℝ) * (σ⁻¹) ^ (4 : ℕ) := by
        rw [show η = σ ^ (4 : ℕ) / denom from rfl, inv_div, div_eq_mul_inv, inv_pow]
      _ ≤ 12960 * N ^ (9 : ℕ) * N ^ (14 : ℕ) * N ^ (3 : ℕ) * (8000 * N ^ (10 : ℕ)) ^ (4 : ℕ) := by
        have hσpow : (σ⁻¹) ^ (4 : ℕ) ≤ (8000 * N ^ (10 : ℕ)) ^ (4 : ℕ) := by gcongr
        gcongr
      _ = _ := by ring
  have hcapinv : cap⁻¹ ≤ 3 * N ^ (66 : ℕ) := by
    have hsq : D * L ≤ N ^ (2 : ℕ) := by rw [pow_two]; gcongr
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith)] at hs
    rw [show cap⁻¹ = 3 * Real.sqrt (D * L) by simp [cap]]
    exact mul_le_mul_of_nonneg_left (hs.trans (le_self_pow₀ hN1 (by norm_num))) (by norm_num)
  have hmin : (min η cap)⁻¹ ≤ inverseCutoffCoeff * N ^ (66 : ℕ) := by
    have hsum : η⁻¹ + cap⁻¹ ≤ inverseCutoffCoeff * N ^ (66 : ℕ) := by
      unfold inverseCutoffCoeff
      linarith only [hηinv, hcapinv, show (12960 * 8000 ^ (4 : ℕ) + 3) * N ^ (66 : ℕ) =
        12960 * 8000 ^ (4 : ℕ) * N ^ (66 : ℕ) + 3 * N ^ (66 : ℕ) by ring]
    rcases le_total η cap with h | h
    · rw [min_eq_left h]; linarith [inv_pos.mpr hcap]
    · rw [min_eq_right h]; linarith [inv_pos.mpr hη]
  have hshadow : shadowBoundD n d η ≤
      (58888678 * inverseCutoffCoeff ^ (6 : ℕ)) * N ^ (400 : ℕ) := by
    change 58888678 * N * D ^ (3 : ℕ) / (min η cap) ^ (6 : ℕ) ≤ _
    rw [div_eq_mul_inv, ← inv_pow]
    calc
      _ ≤ 58888678 * N * N ^ (3 : ℕ) * (inverseCutoffCoeff * N ^ (66 : ℕ)) ^ (6 : ℕ) := by
        have hp := pow_le_pow_left₀ (inv_nonneg.mpr (le_min hη.le hcap.le)) hmin 6
        have hd3 : D ^ (3 : ℕ) ≤ N ^ (3 : ℕ) := by gcongr
        gcongr
      _ = _ := by ring
  let x := D * N / σ
  have hx : 1 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hσ, one_mul]
    have : (1 : ℝ) ≤ D * N := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    exact hσ1.trans this
  have hlog0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hlogb : Real.logb 2 x ≤ 16000 * N ^ (12 : ℕ) := by
    have hlog2 := Real.log_two_gt_d9
    calc
      _ ≤ 2 * x := by
        rw [Real.logb, div_le_iff₀ (show 0 < Real.log 2 by linarith)]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
        have h2 : x ≤ (2 * Real.log 2) * x := le_mul_of_one_le_left (by linarith) (by linarith)
        linarith only [h1, h2, show (2 * Real.log 2) * x = (2 * x) * Real.log 2 by ring]
      _ = 2 * (D * N * σ⁻¹)  := by dsimp [x]; rw [div_eq_mul_inv]
      _ ≤ 2 * (N * N * (8000 * N ^ (10 : ℕ))) := by gcongr
      _ = _ := by ring
  have hpref : 326 * N * D * L * Real.logb 2 x ≤ (326 * 16000) * N ^ (15 : ℕ) := by
    calc
      _ ≤ 326 * N * N * N * (16000 * N ^ (12 : ℕ)) := by gcongr
      _ = _ := by ring
  rw [phaseOneBound, min_eq_right hσ1, min_eq_right hσ4]
  change 326 * N * D * L * Real.logb 2 x * shadowBoundD n d η ≤ _
  have hs0 : 0 ≤ shadowBoundD n d η := by unfold shadowBoundD; positivity
  calc
    _ ≤ ((326 * 16000) * N ^ (15 : ℕ)) *
        ((58888678 * inverseCutoffCoeff ^ (6 : ℕ)) * N ^ (400 : ℕ)) := by
      apply mul_le_mul hpref hshadow hs0
      positivity
    _ = _ := by unfold boundCoeff; ring

end FirstPhaseCounterexample

namespace FirstPhaseCounterexample
open SmoothedSimplex.TwoPhase MeasureTheory

private theorem normalization {v : ℝ} (hv : 0 < v) :
    1 / 2 < (2 : ℝ) ^ (-⌈Real.logb 2 v⌉ : ℤ) * v ∧
      (2 : ℝ) ^ (-⌈Real.logb 2 v⌉ : ℤ) * v ≤ 1 := by
  let t := Real.logb 2 v
  have hvt : (2 : ℝ) ^ t = v := Real.rpow_logb (by norm_num) (by norm_num) hv
  have hscale : (2 : ℝ) ^ (-⌈t⌉ : ℤ) * v = (2 : ℝ) ^ (t - (⌈t⌉ : ℝ)) := by
    rw [← hvt, ← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  change 1 / 2 < (2 : ℝ) ^ (-⌈t⌉ : ℤ) * v ∧ (2 : ℝ) ^ (-⌈t⌉ : ℤ) * v ≤ 1
  rw [hscale]
  constructor
  · have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -1 < t - (⌈t⌉ : ℝ) by linarith only [Int.ceil_lt_add_one t])
    simpa [Real.rpow_neg_one, one_div] using h
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show t - (⌈t⌉ : ℝ) ≤ 0 by linarith only [Int.le_ceil t])
    simpa only [Real.rpow_zero] using h

private noncomputable def normalizationExponent (m b : ℕ) : ℤ :=
  -⌈Real.logb 2 (maxDataNorm (ctr m b) (fun _ => 0))⌉

private noncomputable def normalizationScale (m b : ℕ) : ℝ := (2 : ℝ) ^ normalizationExponent m b

private noncomputable def centers (m b : ℕ) (i : Fin (m * (b + 1))) : Point (m * b) :=
  normalizationScale m b • ctr m b i

private noncomputable def noise (m b : ℕ) : ℝ := normalizationScale m b * σ' m b

private theorem centers_range (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    1 / 2 < maxDataNorm (centers m b) (fun _ => 0) ∧ maxDataNorm (centers m b) (fun _ => 0) ≤ 1 := by
  have hv : 0 < maxDataNorm (ctr m b) (fun _ => 0) := lt_of_lt_of_le one_pos (mdn_ctr m b hm hb).1
  have hs : 0 ≤ normalizationScale m b := by unfold normalizationScale; positivity
  have h := maxDataNorm_smul hs (ctr m b) (fun _ => 0)
  simp only [mul_zero] at h
  unfold centers
  rw [h]
  exact normalization hv

private theorem noise_range (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    0 < noise m b ∧ noise m b ≤ 1 ∧ (noise m b)⁻¹ ≤ 8000 * ((m * (b + 1) : ℕ) : ℝ) ^ 10 := by
  set d : ℝ := ((m * b : ℕ) : ℝ)
  set n : ℝ := ((m * (b + 1) : ℕ) : ℝ)
  set v := maxDataNorm (ctr m b) (fun _ => 0)
  set s := normalizationScale m b
  have hs : 0 < s := by unfold s normalizationScale; positivity
  obtain ⟨hv1, hvd⟩ := mdn_ctr m b hm hb
  change 1 ≤ v at hv1
  change v ≤ d at hvd
  have ⟨hsv0, hsv1⟩ : 1 / 2 < s * v ∧ s * v ≤ 1 := normalization (by linarith)
  change 1 / 2 < s * v at hsv0
  change s * v ≤ 1 at hsv1
  have hs1 : s ≤ 1 := (le_mul_of_one_le_right hs.le hv1).trans hsv1
  have hsd : s⁻¹ ≤ 2 * d := by
    apply le_of_lt
    rw [inv_lt_comm₀ hs (by positivity)]
    have : 1 / (2 * d) < s := by
      rw [div_lt_iff₀ (show 0 < 2 * d by positivity)]
      have h := mul_le_mul_of_nonneg_left hvd hs.le
      linarith only [hsv0, h, show s * (2 * d) = 2 * (s * d) by ring]
    simpa [one_div] using this
  have hσ : σ' m b = 1 / (4000 * (d + 1) ^ (9 : ℕ)) := by
    unfold σ' θ0 d
    field_simp
    ring
  have hn : d + 1 ≤ n := by
    dsimp [n, d]
    have hnat : m * b + 1 ≤ m * (b + 1) := by rw [Nat.mul_succ]; omega
    exact_mod_cast hnat
  have hσ0 : 0 < σ' m b := by rw [hσ]; positivity
  have hσ1 : σ' m b ≤ 1 := by
    rw [hσ, div_le_iff₀ (by positivity), one_mul]
    have : (1 : ℝ) ≤ (d + 1) ^ (9 : ℕ) := one_le_pow₀ (by dsimp [d]; linarith [show (0 : ℝ) ≤ ((m * b : ℕ) : ℝ) by positivity])
    linarith
  refine ⟨mul_pos hs hσ0, mul_le_one₀ hs1 hσ0.le hσ1, ?_⟩
  calc
    (noise m b)⁻¹ = s⁻¹ * (4000 * (d + 1) ^ (9 : ℕ)) := by
      change (s * σ' m b)⁻¹ = _
      rw [hσ, mul_inv, one_div, inv_inv]
    _ ≤ (2 * n) * (4000 * n ^ (9 : ℕ)) := by
      have hdn : d ≤ n := by linarith
      have hi : s⁻¹ ≤ 2 * n := hsd.trans (by linarith)
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private theorem jointIntegral_lb (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) (z : Point (m * b))
    (hdraw : (1 / 2 : ENNReal) ≤ sampleLaw (m * (b + 1)) (m * b) {draw | goodDraw m b draw})
    (hint : Integrable (fun p => (firstPhaseSteps p.1.1 p.1.2 z p.2.1 p.2.2 : ℝ))
        ((gaussianInput (centers m b) (fun _ => 0) (noise m b)).prod (algorithmLaw (m * (b + 1)) (m * b)))) :
    ((b + 1 : ℝ) ^ m) / 4 ≤
      ∫ p, (firstPhaseSteps p.1.1 p.1.2 z p.2.1 p.2.2 : ℝ)
        ∂((gaussianInput (centers m b) (fun _ => 0) (noise m b)).prod (algorithmLaw (m * (b + 1)) (m * b))) := by
  let n := m * (b + 1)
  let d := m * b
  let k := normalizationExponent m b
  let s := normalizationScale m b
  have hs : 0 < s := by unfold s normalizationScale; positivity
  let μ := gaussianInput (ctr m b) (fun _ => 0) (σ' m b)
  let ν := gaussianInput (centers m b) (fun _ => 0) (noise m b)
  let γ := algorithmLaw n d
  have instμ : IsProbabilityMeasure μ := gi_prob _ _ _
  have instν : IsProbabilityMeasure ν := gi_prob _ _ _
  have instγ : IsFiniteMeasure γ := alg_prob n d (Nat.mul_le_mul_left m (Nat.le_succ b))
  let C₀ : Set (LPData n d) := {p | close m b (θ0 m b) p}
  let C := scaledInputs s⁻¹ ⁻¹' C₀
  let G := {draw | goodDraw m b draw} ×ˢ (Set.univ : Set (Fin n → ℝ))
  have hCm : MeasurableSet C := scaledInputs_measurable _ (measurableSet_close m b _)
  have hGm : MeasurableSet G := (Set.toFinite _).measurableSet.prod MeasurableSet.univ
  have hCeq : ν C = μ C₀ := by
    have hmap : μ.map (scaledInputs s) = ν := by
      dsimp only [μ, ν, noise]
      rw [gaussianInput_smul]
      simp only [mul_zero]
      rfl
    have hpre : scaledInputs s ⁻¹' C = C₀ := by
      ext p
      change scaledInputs s⁻¹ (scaledInputs s p) ∈ C₀ ↔ p ∈ C₀
      rw [scaledInputs_mul, inv_mul_cancel₀ hs.ne', scaledInputs_one]
    rw [← hmap, Measure.map_apply (scaledInputs_measurable _) hCm, hpre]
  have hCprob : (1 / 2 : ℝ) ≤ ν.real C := by
    rw [measureReal_def, hCeq]
    simpa using ENNReal.toReal_mono (measure_ne_top μ C₀) (prob_close m b hm hb)
  have hGprob : (1 / 2 : ℝ) ≤ γ.real G := by
    have instExp := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := (1 : ℝ)) one_pos
    have hg : γ G = sampleLaw n d {draw | goodDraw m b draw} := by
      unfold γ algorithmLaw G
      rw [Measure.prod_prod, measure_univ, mul_one]
    rw [measureReal_def, hg]
    have hne := measure_ne_top γ G
    rw [hg] at hne
    simpa using ENNReal.toReal_mono hne hdraw
  have hprod : (1 / 4 : ℝ) ≤ (ν.prod γ).real (C ×ˢ G) := by
    rw [measureReal_prod_prod]
    nlinarith only [mul_le_mul hCprob hGprob (by norm_num : (0 : ℝ) ≤ 1/2)
      (measureReal_nonneg : 0 ≤ ν.real C)]
  let steps (p : LPData n d × ((Fin (sampleCount n d) → DSet n d) × (Fin n → ℝ))) : ℝ :=
    firstPhaseSteps p.1.1 p.1.2 z p.2.1 p.2.2
  have hlow (p) (hp : p ∈ C ×ˢ G) : ((b + 1 : ℝ) ^ m) ≤ steps p := by
    let q := scaledInputs s⁻¹ p.1
    have hq : close m b (θ0 m b) q := hp.1
    have hgood : goodDraw m b p.2.1 := hp.2.1
    have hg := hgood
    obtain ⟨t, f, hf⟩ := hg
    have hd : 1 ≤ d := Nat.mul_pos hm hb
    obtain ⟨hcard, hbest⟩ := bestSample_spec q.1 p.2.1 hd t
    have hsing := sMin_good m b hm hb q.1 q.2 hq f
    rw [← hf] at hsing
    have hbestpos : 0 < sMin q.1 (bestSample q.1 p.2.1) :=
      lt_of_lt_of_le (by positivity) (hsing.trans hbest)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (bestSample q.1 p.2.1).card by omega)
    have hdatapos : 0 < maxDataNorm q.1 q.2 := by
      calc
        0 < sMin q.1 (bestSample q.1 p.2.1) := hbestpos
        _ ≤ ‖q.1 i‖ := sMin_le_norm _ _ _ hi
        _ ≤ maxDataNorm q.1 q.2 := (mdn_close m b hm hb q.1 q.2 hq).1 i
    have hpq : scaledInputs s q = p.1 := by
      dsimp only [q]
      rw [scaledInputs_mul, mul_inv_cancel₀ hs.ne', scaledInputs_one]
    have hsc := firstPhaseSteps_zpow k q.1 q.2 p.2.1 z p.2.2 hbestpos hdatapos
    change firstPhaseSteps (scaledInputs s q).1 (scaledInputs s q).2 z p.2.1 p.2.2 = _ at hsc
    rw [hpq] at hsc
    unfold steps
    rw [hsc]
    exact_mod_cast firstPhase_lb m b hm hb q.1 q.2 hq p.2.1 hgood z p.2.2
  have hset := setIntegral_ge_of_const_le_real (μ := ν.prod γ) (hCm.prod hGm)
    (measure_ne_top _ _) hlow hint.integrableOn
  have hall := setIntegral_le_integral (s := C ×ˢ G) hint
    (Filter.Eventually.of_forall fun _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ ((b + 1 : ℝ) ^ m) by positivity)
  exact le_trans (by simpa only [div_eq_mul_inv, one_mul] using hmul) (le_trans hset hall)

end FirstPhaseCounterexample

open SmoothedSimplex.TwoPhase MeasureTheory FirstPhaseCounterexample

set_option maxHeartbeats 800000 in
theorem solution : ¬ (∀ {n d : ℕ} (_hd : 3 ≤ d) (_hnd : d < n)
    (c : Fin n → Point d) (b : Fin n → ℝ) (z : Point d)
    (_hcenterLo : 1 / 2 < maxDataNorm c b)
    (_hcenterHi : maxDataNorm c b ≤ 1)
    (σ : ℝ) (_hσ : 0 < σ),
    MeasureTheory.Integrable (fun p =>
      (firstPhaseSteps p.1.1 p.1.2 z p.2.1 p.2.2 : ℝ))
      ((gaussianInput c b σ).prod (algorithmLaw n d)) ∧
    (∫ p, (firstPhaseSteps p.1.1 p.1.2 z p.2.1 p.2.2 : ℝ)
      ∂((gaussianInput c b σ).prod (algorithmLaw n d))) ≤
      326 * (n : ℝ) * d * Real.log n *
      Real.logb 2 ((d : ℝ) * n / min 1 σ) *
      shadowBoundD n d (min 1 (σ^4) /
        (12960 * (d : ℝ) ^ (8.5 : ℝ) * (n : ℝ)^14 *
          (Real.log n) ^ (2.5 : ℝ)))) := by
  intro h
  let m : ℕ := 416
  have hm : 1 ≤ m := by decide
  obtain ⟨B, hB⟩ := prob_goodDraw m hm
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (4 * boundCoeff * (m : ℝ) ^ (415 : ℕ))
  let b := max (max B 3) b₀
  have hBb : B ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb3 : 3 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb : 1 ≤ b := by omega
  have hle : b₀ ≤ b := le_max_right _ _
  have hd3 : 3 ≤ m * b := hb3.trans (Nat.le_mul_of_pos_left b hm)
  have hnd : m * b < m * (b + 1) := by rw [Nat.mul_succ]; omega
  obtain ⟨hc0, hc1⟩ := centers_range m b hm hb
  obtain ⟨hσ0, hσ1, hσinv⟩ := noise_range m b hm hb
  obtain ⟨hint, hupper⟩ := h hd3 hnd (centers m b) (fun _ => 0) 0 hc0 hc1 (noise m b) hσ0
  have hpoly := phaseOneBound_le hd3 hnd hσ0 hσ1 hσinv
  have hlower := jointIntegral_lb m b hm hb 0 (hB b hBb) hint
  change _ ≤ phaseOneBound _ _ _ at hupper
  have hcontr : boundCoeff * ((m * (b + 1) : ℕ) : ℝ) ^ 415 < ((b + 1 : ℝ) ^ m) / 4 := by
    set t : ℝ := (b : ℝ) + 1
    have ht : 0 < t := by positivity
    have hbc : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    have hlarge : boundCoeff * (m : ℝ) ^ (415 : ℕ) < t / 4 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ), ← mul_assoc]
      exact hb₀.trans_le (hbc.trans (le_add_of_nonneg_right zero_le_one))
    calc
      _ = boundCoeff * (m : ℝ) ^ (415 : ℕ) * t ^ (415 : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        change boundCoeff * ((m : ℝ) * t) ^ (415 : ℕ) = _
        rw [mul_pow, ← mul_assoc]
      _ < t / 4 * t ^ (415 : ℕ) := mul_lt_mul_of_pos_right hlarge (pow_pos ht _)
      _ = _ := by
        change t / 4 * t ^ (415 : ℕ) = t ^ (415 + 1 : ℕ) / 4
        rw [pow_succ t 415, mul_comm (t / 4), ← mul_div_assoc]
  exact hcontr.not_ge (hlower.trans (hupper.trans hpoly))
