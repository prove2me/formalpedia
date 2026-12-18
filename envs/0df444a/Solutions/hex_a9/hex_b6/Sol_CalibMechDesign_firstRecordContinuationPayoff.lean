-- Prove2me | solution 1 for CalibMechDesign.firstRecordContinuationPayoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:06:55.754505+00:00
-- url     : https://prove2.me/submissions/8012438a-2264-402d-9a3d-0a7c52715c1f

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]

open Filter Topology

theorem solution {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (ψ : DynMech S M A) (hψ : ψ.IsMarkov) (σ : AgentStrategy Θ M A) (hσ : σ.IsValid)
    (ρ' : Rec Θ M A → Measure S) (hρ : ∀ r, IsProbabilityMeasure (ρ' r))
    (φ : Rec Θ M A → DynMech S M A) (hφ : ∀ r, (φ r).IsMarkov)
    (σ' : Rec Θ M A → AgentStrategy Θ M A) (hs : ∀ r, (σ' r).IsValid)
    (c : Rec Θ M A → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hpoint : ∀ (r : Rec Θ M A) (t : ℕ) (s : S) (h : Fin t → Rec Θ M A),
      playLaw ρ f a0 ψ σ (t+1) {(s,Fin.cons r h)} = ENNReal.ofReal (c r) * playLaw (ρ' r) f a0 (φ r) (σ' r) t {(s,h)})
    (u : A → Θ → S → ℝ) :
    Tendsto (fun T => avgPayoff ρ f a0 u ψ σ (T+1) - ∑ r, c r * avgPayoff (ρ' r) f a0 u (φ r) (σ' r) T) atTop (𝓝 0) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 ψ σ
  let Q r := playLaw (ρ' r) f a0 (φ r) (σ' r)
  have hP t : IsProbabilityMeasure (P t) := playProb _ _ hf _ _ hψ _ hσ t
  have hQ r t : IsProbabilityMeasure (Q r t) := playProb _ _ hf _ _ (hφ r) _ (hs r) t
  let V (n : ℕ) (x : S × (Fin n → Rec Θ M A)) := (1 / (n:ℝ)) * ∑ i, u (x.2 i).2.2 (x.2 i).1 x.1
  let tail (t : ℕ) (x : S × (Fin (t+1) → Rec Θ M A)) := (x.1,Fin.tail x.2)
  have hem (t) : (∫ x, V t (tail t x) ∂P (t+1)) = ∑ r, c r * avgPayoff (ρ' r) f a0 u (φ r) (σ' r) t := by
    change _ = ∑ r, c r * ∫ x, V t x ∂Q r t
    rw [integral_fintype Integrable.of_finite,Fintype.sum_prod_type]
    have hint (r) := integral_fintype (Integrable.of_finite (μ := Q r t) (f := V t))
    simp_rw [hint]
    have part (s : S) : ∑ h : Fin (t+1) → Rec Θ M A, (P (t+1)).real {(s,h)} • V t (tail t (s,h)) =
        ∑ r, ∑ h : Fin t → Rec Θ M A, c r * ((Q r t).real {(s,h)} * V t (s,h)) := by
      rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Rec Θ M A)).sum_comp,Fintype.sum_prod_type]
      apply sum_congr rfl; intro r _; apply sum_congr rfl; intro h _
      change (P (t+1) {(s,Fin.cons r h)}).toReal * V t (s,Fin.tail (α := fun _ : Fin (t+1) => Rec Θ M A) (Fin.cons r h)) = _
      rw [show P (t+1) {(s,Fin.cons r h)} = _ from hpoint r t s h]
      simp [measureReal_def,Q,ENNReal.toReal_ofReal (hc r),mul_assoc]
    simp_rw [part]; rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [Fintype.sum_prod_type]; simp [mul_sum,smul_eq_mul]
  obtain ⟨C,hC⟩ := (Set.finite_range (fun y : A × Θ × S => |u y.1 y.2.1 y.2.2|)).bddAbove
  have hval a θ s : |u a θ s| ≤ C := hC ⟨(a,θ,s),rfl⟩
  have hdiff (T : ℕ) (hT : 0 < T) (x : S × (Fin (T+1) → Rec Θ M A)) :
      |V (T+1) x - V T (tail T x)| ≤ (2*C) / (T+1:ℝ) := by
    let B := V T (tail T x)
    have hscalar : |B| ≤ C := by
      dsimp [B,V]; rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / (T:ℝ))]
      calc
        _ ≤ 1 / (T:ℝ) * ∑ _ : Fin T, C := mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hval ..)) (by positivity)
        _ = _ := by simp [hT.ne']
    have heq : V (T+1) x - B = (u (x.2 0).2.2 (x.2 0).1 x.1 - B) / (T+1:ℝ) := by
      simp only [V,B,tail,Fin.sum_univ_succ,Nat.cast_succ,Fin.tail]; field_simp; ring
    rw [show V T (tail T x) = B from rfl,heq,abs_div,abs_of_pos (by positivity : (0:ℝ) < T+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [abs_sub (u (x.2 0).2.2 (x.2 0).1 x.1) B,hval (x.2 0).2.2 (x.2 0).1 x.1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hhigh : ∀ᶠ T : ℕ in atTop, 0 < T := eventually_gt_atTop 0
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun T : ℕ => (2*C) / (T+1:ℝ))
  · filter_upwards [hhigh] with t ht
    rw [← hem]
    change |(∫ x, V (t+1) x ∂P (t+1)) - ∫ x, V t (tail t x) ∂P (t+1)| ≤ _
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    calc
      _ ≤ ∫ x, |V (t+1) x - V t (tail t x)| ∂P (t+1) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P (t+1)) (fun x => V (t+1) x - V t (tail t x))
      _ ≤ _ := by simpa using integral_mono (μ := P (t+1)) Integrable.of_finite (integrable_const _) (hdiff t ht)
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
