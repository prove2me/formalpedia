-- Prove2me | solution 1 for IntegerSumAmplification.Main.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:55:04.495273+00:00
-- url     : https://prove2.me/submissions/47656a29-6200-44b9-994f-1991aed92774

import Definitions.hex_66.hex_9e.Def_IntegerSumAmplification_Main_CoordinateProjections
open MeasureTheory ProbabilityTheory
open IntegerSumAmplification.Main Finset Filter
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace Projection
set_option maxHeartbeats 1000000
variable {W : Type*} [MeasurableSpace W] (D : Measure W) [IsProbabilityMeasure D] {k : ℕ}
instance pp (k : ℕ) : IsProbabilityMeasure (productLaw D k) := by unfold productLaw;infer_instance
def overwrite (i : Fin k) (x : W × (Fin k → W)) := Function.update x.2 i x.1

lemma preserve (i : Fin k) :
    MeasurePreserving (overwrite (W:=W) i) (D.prod (productLaw D k)) (productLaw D k) := by
  have hm : Measurable (overwrite (W:=W) i) := measurable_update'.comp measurable_swap
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  have e : (overwrite i) ⁻¹' (Set.univ.pi s) =
      (s i) ×ˢ ((↑(univ.erase i) : Set (Fin k)).pi s) := by
    ext ⟨w,z⟩
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod,overwrite,
      mem_coe,mem_erase,mem_univ,and_true]
    constructor
    · intro h
      refine ⟨by simpa using h i,fun j hj => ?_⟩
      simpa [Function.update_of_ne hj] using h j
    rintro ⟨h,u⟩ j
    by_cases hj : j = i
    · subst j; simpa using h
    simpa [Function.update_of_ne hj] using u j hj
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),e,Measure.prod_prod,productLaw,
    Measure.pi_pi_finset,mul_prod_erase _ (fun j => D (s j)) (mem_univ i)]

variable {D} {F : (Fin k → W) → ℝ} (hF : MemLp F 2 (productLaw D k))
include hF
lemma square (i : Fin k) : MemLp (coordinateProjection D F i) 2 D := by
  have h := hF.comp_measurePreserving (preserve D i)
  have a := h.integrable (by norm_num)
  have b := h.integrable_sq
  have hm : Integrable (coordinateProjection D F i) D := a.integral_prod_left
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply b.integral_prod_left.mono' (hm.aestronglyMeasurable.pow 2)
  filter_upwards [a.prod_right_ae,b.prod_right_ae] with w ha hb
  let g := fun z => F (Function.update z i w)
  have g2 : MemLp g 2 (productLaw D k) :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr hb
  have e := variance_nonneg g (productLaw D k)
  rw [variance_eq_sub g2] at e
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp e

lemma expect (i : Fin k) :
    (∫ w,coordinateProjection D F i w ∂D) = ∫ z,F z ∂productLaw D k := by
  have p := preserve D i
  have h := (hF.comp_measurePreserving p).integrable (by norm_num)
  have e := integral_map p.measurable.aemeasurable (f:=F) (by rw [p.map_eq]; exact hF.1)
  rw [p.map_eq,integral_prod (fun x => F (overwrite i x)) h] at e
  exact e.symm

lemma inner (i : Fin k) {g : W → ℝ} (hg : MemLp g 2 D) :
    (∫ z, F z * g (z i) ∂productLaw D k) = ∫ w, coordinateProjection D F i w * g w ∂D := by
  have p := preserve D i
  have h : Integrable (fun z => F z * g (z i)) (productLaw D k) :=
    hF.integrable_mul (hg.comp_measurePreserving (measurePreserving_eval (fun _ => D) i))
  have e := integral_map p.measurable.aemeasurable (f:=fun z => F z * g (z i))
    (by rw [p.map_eq]; exact h.1)
  rw [p.map_eq,integral_prod (fun x => F (overwrite i x) * g (overwrite i x i)) (p.integrable_comp_of_integrable h)] at e
  simpa [overwrite,integral_mul_const,coordinateProjection] using e

lemma result (I : Finset (Fin k)) (hI : I.Nonempty) :
    (∫ w, averagedProjection D F I w ∂D) = (∫ z, F z ∂productLaw D k) ∧
    variance (averagedProjection D F I) D ≤ variance F (productLaw D k) / I.card := by
  let b := averagedProjection D F I
  let P := productLaw D k
  have hc : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have i2 := fun i => square hF i
  have b2 : MemLp b 2 D := by
    have a := (memLp_finsetSum I (fun i _ => i2 i)).const_mul ((I.card:ℝ)⁻¹)
    unfold b averagedProjection
    simp only [div_eq_inv_mul]
    exact a
  have mean : (∫ w,b w ∂D) = (∫ z,F z ∂P) := by
    unfold b averagedProjection
    rw [integral_div,integral_finsetSum _ (fun i _ => (i2 i).integrable (by norm_num))]
    simp_rw [expect hF]
    rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne']
  refine ⟨mean,?_⟩
  let X := fun (i : Fin k) (z : Fin k → W) => b (z i)
  have m (i : Fin k) : MeasurePreserving (Function.eval i) P D :=
    measurePreserving_eval (fun _ => D) i
  have x2 (i) : MemLp (X i) 2 P := b2.comp_measurePreserving (m i)
  let Y := fun z => ∑ i ∈ I, X i z
  have y2 : MemLp Y 2 P := memLp_finsetSum I (fun i _ => x2 i)
  have yv : variance Y P = I.card * variance b D := by
    have yi : Set.Pairwise (↑I : Set (Fin k)) (fun i j => IndepFun (X i) (X j) P) := by
      intro i _ j _ hij
      exact (iIndepFun_pi (μ:=fun _ : Fin k => D) (X:=fun _ => b)
        (fun _ => b2.aemeasurable)).indepFun hij
    have vi (i) : variance (X i) P = variance b D := by
      change variance (b ∘ Function.eval i) P = _
      rw [← variance_map (by rw [(m i).map_eq]; exact b2.aemeasurable) (m i).measurable.aemeasurable,
        (m i).map_eq]
    rw [show Y = ∑ i ∈ I, X i by funext z; simp [Y]]
    simpa only [vi,sum_const,nsmul_eq_mul] using
      (IndepFun.variance_sum (X:=X) (s:=I) (fun i _ => x2 i) yi)
  have ym : (∫ z,Y z ∂P) = I.card * ∫ w,b w ∂D := by
    have mi (i) : (∫ z,X i z ∂P) = ∫ w,b w ∂D := integral_comp_eval
      (μ:=fun _ : Fin k => D) (i:=i) (f:=b) b2.1
    unfold Y
    rw [integral_finsetSum _ (fun i _ => (x2 i).integrable (by norm_num))]
    simp [mi]
  have cross : (∫ z, F z * Y z ∂P) = I.card * ∫ w, b w ^ 2 ∂D := by
    unfold Y X
    simp only [mul_sum]
    rw [integral_finsetSum I (f:=fun i z => F z * b (z i)) (fun i _ => hF.integrable_mul (x2 i))]
    simp_rw [fun i => inner hF i b2]
    rw [← integral_finsetSum I (f:=fun i w => coordinateProjection D F i w * b w) (fun i _ => (i2 i).integrable_mul b2),← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    simp only
    rw [← sum_mul]
    have bw : ∑ i ∈ I, coordinateProjection D F i w = I.card * b w := by
      unfold b averagedProjection
      rw [mul_div_cancel₀ _ hc.ne']
    rw [bw,sq,mul_assoc]
  have cy : cov[F,Y;P] = I.card * variance b D := by
    rw [covariance_eq_sub hF y2,variance_eq_sub b2,ym]
    simp only [Pi.mul_apply,Pi.pow_apply]
    unfold P at cross mean
    rw [cross,← mean]
    ring
  have z := variance_nonneg (F-Y) P
  rw [variance_sub hF y2,cy,yv] at z
  change variance b D ≤ variance F P / I.card
  rw [le_div_iff₀ hc]
  linarith

end Projection
open Projection

theorem solution {W : Type*} [MeasurableSpace W] (D : Measure W)
    [IsProbabilityMeasure D] (k : ℕ) (F : (Fin k → W) → ℝ)
    (hF : MemLp F 2 (productLaw D k)) (I : Finset (Fin k)) (hI : I.Nonempty) :
    (∫ w, averagedProjection D F I w ∂D) = (∫ z, F z ∂productLaw D k) ∧
    variance (averagedProjection D F I) D ≤ variance F (productLaw D k) / I.card ∧
    ((∀ z, 0 ≤ F z ∧ F z ≤ 1) →
      variance (averagedProjection D F I) D ≤ 1 / (4 * (I.card : ℝ))) := by
  obtain ⟨e,v⟩ := Projection.result hF I hI
  refine ⟨e,v,fun hb => v.trans ?_⟩
  have h := variance_le_sq_of_bounded (a:=0) (b:=1) (ae_of_all _ hb) hF.aemeasurable
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

end
