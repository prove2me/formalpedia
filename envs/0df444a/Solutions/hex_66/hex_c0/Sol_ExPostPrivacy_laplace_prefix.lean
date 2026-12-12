-- Prove2me | solution 1 for ExPostPrivacy.laplace_prefix
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:57.970988+00:00
-- url     : https://prove2.me/submissions/f190cc8d-db3c-427c-8f24-0c8995fc7208
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4b.hex_2f.Thm_ExPostPrivacy_lemma_A_1
import Theorems.hex_6b.hex_a1.Thm_ExPostPrivacy_cap
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem mc {d : ℕ} (n : ℕ) : Measurable (clip (Y := Vec d) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n))

private theorem tag_rn {d : ℕ} (n : ℕ) (P Q : Measure (Trace d))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ w ∂P, (Q.map (fun w => (n, clip n w))).rnDeriv
      (P.map (fun w => (n, clip n w))) (n, clip n w) =
      (Q.map (clip n)).rnDeriv (P.map (clip n)) (clip n w) := by
  have ht : MeasurableEmbedding (Prod.mk n : Trace d → Report d) :=
    measurableEmbedding_prodMk_left n
  have h := ht.rnDeriv_map (Q.map (clip n)) (P.map (clip n))
  rw [Measure.map_map ht.measurable (mc n), Measure.map_map ht.measurable (mc n)] at h
  exact ae_of_ae_map (mc n).aemeasurable h

private theorem inverse_bound {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) (hp : P ≪ Q)
    (h : ∀ᵐ y ∂P, logRatio P Q y ≤ ε) :
    ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-ε)) ≤ Q.rnDeriv P y := by
  filter_upwards [h, Measure.inv_rnDeriv hp, Measure.rnDeriv_pos hp,
    hp.ae_le (Measure.rnDeriv_lt_top P Q)] with y hy hr h1 h2
  rw [← hr, Pi.inv_apply, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ENNReal.inv_le_inv]
  have h := Real.exp_le_exp.mpr hy
  unfold logRatio at h
  rw [Real.exp_log (ENNReal.toReal_pos h1.ne' h2.ne)] at h
  simpa [ENNReal.ofReal_toReal h2.ne] using ENNReal.ofReal_le_ofReal h


theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D : ℝ) (hD : 0 < D) (hf : ∀ x x', adj x x' → ∑ i, |f x i - f x' i| ≤ D)
    (g : Schedule) (μ : Measure (Trace d)) (hm : LaplacePath g μ) :
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => D / g.t n) 0 ∧
    ∀ n, ContinualCounting.IsApproxDP adj
      (prefixLaw (fun x => shifted μ (f x)) n) (D / g.t n) 0 := by
  have hi : LaplaceMarginals g μ := by
    refine ⟨hm.1, fun n => ⟨(hm.2 n).1, ?_⟩⟩
    have he : parts (d := d) n (Fin.last n) = (fun w => w n) := by funext w; simp [parts]
    simpa [he] using (hm.2 n).2 (Fin.last n)
  let M := fun x => shifted μ (f x)
  have hμ := hm.1
  have hM (x : X) : IsProbabilityMeasure (M x) :=
    Measure.isProbabilityMeasure_map (show Measurable (fun w : Trace d => fun i => f x + w i)
      from measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))).aemeasurable
  have hnn (n : ℕ) := (div_pos hD (g.pos n)).le
  have hb (x x' : X) (hx : adj x x') (n : ℕ) :
      ∀ᵐ w ∂M x, ¬ fails (prefixLaw M n x) (prefixLaw M n x') (fun _ => D / g.t n) (clip n w) := by
    let s : Stop d := ⟨fun _ => n, measurable_const, fun _ _ _ _ => Iff.rfl⟩
    have hs : Measurable s.observe := measurable_const.prodMk (mc n)
    have hl := lemma_A_1 g μ hi s (f x) (f x') D (hf x x' hx)
    have h : ∀ᵐ y ∂(M x).map s.observe, logRatio ((M x).map s.observe)
        ((M x').map s.observe) y ≤ D/g.t y.1 := hl.2.mono (fun _ hy => hy.2)
    have h' : ∀ᵐ y ∂(M x).map s.observe, logRatio ((M x).map s.observe)
        ((M x').map s.observe) y ≤ D/g.t n := by
      have ht : ∀ᵐ y ∂(M x).map s.observe, y.1 = n :=
        (ae_map_iff hs.aemeasurable (measurable_fst (measurableSet_singleton n))).mpr
          (ae_of_all _ (fun _ => rfl))
      filter_upwards [h,ht] with y hy hy' using hy' ▸ hy
    have hlim := inverse_bound ((M x).map s.observe) ((M x').map s.observe) _
      hl.1.1 h'
    filter_upwards [ae_of_ae_map hs.aemeasurable hlim, tag_rn n (M x) (M x')]
      with w hw ht
    exact not_lt_of_ge (hw.trans_eq ht)
  constructor
  · refine ⟨hM,hnn,le_rfl,?_⟩
    intro x x' hx
    rw [ENNReal.ofReal_zero]
    apply le_of_eq
    simpa only [ae_iff, not_forall_not, Set.ofPred_exists] using ae_all_iff.mpr (hb x x' hx)
  · intro n
    apply cap adj (prefixLaw M n) (fun _ => D / g.t n) 0 _ _ (fun _ => le_rfl)
    refine ⟨fun x => Measure.isProbabilityMeasure_map (mc n).aemeasurable, measurable_const,
      fun _ => hnn n, le_rfl, ?_⟩
    intro x x' hx
    rw [ENNReal.ofReal_zero]
    unfold prefixLaw fails
    rw [Measure.map_apply (mc n) (by exact measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)]
    exact le_of_eq (by simpa only [ae_iff, not_not, Set.preimage_setOf_eq, fails, prefixLaw] using hb x x' hx n)
