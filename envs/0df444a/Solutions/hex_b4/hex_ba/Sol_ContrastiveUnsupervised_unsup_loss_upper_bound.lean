-- Prove2me | solution 1 for ContrastiveUnsupervised.unsup_loss_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:00:42.034803+00:00
-- url     : https://prove2.me/submissions/cc56b28f-f52f-468e-9f58-97014aae61a3

import Mathlib
import Definitions.hex_1a.hex_43.Def_ContrastiveUnsupervised_Basic

section
open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

private theorem aetherMeanClassifier {X : Type*} [MeasurableSpace X] {C : Type*}
    [Countable C] {d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ)
    (hτ : collisionProb ρ < 1) (hinge : Bool) (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
    avgMeanSupLoss (stdLoss hinge) D ρ 1 f ≤
      (unsupLoss hinge D ρ 1 f - collisionProb ρ) / (1 - collisionProb ρ) := by
  classical
  letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
  let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 => X)).symm
  have hpi (μ : Measure X) [SigmaFinite μ] :
      Measure.pi (fun _ : Fin 1 => μ) = μ.map e :=
    ((measurePreserving_piUnique (fun _ : Fin 1 => μ)).symm _).map_eq.symm
  letI : SFinite (negMeasure D ρ) := by unfold negMeasure; infer_instance
  have hneg : Measure.pi (fun _ : Fin 1 => negMeasure D ρ) =
      Measure.sum (fun c => ENNReal.ofReal (ρ c) • Measure.pi (fun _ : Fin 1 => D c)) := by
    have hmap := ((measurePreserving_piUnique (fun _ : Fin 1 => negMeasure D ρ)).symm _).map_eq.symm
    change Measure.pi _ = _ at hmap
    rw [hmap]
    unfold negMeasure
    rw [Measure.map_sum (MeasurableEquiv.measurable _).aemeasurable]
    simp_rw [Measure.map_smul, hpi]
    rfl
  have hmixture : tupleMeasure D ρ 1 = Measure.sum (fun p : C × C =>
      ENNReal.ofReal (ρ p.1) • ENNReal.ofReal (ρ p.2) •
        classTupleMeasure D 1 p.1 (fun _ => p.2)) := by
    unfold tupleMeasure simMeasure
    rw [hneg, Measure.prod_sum]
    simp_rw [Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable,
      Measure.map_smul, Measure.prodAssoc_prod]
    rfl
  have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
    simp
  letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
    simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
  letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
    simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
  letI : IsProbabilityMeasure (tupleMeasure D ρ 1) := by
    unfold tupleMeasure
    exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
  let φ : ℝ → ℝ := fun r => if hinge then max 0 (1 + -r) else Real.logb 2 (1 + Real.exp (-r))
  have hφ : Continuous φ := by
    cases hinge <;> simp [φ, Real.logb] <;> fun_prop (disch := intro x; positivity)
  let q := fun z : X × X × (Fin 1 → X) => contrastScores f z 0
  have hq : Measurable q := by
    have hm := hf.1
    dsimp [q, contrastScores]
    fun_prop
  have hloss (z : X × X × (Fin 1 → X)) :
      stdLoss hinge Finset.univ (contrastScores f z) = φ (q z) := by
    cases hinge <;> simp [stdLoss, hingeLoss, logisticLoss, Finset.univ_unique, φ, q]
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := -(2*R^2)) (b := 2*R^2)).exists_bound_of_continuousOn hφ.continuousOn
  have hi : Integrable (fun z => stdLoss hinge Finset.univ (contrastScores f z)) (tupleMeasure D ρ 1) := by
    simp_rw [hloss]
    apply Integrable.of_bound ((hφ.measurable.comp hq).aestronglyMeasurable) B
    apply ae_of_all
    intro z
    apply hB
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 z.1)
      ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))
  have hU : unsupLoss hinge D ρ 1 f = ∑' p : C × C,
      ρ p.1 * (ρ p.2 * condUnsupLoss hinge D 1 f p.1 (fun _ => p.2) Finset.univ) := by
    rw [hmixture] at hi
    unfold unsupLoss
    rw [hmixture, integral_sum_measure hi]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hDρ.2.1 _), smul_eq_mul, condUnsupLoss]
  apply (le_div_iff₀ (sub_pos.mpr hτ)).2
  have hsoft : ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (1 + Real.exp (-x))) := by
    have hd (x : ℝ) : HasDerivAt (fun r : ℝ => Real.log (1 + Real.exp (-r)))
        (-Real.exp (-x) / (1 + Real.exp (-x))) x := by
      have h := (((hasDerivAt_id x).neg.exp).const_add 1).log (by positivity)
      convert h using 1 <;> simp <;> ring
    apply Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt)
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hconv : ConvexOn ℝ Set.univ φ := by
    cases hinge
    · simpa [φ, Real.logb, div_eq_inv_mul] using hsoft.smul
        (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [φ, if_true, smul_eq_mul]
      apply max_le
      · positivity
      · have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (1 + -x)) ha)
              (mul_le_mul_of_nonneg_left (le_max_right 0 (1 + -y)) hb)
        linarith
  let m := fun a b => ∫ x, φ (inner ℝ (f x) (classMean D f a - classMean D f b)) ∂D a
  have hscore (v w u : Rep d) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hu : ‖u‖ ≤ R) :
      inner ℝ v (w-u) ∈ Set.Icc (-(2*R^2)) (2*R^2) := by
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv
      ((norm_sub_le _ _).trans (add_le_add hw hu)) (norm_nonneg _)
      ((norm_nonneg _).trans hv)).trans_eq (by ring))
  have hmean (a : C) : ‖classMean D f a‖ ≤ R := by
    simpa [classMean] using norm_integral_le_of_norm_le_const (ae_of_all (D a) hf.2)
  have hm_int (a b : C) : Integrable (fun x => φ (inner ℝ (f x)
      (classMean D f a - classMean D f b))) (D a) := by
    have hmeas := hf.1
    apply Integrable.of_bound (hφ.measurable.comp (by fun_prop)).aestronglyMeasurable B
    exact ae_of_all _ fun x => hB _ (hscore _ _ _ (hf.2 x) (hmean a) (hmean b))
  have hcond (a b : C) : m a b ≤ condUnsupLoss hinge D 1 f a (fun _ => b) Finset.univ := by
    let ν := Measure.pi fun _ : Fin 1 => D b
    let μ := (D a).prod ν
    have hmeas := hf.1
    have hint : Integrable (fun z => φ (q z)) ((D a).prod μ) :=
      Integrable.of_bound (hφ.measurable.comp hq).aestronglyMeasurable B
        (ae_of_all _ fun z => hB _ (hscore _ _ _ (hf.2 _) (hf.2 _) (hf.2 _)))
    unfold condUnsupLoss
    simp_rw [hloss]
    change m a b ≤ ∫ z, φ (q z) ∂(D a).prod μ
    rw [integral_prod _ hint]
    apply integral_mono (hm_int a b) hint.integral_prod_left
    intro x
    let g := fun z : X × (Fin 1 → X) => q (x,z)
    have h1 : Integrable (fun z : X × (Fin 1 → X) => f z.1) μ :=
      Integrable.of_bound (hf.1.comp measurable_fst).aestronglyMeasurable R (ae_of_all _ fun _ => hf.2 _)
    have h2 : Integrable (fun z : X × (Fin 1 → X) => f (z.2 0)) μ :=
      Integrable.of_bound (hf.1.comp ((measurable_pi_apply 0).comp measurable_snd)).aestronglyMeasurable R
        (ae_of_all _ fun _ => hf.2 _)
    have hg : Integrable g μ := (h1.sub h2).const_inner (f x)
    have hv : ∫ z, f (z 0) ∂ν = classMean D f b := by
      unfold ν
      rw [hpi, integral_map_equiv]
      rfl
    have he : ∫ z, g z ∂μ = inner ℝ (f x) (classMean D f a - classMean D f b) := by
      change (∫ z, inner ℝ (f x) (f z.1 - f (z.2 0)) ∂μ) = _
      have hsub : Integrable (fun z : X × (Fin 1 → X) => f z.1 - f (z.2 0)) μ := h1.sub h2
      rw [integral_inner (𝕜 := ℝ) hsub (f x), integral_sub h1 h2]
      simp [μ, integral_fun_fst, integral_fun_snd (fun z : Fin 1 → X => f (z 0)), hv, classMean]
    have hgi : Integrable (φ ∘ g) μ := by
      apply Integrable.of_bound (hφ.comp_aestronglyMeasurable hg.aestronglyMeasurable) B
      exact ae_of_all _ fun z => hB _ (hscore _ _ _ (hf.2 x) (hf.2 _) (hf.2 _))
    simpa only [he] using hconv.map_integral_le hφ.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hg hgi
  let w := fun p : C × C => ρ p.1 * ρ p.2
  have hw : Summable w := hDρ.2.2.summable.mul_of_nonneg hDρ.2.2.summable hDρ.2.1 hDρ.2.1
  have hw0 (p) : 0 ≤ w p := mul_nonneg (hDρ.2.1 _) (hDρ.2.1 _)
  have hw1 : ∑' p, w p = 1 := by
    simpa [hDρ.2.2.tsum_eq] using (hDρ.2.2.summable.tsum_mul_tsum hDρ.2.2.summable hw).symm
  let diag := fun p : C × C => if p.1 = p.2 then w p else 0
  have hd : Summable diag := Summable.of_nonneg_of_le (fun p => by simp [diag]; split <;> simp [hw0])
    (fun p => by dsimp [diag]; split <;> simp [hw0]) hw
  have hdτ : ∑' p, diag p = collisionProb ρ := by
    rw [hd.tsum_prod]
    unfold collisionProb
    apply tsum_congr
    intro a
    simpa [diag, w, pow_two] using (tsum_eq_single a (f := fun b : C => diag (a,b))
      (fun b hb => by simp [diag, Ne.symm hb]))
  let t := fun p : C × C => w p * m p.1 p.2
  have ht : Summable t := by
    apply Summable.of_norm_bounded (hw.mul_right B)
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 p)]
    apply mul_le_mul_of_nonneg_left _ (hw0 p)
    simpa [m, ← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (ae_of_all (D p.1) fun x => hB _ (hscore _ _ _ (hf.2 x) (hmean p.1) (hmean p.2)))
  have htU : ∑' p, t p ≤ unsupLoss hinge D ρ 1 f := by
    rw [hU]
    apply ht.tsum_le_tsum
    · intro p
      simpa [t,w,mul_assoc] using mul_le_mul_of_nonneg_left (hcond p.1 p.2) (hw0 p)
    · apply Summable.of_norm_bounded (hw.mul_right B)
      intro p
      simp only [← mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hDρ.2.1 _)]
      apply mul_le_mul_of_nonneg_left _ (hw0 p)
      unfold condUnsupLoss
      simp_rw [hloss]
      unfold classTupleMeasure
      simpa [← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (ae_of_all ((D p.1).prod ((D p.1).prod (Measure.pi fun _ : Fin 1 => D p.2))) fun z =>
          hB (q z) (hscore _ _ _ (hf.2 _) (hf.2 _) (hf.2 _)))
  have hsame (a : C) : m a a = 1 := by
    cases hinge <;> norm_num [m, φ, Real.logb, Real.log_ne_zero_of_pos_of_ne_one]
  have hsingle (a : C) (v : C → ℝ) : stdLoss hinge {a} v = φ (v a) := by
    cases hinge <;> simp [stdLoss, logisticLoss, hingeLoss, φ]
  have htask (a b : C) (hab : a ≠ b) :
      meanSupLoss (stdLoss hinge) D {a,b} (uniformOn {a,b}) f = (m a b + m b a)/2 := by
    have herase : ({a,b} : Finset C).erase b = {a} := by
      rw [Finset.pair_comm]; simp [hab.symm]
    simp [herase, meanSupLoss, supLoss, uniformOn, hab, hab.symm, hsingle, m, inner_sub_right,
      real_inner_comm (f _)] <;> ring
  have hinj (c : Fin 2 → C) : Function.Injective c ↔ c 0 ≠ c 1 := by
    constructor
    · exact fun h => h.ne (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim
  let s := fun p : C × C => (t p + t p.swap)/2 - diag p
  have hden : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c else 0) =
      1 - collisionProb ρ := by
    rw [← hw1, ← hdτ, ← hw.tsum_sub hd, ← (finTwoArrowEquiv C).tsum_eq (fun p => w p - diag p)]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, w, diag, finTwoArrowEquiv_apply]
    by_cases h : c 0 = c 1 <;> simp [h]
  have hnum : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c *
      meanSupLoss (stdLoss hinge) D (Finset.univ.image c) (uniformOn (Finset.univ.image c)) f else 0)
      = ∑' p, s p := by
    rw [← (finTwoArrowEquiv C).tsum_eq s]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, Finset.univ_fin2, Finset.image_insert,
      Finset.image_singleton, s, t, diag, w, finTwoArrowEquiv_apply, Prod.swap]
    by_cases h : c 0 = c 1
    · simp [h, hsame] <;> ring
    · simp [h, htask _ _ h] <;> ring
  have hswap := (Equiv.prodComm C C).tsum_eq t
  have hts : Summable (fun p : C × C => t p.swap) := (Equiv.prodComm C C).summable_iff.mpr ht
  have hsum : ∑' p, s p = (∑' p, t p) - collisionProb ρ := by
    unfold s
    rw [((ht.add hts).div_const 2).tsum_sub hd, hdτ, tsum_div_const, ht.tsum_add hts]
    change ((∑' p, t p) + ∑' p, t ((Equiv.prodComm C C) p)) / 2 - _ = _
    rw [hswap]
    ring
  unfold avgMeanSupLoss
  rw [hnum, hden, div_mul_cancel₀ _ (sub_pos.mpr hτ).ne', hsum]
  linarith

end ContrastiveUnsupervised
end

section
open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

private theorem aetherSampleGuarantee :
    ∃ K : ℝ, ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d : ℕ}
      (D : C → Measure X) (ρ : C → ℝ), IsLatentClassModel D ρ →
      ∀ (hinge : Bool) (R : ℝ), 0 < R →
      ∀ (F : Set (X → Rep d)), (∀ f ∈ F, IsBoundedRep f R) → IsPointwiseSeparable F →
      ∀ (M : ℕ), 1 ≤ M →
      ∀ (fhat : (Fin M → X × X × (Fin 1 → X)) → X → Rep d),
        (∀ S, fhat S ∈ F ∧ ∀ f ∈ F, empUnsupLoss hinge 1 (fhat S) S ≤ empUnsupLoss hinge 1 f S) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        sampleMeasure D ρ 1 M {S | ¬ ∀ f ∈ F,
            unsupLoss hinge D ρ 1 (fhat S) ≤
              unsupLoss hinge D ρ 1 f + genError K R 1 M (rademacherAvg F S) δ} ≤
          ENNReal.ofReal δ := by
  classical
  have herm {α : Type u} (L E : α → ℝ) (F : Set α) (u : α) (hu : u ∈ F)
      (hopt : ∀ v ∈ F, E u ≤ E v) (a b : ℝ)
      (ha : ∀ v ∈ F, L v - E v ≤ a) (hb : ∀ v ∈ F, E v - L v ≤ b) :
      ∀ v ∈ F, L u ≤ L v + (a+b) := by
    intro v hv
    linarith [ha u hu, hb v hv, hopt v hv]
  have hdiff {d : ℕ} (x y z x' y' z' : Rep d) (R : ℝ)
      (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) (hx : ‖x'‖ ≤ R) :
      |inner ℝ x (y-z) - inner ℝ x' (y'-z')| ≤
        ‖x-x'‖*(R+R) + R*(‖y-y'‖+‖z-z'‖) := by
    have he : inner ℝ x (y-z) - inner ℝ x' (y'-z') =
        inner ℝ (x-x') (y-z) + inner ℝ x' ((y-y')-(z-z')) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hy hz)) (norm_nonneg _))
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hx (norm_sub_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hx))

  have hmoment {Ω : Type} [Fintype Ω] (t : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r)
      (h₂ : ∑ ω, (t ω)^2 = (Fintype.card Ω : ℝ) * r^2)
      (h₄ : ∑ ω, (t ω)^4 ≤ 3 * (Fintype.card Ω : ℝ) * r^4) :
      (Fintype.card Ω : ℝ) * r ≤ 8 * ∑ ω, |t ω| := by
    rcases hr.eq_or_lt with h | h
    · rw [← h, mul_zero]
      positivity
    have hp (ω : Ω) : 4 * r^2 * (t ω)^2 ≤
        8 * r^3 * |t ω| + (t ω)^4 := by
      let x := |t ω|
      have hx : 0 ≤ x := abs_nonneg _
      have he : (t ω)^2 = x^2 := (sq_abs _).symm
      rw [show (t ω)^4 = ((t ω)^2)^2 by ring, he]
      change 4 * r^2 * x^2 ≤ 8 * r^3 * x + (x^2)^2
      by_cases hb : x ≤ 2*r
      · nlinarith [mul_nonneg (show 0 ≤ r^2*x by positivity) (sub_nonneg.mpr hb),
          sq_nonneg (x^2)]
      · have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2*r) (le_of_not_ge hb)
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq),
          mul_nonneg (pow_nonneg hr 3) hx]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hp ω)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₂] at H
    apply le_of_mul_le_mul_right (a := r^3) _ (by positivity)
    nlinarith
  let Q {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
    ∑ i, (if s i then v i else -v i)
  have hsplit {n : ℕ} (v : Fin (n+1) → ℝ) (P : ℝ → ℝ) :
      ∑ s, P (Q v s) = ∑ t : Fin n → Bool,
        (P (v 0 + Q (fun i => v i.succ) t) + P (-v 0 + Q (fun i => v i.succ) t)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun s => P (Q v s)),
      Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    simp [Fin.consEquiv, Q, Fin.sum_univ_succ]
  have hmoments (n : ℕ) (v : Fin n → ℝ) :
      (∑ s, (Q v s)^2) = (2:ℝ)^n * ∑ i, (v i)^2 ∧
      (∑ s, (Q v s)^4) ≤ 3 * (2:ℝ)^n * (∑ i, (v i)^2)^2 := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      let w (i : Fin n) := v i.succ
      obtain ⟨h2,h4⟩ := ih w
      let a := v 0
      have e2 (x : ℝ) : (a+x)^2 + (-a+x)^2 = 2*a^2 + 2*x^2 := by ring
      have e4 (x : ℝ) : (a+x)^4 + (-a+x)^4 = 2*a^4 + 12*a^2*x^2 + 2*x^4 := by ring
      rw [hsplit v (fun x => x^2), hsplit v (fun x => x^4), Fin.sum_univ_succ]
      change (∑ t, ((a+Q w t)^2 + (-a+Q w t)^2)) = _ ∧
        (∑ t, ((a+Q w t)^4 + (-a+Q w t)^4)) ≤ _
      simp only [e2, e4, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum, h2]
      change _ = 2^(n+1) * (a^2 + ∑ i, (w i)^2) ∧
        _ ≤ 3 * 2^(n+1) * (a^2 + ∑ i, (w i)^2)^2
      rw [pow_succ (2:ℝ) n]
      constructor
      · ring
      · nlinarith only [h4, mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity) (show 0 ≤ a^4 by positivity)]
  have hkh {n : ℕ} (v : Fin n → ℝ) :
      (2:ℝ)^n * Real.sqrt (∑ i, (v i)^2) ≤ 8 * ∑ s, |Q v s| := by
    obtain ⟨h2,h4⟩ := hmoments n v
    have hV : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := hmoment (Q v) (Real.sqrt (∑ i, (v i)^2)) (Real.sqrt_nonneg _) (by simpa [Real.sq_sqrt hV] using h2)
      (by rw [show (Real.sqrt (∑ i, (v i)^2))^4 = (∑ i, (v i)^2)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hV]]; simpa using h4)
    simpa using h
  have hreplace {ι : Type u} {Ω : Type} [Fintype ι] [Nonempty ι] [Fintype Ω]
      (b g : ι → ℝ) (q : Ω → ι → ℝ)
      (hmean : ∀ i, ∑ ω, q ω i = 0)
      (hdom : ∀ i j, (Fintype.card Ω : ℝ) * |g i - g j| ≤
        ∑ ω, |q ω i - q ω j|)
      (hsymm : ∀ i j a, ∑ ω, |a + (q ω i - q ω j)| =
        ∑ ω, |a - (q ω i - q ω j)|) :
      (Fintype.card Ω : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i => b i + g i) +
         Finset.univ.sup' Finset.univ_nonempty (fun i => b i - g i)) ≤
        2 * ∑ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => b i + q ω i) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b i + g i)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b i - g i)
    rw [hi, hj]
    let a := b i - b j
    let t := fun ω => q ω i - q ω j
    have hs : 2 * ∑ ω, |t ω| ≤ 2 * ∑ ω, |a + t ω| := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ =>
        calc 2 * |t ω| = |(a + t ω) - (a - t ω)| := by
               rw [show (a + t ω) - (a - t ω) = 2 * t ω by ring, abs_mul]; norm_num
             _ ≤ |a + t ω| + |a - t ω| := abs_sub _ _)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsymm i j a] at h
      linarith
    let m := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => b i + q ω i)
    have hpair (ω : Ω) : (b i + q ω i) + (b j + q ω j) + |a + t ω| ≤ 2 * m ω := by
      have pi : b i + q ω i ≤ m ω := Finset.le_sup' (fun i => b i + q ω i) (Finset.mem_univ i)
      have pj : b j + q ω j ≤ m ω := Finset.le_sup' (fun i => b i + q ω i) (Finset.mem_univ j)
      dsimp [a,t]
      rcases le_total 0 (b i - b j + (q ω i - q ω j)) with hp | hn
      · rw [abs_of_nonneg hp]; linarith
      · rw [abs_of_nonpos hn]; linarith
    have h := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpair ω)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hmean, add_zero, ← Finset.mul_sum] at h
    have hdiff' := mul_le_mul_of_nonneg_left (le_abs_self (g i - g j))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
    have hd := hdom i j
    change _ ≤ ∑ ω, |t ω| at hd
    linarith
  have hone {ι : Type u} [Fintype ι] [Nonempty ι] {n : ℕ}
      (b g : ι → ℝ) (v : ι → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
      (hlip : ∀ i j, |g i - g j| ≤ L * Real.sqrt (∑ t, (v i t - v j t)^2)) :
      (2:ℝ)^n *
        (Finset.univ.sup' Finset.univ_nonempty (fun i => b i + g i) +
         Finset.univ.sup' Finset.univ_nonempty (fun i => b i - g i)) ≤
        2 * ∑ s, Finset.univ.sup' Finset.univ_nonempty (fun i => b i + (8*L)*Q (v i) s) := by
    let q := fun (s : Fin n → Bool) (i : ι) => (8*L)*Q (v i) s
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun s t => !(s t)
        invFun := fun s t => !(s t)
        left_inv := fun s => by funext t; simp
        right_inv := fun s => by funext t; simp }
    have hflip (s) (i) : q (e s) i = -q s i := by
      simp only [q,Q, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      change (if !(s t) then _ else _) = _
      cases s t <;> simp
    have hmean (i) : ∑ s, q s i = 0 := by
      have h := e.sum_comp (fun s => q s i)
      simp only [hflip, Finset.sum_neg_distrib] at h
      linarith
    have hsymm (i j : ι) (a : ℝ) : ∑ s, |a + (q s i - q s j)| = ∑ s, |a - (q s i - q s j)| := by
      rw [← e.sum_comp (fun s => |a + (q s i - q s j)|)]
      apply Finset.sum_congr rfl
      intro s _
      rw [hflip,hflip]
      congr 1
      ring
    have hdom (i j : ι) : (Fintype.card (Fin n → Bool) : ℝ) * |g i - g j| ≤ ∑ s, |q s i - q s j| := by
      let w := fun t => v i t - v j t
      have he (s) : q s i - q s j = (8*L)*Q w s := by
        simp only [q,Q, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        dsimp [w]
        cases s t <;> simp
        ring
      simp only [he,abs_mul,abs_of_nonneg (show 0 ≤ 8*L by positivity), ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hkh w) hL
      have hg := mul_le_mul_of_nonneg_left (hlip i j) (show 0 ≤ (2:ℝ)^n by positivity)
      simp [Fintype.card_fun]
      dsimp [w] at h
      linarith
    simpa [q, Fintype.card_fun] using hreplace b g q hmean hdom hsymm
  let avg (Ω : Type) [Fintype Ω] (H : Ω → ℝ) := (∑ ω, H ω) / Fintype.card Ω
  have avg_mono {Ω : Type} [Fintype Ω] {H H' : Ω → ℝ} (h : ∀ ω, H ω ≤ H' ω) :
      avg Ω H ≤ avg Ω H' :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)
  have avg_split {Ω : Type} [Fintype Ω] {n : ℕ} (H : (Fin (n+1) → Ω) → ℝ) :
      avg _ H = avg Ω (fun b => avg (Fin n → Ω) (fun s => H (Fin.cons b s))) := by
    dsimp only [avg]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp H, Fintype.sum_prod_type,
      ← Finset.sum_div, div_div]
    simp [Fintype.card_fun, pow_succ, Fin.consEquiv]
  have avg_swap {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (H : Ω → Γ → ℝ) :
      avg Ω (fun s => avg Γ (H s)) = avg Γ (fun t => avg Ω (fun s => H s t)) := by
    simp only [avg, ← Finset.sum_div, div_div]
    rw [Finset.sum_comm, mul_comm]
  have iterate {ι : Type u} [Fintype ι] [Nonempty ι] {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
      (m : ℕ) (g : Fin m → Ω → ι → ℝ) (q : Fin m → Γ → ι → ℝ)
      (step : ∀ j (a : ι → ℝ),
        avg Ω (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + g j s i)) ≤
        avg Γ (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + q j s i)))
      (b : ι → ℝ) :
      avg (Fin m → Ω) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => b i + ∑ j, g j (s j) i)) ≤
      avg (Fin m → Γ) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => b i + ∑ j, q j (s j) i)) := by
    induction m generalizing b with
    | zero => simp [avg]
    | succ n ih =>
      rw [avg_split, avg_split (Ω := Γ)]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let G := fun (x : Ω) (t : Fin n → Γ) =>
        Finset.univ.sup' Finset.univ_nonempty (fun i => (b i + g 0 x i) + ∑ j, q j.succ (t j) i)
      calc
        _ ≤ avg Ω (fun x => avg _ (G x)) := by
          apply avg_mono
          intro x
          simpa only [G, add_assoc] using
            ih (fun j => g j.succ) (fun j => q j.succ) (fun j => step j.succ) (fun i => b i + g 0 x i)
        _ = _ := avg_swap G
        _ ≤ avg (Fin n → Γ) (fun t => avg Γ (fun x => Finset.univ.sup' Finset.univ_nonempty
               (fun i => b i + (q 0 x i + ∑ j, q j.succ (t j) i)))) := by
          apply avg_mono
          intro t
          simpa only [G, add_assoc, add_left_comm, add_comm] using
            step 0 (fun i => b i + ∑ j, q j.succ (t j) i)
        _ = _ := avg_swap _
  have hvector {ι : Type u} [Fintype ι] [Nonempty ι] (m n : ℕ)
      (g : Fin m → ι → ℝ) (v : Fin m → ι → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
      (hlip : ∀ j i k, |g j i - g j k| ≤ L * Real.sqrt (∑ t, (v j i t - v j k t)^2)) :
      avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ j, if s j then g j i else -g j i)) ≤
      avg (Fin m → Fin n → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ j, (8*L)*Q (v j i) (s j))) := by
    let G (j : Fin m) (s : Bool) (i : ι) := if s then g j i else -g j i
    let V (j : Fin m) (s : Fin n → Bool) (i : ι) := (8*L)*Q (v j i) s
    have st (j : Fin m) (a : ι → ℝ) :
        avg Bool (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + G j s i)) ≤
        avg _ (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + V j s i)) := by
      simp only [avg, Fintype.sum_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, G, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
      simpa [V, mul_comm] using hone a (g j) (v j) L hL (hlip j)
    simpa only [G,V,zero_add] using iterate m G V st (fun _ => 0)
  let φ (h : Bool) (x : ℝ) := if h then max 0 (1-x) else Real.logb 2 (1 + Real.exp (-x))
  have hlog (x y : ℝ) : Real.log (1+Real.exp (-x)) - Real.log (1+Real.exp (-y)) ≤ |x-y| := by
    have h1 := Real.one_le_exp (abs_nonneg (x-y))
    have h2 : Real.exp (-x) ≤ Real.exp (-y) * Real.exp |x-y| := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [neg_le_abs (x-y)]
    have h := Real.log_le_log (by positivity : 0 < 1+Real.exp (-x)) (add_le_add h1 h2)
    rw [← one_add_mul, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
    linarith
  have hscalar (hinge : Bool) (x y : ℝ) : |φ hinge x - φ hinge y| ≤ 2*|x-y| := by
    cases hinge
    · simp only [φ, Bool.false_eq_true, if_false, Real.logb, ← sub_div, abs_div,
        abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
      have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have ha := hlog x y
      have hb := hlog y x
      rw [abs_sub_comm y x] at hb
      apply (abs_le.mpr ⟨by linarith, ha⟩).trans
      nlinarith [mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr hl)]
    · simp only [φ, if_true]
      rw [max_comm 0 (1-x), max_comm 0 (1-y)]
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [show 1-x-(1-y) = -(x-y) by ring, abs_neg]
      linarith [abs_nonneg (x-y)]
  let flat {X : Type u} {d : ℕ} (z : X × X × (Fin 1 → X)) (f : X → Rep d)
      (t : Fin (3*d)) :=
    let p : Fin 3 × Fin d := finProdFinEquiv.symm t
    (f (tuplePoints z p.1)) p.2
  have htuple {X : Type u} [MeasurableSpace X] {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
      (hinge : Bool) (z : X × X × (Fin 1 → X)) (f g : X → Rep d)
      (hf : IsBoundedRep f R) (hg : IsBoundedRep g R) :
      |stdLoss hinge Finset.univ (contrastScores f z) - stdLoss hinge Finset.univ (contrastScores g z)| ≤
        (8*R) * Real.sqrt (∑ t, (flat z f t - flat z g t)^2) := by
    let A := Real.sqrt (∑ t, (flat z f t - flat z g t)^2)
    have hpart (p : Fin 3) : ‖f (tuplePoints z p) - g (tuplePoints z p)‖ ≤ A := by
      dsimp [A]
      rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.real_norm_sq_eq]
      rw [← finProdFinEquiv.sum_comp (fun t => (flat z f t - flat z g t)^2),
        Fintype.sum_prod_type]
      simpa only [flat, Equiv.symm_apply_apply, PiLp.sub_apply] using Finset.single_le_sum (f := fun p : Fin 3 =>
        ∑ t, ((f (tuplePoints z p)) t - (g (tuplePoints z p)) t)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have h1 : ‖f z.1 - g z.1‖ ≤ A := hpart 0
    have h2 : ‖f z.2.1 - g z.2.1‖ ≤ A := hpart 1
    have h3 : ‖f (z.2.2 0) - g (z.2.2 0)‖ ≤ A := hpart 2
    have he (v : X → Rep d) : stdLoss hinge Finset.univ (contrastScores v z) =
        φ hinge (contrastScores v z 0) := by
      cases hinge <;> simp [φ,stdLoss,hingeLoss,logisticLoss,Finset.univ_unique,sub_eq_add_neg]
    rw [he,he]
    apply (hscalar _ _ _).trans
    have h := hdiff (f z.1) (f z.2.1) (f (z.2.2 0)) (g z.1) (g z.2.1) (g (z.2.2 0))
      R (hf.2 _) (hf.2 _) (hg.2 _)
    change 2 * |_ - _| ≤ (8*R)*A
    dsimp only [contrastScores]
    linarith only [h, mul_le_mul_of_nonneg_right h1 hR, mul_le_mul_of_nonneg_right h2 hR,
      mul_le_mul_of_nonneg_right h3 hR]
  have hrad {X : Type u} [MeasurableSpace X] {d M : ℕ} (F : Set (X → Rep d))
      {R : ℝ} (hR : 0 ≤ R) (hF : ∀ f ∈ F, IsBoundedRep f R) (hinge : Bool)
      (S : Fin M → X × X × (Fin 1 → X)) {ι : Type u} [Fintype ι] [Nonempty ι]
      (f : ι → F) :
      avg (Fin M → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i =>
        ∑ j, if s j then stdLoss hinge Finset.univ (contrastScores (f i).1 (S j))
             else -stdLoss hinge Finset.univ (contrastScores (f i).1 (S j)))) ≤
        64*R*rademacherAvg F S := by
    let g := fun j i => stdLoss hinge Finset.univ (contrastScores (f i).1 (S j))
    let v := fun j i => flat (S j) (f i).1
    have hc := hvector M (3*d) g v (8*R) (by positivity) (fun j i k =>
      htuple hR hinge (S j) _ _ (hF _ (f i).2) (hF _ (f k).2))
    apply hc.trans
    let e : (Fin M → Fin (3*d) → Bool) ≃ (Fin M → Fin 3 → Fin d → Bool) :=
      { toFun := fun s j p t => s j (finProdFinEquiv (p,t))
        invFun := fun s j i => s j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
        left_inv := fun s => by funext j i; exact congrArg (s j) (finProdFinEquiv.apply_symm_apply i)
        right_inv := fun s => by funext j p t; simp only [Equiv.symm_apply_apply] }
    let W (s : Fin M → Fin 3 → Fin d → Bool) (h : F) :=
      ∑ j, ∑ p, ∑ t, (if s j p t then (1:ℝ) else -1) * h.1 (tuplePoints (S j) p) t
    have hb (s) : BddAbove (Set.range (W s)) := by
      refine ⟨∑ _j : Fin M, ∑ _p : Fin 3, ∑ _t : Fin d, R, ?_⟩
      rintro _ ⟨h,rfl⟩
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro t _
      have hp := (PiLp.norm_apply_le (h.1 (tuplePoints (S j) p)) t).trans ((hF _ h.2).2 _)
      rw [Real.norm_eq_abs] at hp
      cases s j p t <;> simp <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2]
    have hw (s) (i : ι) : (∑ j, (8*(8*R))*Q (v j i) (s j)) = 64*R*W (e s) (f i) := by
      rw [← Finset.mul_sum, show 8*(8*R) = 64*R by ring]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold Q
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro t _
      change (if s j (finProdFinEquiv (p,t)) then flat (S j) (f i).1 (finProdFinEquiv (p,t)) else _) = _
      simp only [flat, Equiv.symm_apply_apply]
      change (if s j (finProdFinEquiv (p,t)) then _ else _) =
        (if s j (finProdFinEquiv (p,t)) then (1:ℝ) else -1) * _
      cases s j (finProdFinEquiv (p,t)) <;> simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul, v, flat, Equiv.symm_apply_apply, reduceCtorEq]
    have hsup (s) : Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ j, (8*(8*R))*Q (v j i) (s j)) ≤ 64*R*(⨆ h : F, W (e s) h) := by
      apply Finset.sup'_le
      intro i _
      rw [hw]
      exact mul_le_mul_of_nonneg_left (le_ciSup (hb _) (f i)) (by positivity)
    apply (avg_mono hsup).trans_eq
    unfold avg rademacherAvg
    rw [← Finset.mul_sum, e.sum_comp (fun s => ⨆ h : F, W s h)]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    change _ = 64*R*((1 / (2:ℝ)^(M*3*d)) * ∑ s, ⨆ h : F, W s h)
    rw [show 3*d*M = M*3*d by ring]
    ring
  have hprob {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
      (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ) (k : ℕ) :
      IsProbabilityMeasure (tupleMeasure D ρ k) := by
    letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
    have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
      simp
    letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
      simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
    letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
      simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
    unfold tupleMeasure
    exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
  have hswap {Z : Type u} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      {n : ℕ} (s : Fin n → Bool) :
      let ν := Measure.pi (fun _ : Fin n => μ)
      MeasurePreserving (fun p : (Fin n → Z) × (Fin n → Z) =>
        ((fun i => if s i then p.2 i else p.1 i), (fun i => if s i then p.1 i else p.2 i)))
        (ν.prod ν) (ν.prod ν) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
    have he := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n)
      (fun _ => μ) (fun _ => μ)
    let flip (i : Fin n) (p : Z × Z) := if s i then p.swap else p
    have hf (i : Fin n) : MeasurePreserving (flip i) (μ.prod μ) (μ.prod μ) := by
      cases h : s i
      · rw [show flip i = id by funext p; simp [flip,h]]
        exact MeasurePreserving.id _
      · simpa [flip,h] using (Measure.measurePreserving_swap (μ := μ) (ν := μ))
    have h := he.comp ((measurePreserving_pi _ _ hf).comp (he.symm _))
    convert h using 1
    funext p
    apply Prod.ext <;> funext i <;> cases hsi : s i <;> simp [Function.comp_def, flip, hsi,
      MeasurableEquiv.arrowProdEquivProdArrow]
  have hmaxI {ι Y : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Y] (ν' : Measure Y) (a : ι → Y → ℝ)
      (ha : ∀ i, Integrable (a i) ν') (hma : ∀ i, Measurable (a i)) :
      Integrable (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => a i y)) ν' := by
    refine (integrable_finsetSum Finset.univ (fun i _ => (ha i).norm)).mono'
      (by
      have hm := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hma i)
      simpa only [← Finset.sup'_apply] using hm.aestronglyMeasurable) ?_
    apply ae_of_all
    intro y
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => a i y)
    rw [hi]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (a j y)) (Finset.mem_univ i)
  have hghost {ι Z : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
      (μ : Measure Z) [IsProbabilityMeasure μ] (ℓ : ι → Z → ℝ)
      (hℓ : ∀ i, Measurable (ℓ i)) (B : ℝ) (hb : ∀ i z, |ℓ i z| ≤ B)
      (m : ℕ) (hm : 0 < m) :
      let ν := Measure.pi fun _ : Fin m => μ
      let E := fun (S : Fin m → Z) i => ∑ j, ℓ i (S j)
      let G := fun S => Finset.univ.sup' Finset.univ_nonempty (fun i => m * (∫ z, ℓ i z ∂μ) - E S i)
      let H := fun p : (Fin m → Z) × (Fin m → Z) =>
        Finset.univ.sup' Finset.univ_nonempty (fun i => E p.2 i - E p.1 i)
      ∫ S, G S ∂ν ≤ ∫ p, H p ∂(ν.prod ν) := by
    dsimp only
    let ν := Measure.pi fun _ : Fin m => μ
    let E := fun (S : Fin m → Z) i => ∑ j, ℓ i (S j)
    let pop := fun i => (m : ℝ) * ∫ z, ℓ i z ∂μ
    let G := fun S => Finset.univ.sup' Finset.univ_nonempty (fun i => pop i - E S i)
    let H := fun p : (Fin m → Z) × (Fin m → Z) =>
      Finset.univ.sup' Finset.univ_nonempty (fun i => E p.2 i - E p.1 i)
    have hmE (i) : Measurable (fun S => E S i) := Finset.measurable_sum _ (fun j _ => (hℓ i).comp (measurable_pi_apply j))
    have li (i) : Integrable (ℓ i) μ := Integrable.of_bound (hℓ i).aestronglyMeasurable B
      (ae_of_all _ fun z => by simpa using hb i z)
    have hevi (i) (j : Fin m) : Integrable (fun S : Fin m → Z => ℓ i (S j)) ν :=
      integrable_comp_eval (li i)
    have hiE (i) : Integrable (fun S => E S i) ν := integrable_finsetSum _ fun j _ => hevi i j
    have hex (i) : ∫ S, E S i ∂ν = pop i := by
      unfold E
      rw [integral_finsetSum _ (fun j _ => hevi i j)]
      have he (j : Fin m) : (∫ S : Fin m → Z, ℓ i (S j) ∂ν) = ∫ z, ℓ i z ∂μ :=
        integral_comp_eval (hℓ i).aestronglyMeasurable
      simp [he,pop]
    have hiH : Integrable H (ν.prod ν) := hmaxI _ _ (fun i =>
      (measurePreserving_snd.integrable_comp_of_integrable (hiE i)).sub (measurePreserving_fst.integrable_comp_of_integrable (hiE i)))
      (fun i => ((hmE i).comp measurable_snd).sub ((hmE i).comp measurable_fst))
    have hiG : Integrable G ν := hmaxI _ _ (fun i => (integrable_const _).sub (hiE i))
      (fun i => measurable_const.sub (hmE i))
    change ∫ S, G S ∂ν ≤ ∫ p, H p ∂(ν.prod ν)
    rw [integral_prod H hiH]
    apply integral_mono hiG hiH.integral_prod_left
    intro S
    apply Finset.sup'_le
    intro i _
    rw [← hex]
    have heq : (∫ t, E t i - E S i ∂ν) = (∫ t, E t i ∂ν) - E S i := by
      rw [integral_sub (hiE i) (integrable_const _), integral_const]
      simp [ν]
    rw [← heq]
    exact integral_mono ((hiE i).sub (integrable_const _))
      (hmaxI ν (fun i t => E t i - E S i) (fun i => (hiE i).sub (integrable_const _)) (fun i => (hmE i).sub measurable_const))
      (fun t => Finset.le_sup' (fun k => E t k - E S k) (Finset.mem_univ i))
  have hsupdiff {ι : Type u} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) {c : ℝ}
      (h : ∀ i, |x i - y i| ≤ c) :
      |Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.sup' Finset.univ_nonempty y| ≤ c := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
    have h1 := Finset.le_sup' y (Finset.mem_univ i)
    have h2 := Finset.le_sup' x (Finset.mem_univ j)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h j)).1, (abs_le.mp (h i)).2]
  have hpairRad {ι : Type u} [Fintype ι] [Nonempty ι] {m : ℕ} (a : ι → Fin m → ℝ) :
      avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s)) =
      2 * avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => Q (a i) s)) := by
    let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun s j => !(s j)
        invFun := fun s j => !(s j)
        left_inv := fun s => by funext j; simp
        right_inv := fun s => by funext j; simp }
    let B s := Finset.univ.sup' Finset.univ_nonempty (fun i => Q (a i) s)
    have he (s) (i k) : Q (fun j => a i j - a k j) s = Q (a i) s + Q (a k) (e s) := by
      unfold Q
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change (if s j then _ else _) = _ + (if !(s j) then _ else _)
      cases s j <;> simp <;> ring
    have h (s) : Finset.univ.sup' Finset.univ_nonempty
          (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s) = B s + B (e s) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun p _ => ?_
        rw [he]
        exact add_le_add (Finset.le_sup' (fun i => Q (a i) s) (Finset.mem_univ p.1)) (Finset.le_sup' (fun i => Q (a i) (e s)) (Finset.mem_univ p.2))
      · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q (a i) s)
        obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q (a i) (e s))
        change (Finset.univ.sup' _ _) + (Finset.univ.sup' _ _) ≤ _
        rw [hi,hk,← he]
        exact Finset.le_sup' (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s) (Finset.mem_univ (i,k))
    simp only [avg,h,Finset.sum_add_distrib,e.sum_comp B]
    change _ = 2 * ((∑ s, B s) / _)
    ring
  have hboundedRad {Z ι : Type u} [Fintype ι] [Nonempty ι] (ℓ : ι → Z → ℝ)
      (B : ℝ) (hℓ : ∀ i z, |ℓ i z| ≤ B) {m : ℕ} (S : Fin m → Z) (k : Fin m) (z : Z) :
      let r := fun (T : Fin m → Z) => avg (Fin m → Bool) (fun s => Finset.univ.sup'
        Finset.univ_nonempty (fun i => ∑ j, (if s j then (1:ℝ) else -1) * ℓ i (T j)))
      |r (Function.update S k z) - r S| ≤ 2*B := by
    let val (T : Fin m → Z) (s : Fin m → Bool) i :=
      ∑ j, (if s j then (1:ℝ) else -1) * ℓ i (T j)
    have h (s : Fin m → Bool) : |Finset.univ.sup' Finset.univ_nonempty (val (Function.update S k z) s) -
        Finset.univ.sup' Finset.univ_nonempty (val S s)| ≤ 2*B := by
      apply hsupdiff
      intro i
      unfold val
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [Function.update_self, ← mul_sub, abs_mul]
        have h' := (abs_sub (ℓ i z) (ℓ i (S k))).trans (add_le_add (hℓ i z) (hℓ i (S k)))
        cases s k <;> simp <;> linarith
      · intro j _ hj
        rw [Function.update_of_ne hj, sub_self]
      · simp
    dsimp only [avg]
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool))), ← Finset.sum_sub_distrib]
    apply (div_le_iff₀ (by positivity)).2
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [mul_comm, val] using Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)
  have hsym {ι Z : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
      (μ : Measure Z) [IsProbabilityMeasure μ] (ℓ : ι → Z → ℝ)
      (hℓ : ∀ i, Measurable (ℓ i)) (B : ℝ) (hb : ∀ i z, |ℓ i z| ≤ B)
      (m : ℕ) (hm : 0 < m) :
      let ν := Measure.pi fun _ : Fin m => μ
      let gap := fun S : Fin m → Z => Finset.univ.sup' Finset.univ_nonempty
        (fun i => m * (∫ z, ℓ i z ∂μ) - ∑ j, ℓ i (S j))
      let rad := fun S : Fin m → Z => avg (Fin m → Bool) (fun s =>
          Finset.univ.sup' Finset.univ_nonempty (fun i => Q (fun j => ℓ i (S j)) s))
      ∫ S, gap S ∂ν ≤ 2 * ∫ S, rad S ∂ν := by
    let ν := Measure.pi fun _ : Fin m => μ
    let η := ν.prod ν
    let sign (b : Bool) := if b then (1:ℝ) else -1
    let U (s : Fin m → Bool) (S : Fin m → Z) i := ∑ j, sign (s j)*ℓ i (S j)
    let P s (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (U s S)
    let D s (p : (Fin m → Z) × (Fin m → Z)) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => U s p.1 i - U s p.2 i)
    let H (p : (Fin m → Z) × (Fin m → Z)) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => (∑ j, ℓ i (p.2 j)) - ∑ j, ℓ i (p.1 j))
    have hi (i) : Integrable (ℓ i) μ := Integrable.of_bound (hℓ i).aestronglyMeasurable B
      (ae_of_all _ fun z => by simpa using hb i z)
    have hiU s i : Integrable (fun S => U s S i) ν := integrable_finsetSum _ fun j _ =>
      (integrable_comp_eval (i := j) (hi i)).const_mul _
    have hmU s i : Measurable (fun S => U s S i) :=
      Finset.measurable_sum _ fun j _ => ((hℓ i).comp (measurable_pi_apply j)).const_mul _
    have hiP s : Integrable (P s) ν := hmaxI _ _ (hiU s) (hmU s)
    have hmH : Measurable H := by
      let E (S : Fin m → Z) i := ∑ j, ℓ i (S j)
      have he i : Measurable (fun S => E S i) := Finset.measurable_sum _ fun j _ => (hℓ i).comp (measurable_pi_apply j)
      have h := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => ((he i).comp measurable_snd).sub ((he i).comp measurable_fst))
      convert h using 1
      ext p
      simp [H,Finset.sup'_apply,E]
    have hiD s : Integrable (D s) η := hmaxI _ _
      (fun i => (measurePreserving_fst.integrable_comp_of_integrable (hiU s i)).sub
        (measurePreserving_snd.integrable_comp_of_integrable (hiU s i)))
      (fun i => ((hmU s i).comp measurable_fst).sub ((hmU s i).comp measurable_snd))
    have hs s : (∫ p, D s p ∂η) = ∫ p, H p ∂η := by
      let swap := fun p : (Fin m → Z) × (Fin m → Z) =>
        ((fun j => if s j then p.2 j else p.1 j), fun j => if s j then p.1 j else p.2 j)
      have hp : MeasurePreserving swap η η := hswap μ s
      have he : D s = H ∘ swap := by
        funext p
        apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
        funext i
        dsimp only [H,D,swap,U,Function.comp_def]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases s j <;> simp [sign] <;> ring
      rw [he]
      calc
        _ = ∫ p, H p ∂Measure.map swap η := (integral_map hp.measurable.aemeasurable hmH.aestronglyMeasurable).symm
        _ = _ := by rw [hp.map_eq]
    let RAD S := avg (Fin m → Bool) (fun s => P s S)
    have hiR : Integrable RAD ν := (integrable_finsetSum _ (fun s _ => hiP s)).div_const _
    have hpoint (p) : avg (Fin m → Bool) (fun s => D s p) ≤ RAD p.1 + RAD p.2 := by
      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun s j => !(s j)
          invFun := fun s j => !(s j)
          left_inv := fun s => by funext j; simp
          right_inv := fun s => by funext j; simp }
      have hf (s) (i) : U (e s) p.2 i = - U s p.2 i := by
        unfold U
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change sign (!(s j)) * _ = -(sign (s j) * _)
        cases s j <;> simp [sign]
      have hp (s) : D s p ≤ P s p.1 + P (e s) p.2 := by
        apply Finset.sup'_le
        intro i _
        rw [sub_eq_add_neg, ← hf]
        exact add_le_add (Finset.le_sup' (U s p.1) (Finset.mem_univ i)) (Finset.le_sup' (U (e s) p.2) (Finset.mem_univ i))
      apply (avg_mono hp).trans_eq
      simp only [RAD,avg,Finset.sum_add_distrib, add_div]
      rw [e.sum_comp (fun s => P s p.2)]
    apply (hghost μ ℓ hℓ B hb m hm).trans
    have hI : (∫ p, H p ∂η) = ∫ p, avg (Fin m → Bool) (fun s => D s p) ∂η := by
      dsimp only [avg]
      rw [integral_div, integral_finsetSum _ (fun s _ => hiD s)]
      simp [hs]
    change (∫ p, H p ∂η) ≤ _
    rw [hI]
    have hh := integral_mono ((integrable_finsetSum _ (fun s _ => hiD s)).div_const _)
      ((measurePreserving_fst.integrable_comp_of_integrable hiR).add (measurePreserving_snd.integrable_comp_of_integrable hiR)) hpoint
    apply hh.trans_eq
    change (∫ p, RAD p.1 + RAD p.2 ∂(ν.prod ν)) = _
    have hfi : Integrable (fun p : (Fin m → Z) × (Fin m → Z) => RAD p.1) (ν.prod ν) :=
      measurePreserving_fst.integrable_comp_of_integrable hiR
    have hsi : Integrable (fun p : (Fin m → Z) × (Fin m → Z) => RAD p.2) (ν.prod ν) :=
      measurePreserving_snd.integrable_comp_of_integrable hiR
    rw [integral_add hfi hsi]
    rw [integral_fun_fst RAD, integral_fun_snd RAD, probReal_univ, one_smul, ← two_mul]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro S
    apply congrArg (avg (Fin m → Bool))
    funext s
    apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
    funext i
    apply Finset.sum_congr rfl
    intro j _
    cases s j <;> simp [sign]
  have hmgf {Z : Type u} [MeasurableSpace Z] [Nonempty Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      (c t B : ℝ) (hc : 0 ≤ c) (m : ℕ) (G : (Fin m → Z) → ℝ)
      (hm : Measurable G) (hb : ∀ S, |G S| ≤ B)
      (hd : ∀ S k z, |G S - G (Function.update S k z)| ≤ c) :
      let ν := Measure.pi fun _ : Fin m => μ
      (∫ S, Real.exp (t*G S) ∂ν) ≤ Real.exp (t * (∫ S, G S ∂ν) + m*c^2*t^2/2) := by
    induction m with
    | zero =>
      let s : Fin 0 → Z := fun i => Fin.elim0 i
      have he (f : (Fin 0 → Z) → ℝ) :
          (∫ x, f x ∂Measure.pi (fun _ : Fin 0 => μ)) = f s := by
        calc
          _ = ∫ _x, f s ∂Measure.pi (fun _ : Fin 0 => μ) :=
            integral_congr_ae (ae_of_all _ fun x => congrArg f (Subsingleton.elim x s))
          _ = _ := by simp
      dsimp only
      rw [he,he]
      simp
    | succ n ih =>
      let ν := Measure.pi fun _ : Fin n => μ
      let ν' := Measure.pi fun _ : Fin (n+1) => μ
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Z) 0).symm
      have hpres : MeasurePreserving e (μ.prod ν) ν' :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm _
      let U (x : Z) (s : Fin n → Z) := G (Fin.cons x s)
      have he (x s) : G (e (x,s)) = U x s := by
        change G ((0 : Fin (n+1)).insertNth x s) = _
        rw [Fin.insertNth_zero']
      have hme : Measurable (fun p : Z × (Fin n → Z) => U p.1 p.2) := by
        simpa only [Function.comp_def, he] using hm.comp e.measurable
      have hmU x : Measurable (U x) := hme.comp (measurable_const.prodMk measurable_id)
      have hi : Integrable G ν' := Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all _ fun S => by simpa using hb S)
      have hiU : Integrable (fun p : Z × (Fin n → Z) => U p.1 p.2) (μ.prod ν) := by
        simpa only [Function.comp_def,he] using hpres.integrable_comp_of_integrable hi
      have hiUx x : Integrable (U x) ν := Integrable.of_bound (hmU x).aestronglyMeasurable B
        (ae_of_all _ fun s => by simpa [U] using hb (Fin.cons x s))
      let A x := ∫ s, U x s ∂ν
      have hA : StronglyMeasurable A := hme.stronglyMeasurable.integral_prod_right'
      have hsplit (f : (Fin (n+1) → Z) → ℝ) (hf : Integrable f ν') :
          (∫ S, f S ∂ν') = ∫ x, ∫ s, f (e (x,s)) ∂ν ∂μ := by
        rw [← hpres.integral_comp' f]
        exact integral_prod _ (hpres.integrable_comp_of_integrable hf)
      have hmean : (∫ x, A x ∂μ) = ∫ S, G S ∂ν' := by
        rw [hsplit G hi]
        simp only [he,A]
      let x₀ := Classical.arbitrary Z
      have hosc x : |A x - A x₀| ≤ c := by
        dsimp only [A]
        rw [← integral_sub (hiUx _) (hiUx _)]
        apply (abs_integral_le_integral_abs).trans
        calc
          _ ≤ ∫ _s : Fin n → Z, c ∂ν := by
            apply integral_mono ((hiUx x).sub (hiUx x₀)).abs (integrable_const _)
            intro s
            simpa [U, Fin.update_cons_zero] using hd (Fin.cons x s) 0 x₀
          _ = _ := by simp [ν]
      have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hA.measurable.aemeasurable
        (a := A x₀-c) (b := A x₀+c) (ae_of_all μ (fun x => by
          have h := abs_le.mp (hosc x)
          constructor <;> linarith [h.1,h.2]))
      let α := ∫ x, A x ∂μ
      have hh := hsub.mgf_le t
      change (∫ x, Real.exp (t*(A x-α)) ∂μ) ≤ _ at hh
      push_cast at hh
      have hp : ‖A x₀ + c - (A x₀ - c)‖ / 2 = c := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        ring
      rw [hp] at hh
      have hexp : Integrable (fun S => Real.exp (t * G S)) ν' :=
        ProbabilityTheory.integrable_exp_mul_of_mem_Icc hm.aemeasurable
          (ae_of_all _ fun S => abs_le.mp (hb S))
      change (∫ S, Real.exp (t*G S) ∂ν') ≤ _
      rw [hsplit _ hexp]
      simp only [he]
      let C := n*c^2*t^2/2
      have hfactor x : Real.exp (t*A x + C) = Real.exp (t*α+C) * Real.exp (t*(A x-α)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ ≤ ∫ x, Real.exp (t*A x + C) ∂μ := by
          apply integral_mono
          · exact (hpres.integrable_comp_of_integrable hexp).integral_prod_left |>.congr
              (ae_of_all _ (fun x => by simp [Function.comp_def,he]))
          · simp_rw [hfactor]
            exact (hsub.integrable_exp_mul t).const_mul _
          · intro x
            exact ih (U x) (hmU x) (fun s => hb _) (fun s k z => by
              simpa [U,Fin.cons_update] using hd (Fin.cons x s) k.succ z)
        _ = Real.exp (t*α+C) * ∫ x, Real.exp (t*(A x-α)) ∂μ := by simp_rw [hfactor]; rw [integral_const_mul]
        _ ≤ Real.exp (t*α+C) * Real.exp (c^2*t^2/2) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← hmean]; congr 1; dsimp [C,α]; push_cast; ring
  have htail {Z : Type u} [MeasurableSpace Z] [Nonempty Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      (m : ℕ) (hm : 0 < m) (G : (Fin m → Z) → ℝ)
      (hG : Measurable G) (B c : ℝ) (hc : 0 < c) (hb : ∀ S, |G S| ≤ B)
      (hd : ∀ S k z, |G S - G (Function.update S k z)| ≤ c)
      (hmean : (∫ S, G S ∂Measure.pi (fun _ : Fin m => μ)) ≤ 0)
      (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
      Measure.pi (fun _ : Fin m => μ) {S | 2*c*Real.sqrt (m*Real.log (1/δ)) < G S} ≤ ENNReal.ofReal δ := by
    let ν := Measure.pi (fun _ : Fin m => μ)
    let r := Real.sqrt (m * Real.log (1/δ))
    let t := r / (m*c)
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hl : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    have hr : r^2 = m * Real.log (1/δ) := Real.sq_sqrt (mul_nonneg hm'.le hl)
    have ht : 0 ≤ t := by dsimp only [t,r]; positivity
    have hi : Integrable (fun S => Real.exp (t*G S)) ν :=
      ProbabilityTheory.integrable_exp_mul_of_mem_Icc hG.aemeasurable (ae_of_all _ fun S => abs_le.mp (hb S))
    have hp := ProbabilityTheory.measure_ge_le_exp_mul_mgf (2*c*r) ht hi
    have hg := hmgf μ c t B hc.le m G hG hb hd
    have h0 : t * (∫ S, G S ∂ν) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hmean
    have he : -t * (2*c*r) + m*c^2*t^2/2 = -(3/2)*Real.log (1/δ) := by
      calc
        _ = -(3/2) * (r^2 / m) := by dsimp only [t]; field_simp [hm'.ne',hc.ne']; ring
        _ = _ := by rw [hr]; field_simp
    have hreal : ν.real {S | 2*c*r ≤ G S} ≤ δ := by
      apply hp.trans
      change Real.exp _ * (∫ S, Real.exp (t*G S) ∂ν) ≤ _
      apply (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans
      rw [← Real.exp_add, ← Real.exp_log hδ]
      apply Real.exp_le_exp.mpr
      change _ + (t*(∫ S, G S ∂ν) + _) ≤ _
      rw [one_div,Real.log_inv] at he hl
      linarith
    change ν {S | 2*c*r < G S} ≤ _
    apply (measure_mono (μ := ν) (s := {S | 2*c*r < G S}) (t := {S | 2*c*r ≤ G S}) (fun S (h : 2*c*r < G S) => h.le)).trans
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hfinite {Z ι : Type u} [MeasurableSpace Z] [Nonempty Z] [Fintype ι] [Nonempty ι]
      (μ : Measure Z) [IsProbabilityMeasure μ] (a : ι → Z → ℝ) (ha : ∀ i, Measurable (a i))
      (B : ℝ) (hB : 0 < B) (hb : ∀ i z, |a i z| ≤ B) (m : ℕ) (hm : 0 < m)
      (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
      let gap (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (fun i =>
        m*(∫ z, a i z ∂μ) - ∑ j, a i (S j))
      let rad (S : Fin m → Z) := avg (Fin m → Bool) (fun s =>
        Finset.univ.sup' Finset.univ_nonempty (fun i => Q (fun j => a i (S j)) s))
      Measure.pi (fun _ : Fin m => μ) {S | 12*B*Real.sqrt (m*Real.log (1/δ)) < gap S - 2*rad S} ≤ ENNReal.ofReal δ := by
    let E (S : Fin m → Z) i := ∑ j, a i (S j)
    let pop i := (m:ℝ)*(∫ z, a i z ∂μ)
    let gap (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (fun i => pop i - E S i)
    let U (s : Fin m → Bool) (S : Fin m → Z) i := Q (fun j => a i (S j)) s
    let P s S := Finset.univ.sup' Finset.univ_nonempty (U s S)
    let rad (S : Fin m → Z) := avg _ (fun s => P s S)
    let G (S : Fin m → Z) := gap S - 2*rad S
    let ν := Measure.pi (fun _ : Fin m => μ)
    have hi (i) : Integrable (a i) μ := Integrable.of_bound (ha i).aestronglyMeasurable B
      (ae_of_all _ fun z => by simpa using hb i z)
    have he (i) : Measurable (fun S => E S i) := Finset.measurable_sum _ fun j _ => (ha i).comp (measurable_pi_apply j)
    have hp (s : Fin m → Bool) i : Measurable (fun S => U s S i) := by
      apply Finset.measurable_sum
      intro j _
      have hv : Measurable (fun S : Fin m → Z => a i (S j)) := (ha i).comp (measurable_pi_apply j)
      cases h : s j
      · simp only [h,Bool.false_eq_true,ite_false]
        exact measurable_neg.comp hv
      · simpa only [h,ite_true] using hv
    have maxM {Y : Type u} [MeasurableSpace Y] (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i)) :
        Measurable (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => f i y)) := by
      have h := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i)
      simpa only [← Finset.sup'_apply] using h
    have hgM : Measurable gap := maxM _ (fun i => measurable_const.sub (he i))
    have hpM (s) : Measurable (P s) := maxM _ (hp s)
    have hrM : Measurable rad := (Finset.measurable_sum _ (fun s _ => hpM s)).div_const _
    have hsum (v : Fin m → ℝ) (h : ∀ j, |v j| ≤ B) : |∑ j, v j| ≤ m*B :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))
    have hpop i : |pop i| ≤ m*B := by
      dsimp only [pop]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply abs_integral_le_integral_abs.trans
      simpa using integral_mono (hi i).abs (integrable_const B) (hb i)
    have hsupB (v : ι → ℝ) (C : ℝ) (h : ∀ i, |v i| ≤ C) :
        |Finset.univ.sup' Finset.univ_nonempty v| ≤ C := by
      obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
      simpa only [he] using h i
    have hgB (S) : |gap S| ≤ 2*(m*B) := by
      apply hsupB
      intro i
      exact (abs_sub _ _).trans ((add_le_add (hpop i) (hsum _ (fun j => hb i (S j)))).trans_eq (by ring))
    have hpB s S : |P s S| ≤ m*B := by
      apply hsupB
      intro i
      apply hsum
      intro j
      cases h : s j <;> simpa [h] using hb i (S j)
    have hrB S : |rad S| ≤ m*B := by
      dsimp only [rad,avg]
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool)))]
      apply (div_le_iff₀ (by positivity)).2
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpB s S)
    have hgb S : |G S| ≤ 4*(m*B) := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [hgB S,hrB S]
    have hmean : ∫ S, G S ∂ν ≤ 0 := by
      have h := hsym μ a ha B hb m hm
      have hiG := Integrable.of_bound (μ := ν) hgM.aestronglyMeasurable _ (ae_of_all _ (fun S => by simpa using hgB S))
      have hiR := Integrable.of_bound (μ := ν) hrM.aestronglyMeasurable _ (ae_of_all _ (fun S => by simpa using hrB S))
      change ∫ S, gap S ∂ν ≤ 2*∫ S, rad S ∂ν at h
      dsimp only [G]
      rw [integral_sub hiG (hiR.const_mul _), integral_const_mul]
      linarith
    have hd S k z : |G S - G (Function.update S k z)| ≤ 6*B := by
      let T := Function.update S k z
      have hg : |gap S - gap T| ≤ 2*B := by
        apply hsupdiff
        intro i
        rw [show pop i - E S i - (pop i - E T i) = E T i - E S i by ring]
        dsimp only [E,T]
        rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k]
        · rw [Function.update_self]
          linarith [abs_sub (a i z) (a i (S k)), hb i z, hb i (S k)]
        · intro j _ hj; rw [Function.update_of_ne hj,sub_self]
        · simp
      have hr := hboundedRad a B hb S k z
      have he (S' : Fin m → Z) : rad S' = avg (Fin m → Bool) (fun s => Finset.univ.sup'
          Finset.univ_nonempty (fun i => ∑ j, (if s j then (1:ℝ) else -1)*a i (S' j))) := by
        apply congrArg (avg _)
        funext s
        apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
        funext i
        apply Finset.sum_congr rfl
        intro j _
        cases s j <;> simp
      dsimp only at hr
      rw [← he, ← he] at hr
      change |rad T - rad S| ≤ 2*B at hr
      change |(gap S-2*rad S) - (gap T-2*rad T)| ≤ _
      rw [abs_le] at hg hr ⊢
      constructor <;> linarith [hg.1,hg.2,hr.1,hr.2]
    have h := htail μ m hm G (hgM.sub (hrM.const_mul _)) _ (6*B) (by positivity) hgb hd hmean δ hδ hδ'
    simpa only [show 2*(6*B)=12*B by ring] using h
  refine ⟨256, ?_⟩
  intro X _ C _ d D ρ hm hinge R hR F hF hsep M hM fhat hopt δ hδ hδ'
  let Z := X × X × (Fin 1 → X)
  let μ := tupleMeasure D ρ 1
  letI : IsProbabilityMeasure μ := hprob D ρ hm 1
  let ℓ (f : X → Rep d) (z : Z) := stdLoss hinge Finset.univ (contrastScores f z)
  have he (f) (z : Z) : ℓ f z = φ hinge (contrastScores f z 0) := by
    cases hinge <;> simp [ℓ,φ,stdLoss,hingeLoss,logisticLoss,Finset.univ_unique,sub_eq_add_neg]
  have hφ : Continuous (φ hinge) := by
    cases hinge <;> simp [φ,Real.logb] <;> fun_prop (disch := intro x; positivity)
  have hz : φ hinge 0 = 1 := by
    cases hinge <;> norm_num [φ, Real.logb, Real.log_ne_zero_of_pos_of_ne_one]
  have hcenter (f) (hf : f ∈ F) (z : Z) : |ℓ f z - 1| ≤ 4*R^2 := by
    rw [he, ← hz]
    apply (hscalar _ _ _).trans
    rw [sub_zero]
    have hb := (hF f hf).2
    have hs := (abs_real_inner_le_norm (f z.1) (f z.2.1 - f (z.2.2 0))).trans
      (mul_le_mul (hb _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) (norm_nonneg _) hR.le)
    dsimp [contrastScores]
    linarith
  have hmeas (f) (hf : f ∈ F) : Measurable (ℓ f) := by
    rw [funext (he f)]
    apply hφ.measurable.comp
    have hh := (hF f hf).1
    dsimp [contrastScores,Z]
    fun_prop
  let V (f : X → Rep d) (S : Fin M → Z) := unsupLoss hinge D ρ 1 f - empUnsupLoss hinge 1 f S
  have hV {f} {v : ℕ → X → Rep d} (hv : ∀ n, v n ∈ F)
      (hlim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) (S : Fin M → Z) :
      Tendsto (fun n => V (v n) S) atTop (𝓝 (V f S)) := by
    have hpoint (z : Z) : Tendsto (fun n => ℓ (v n) z) atTop (𝓝 (ℓ f z)) := by
      simp_rw [he]
      exact hφ.continuousAt.tendsto.comp ((hlim z.1).inner ((hlim z.2.1).sub (hlim (z.2.2 0))))
    have hi : Tendsto (fun n => ∫ z, ℓ (v n) z ∂μ) atTop (𝓝 (∫ z, ℓ f z ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 1 + 4*R^2)
        (fun n => (hmeas _ (hv n)).aestronglyMeasurable) (integrable_const _) _ (ae_of_all _ hpoint)
      intro n
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, abs_le]
      have h := abs_le.mp (hcenter _ (hv n) z)
      constructor <;> linarith [h.1,h.2]
    exact hi.sub (tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => hpoint (S j)))
  let T (S : Fin M → Z) := genError 256 R 1 M (rademacherAvg F S) δ
  obtain ⟨F₀,hsub,hcount,hdense⟩ := hsep
  by_cases hne : F₀.Nonempty
  · obtain ⟨f₀,hrange⟩ := hcount.exists_eq_range hne
    let A (n : ℕ) : Set (Fin M → Z) := {S | ∃ i ≤ n, ∃ j ≤ n, T S < V (f₀ i) S - V (f₀ j) S}
    have hmono : Monotone A := by
      intro a b hab S
      rintro ⟨i,hi,j,hj,h⟩
      exact ⟨i,hi.trans hab,j,hj.trans hab,h⟩
    apply (measure_mono (t := ⋃ n, A n) ?_).trans
    · rw [hmono.measure_iUnion]
      apply iSup_le
      intro n
      let I := ULift.{u} (Fin (n+1))
      let f (i : I) : F := ⟨f₀ i.down, hsub (hrange ▸ Set.mem_range_self _)⟩
      let a (i : I × I) (z : Z) := ℓ (f i.1).1 z - ℓ (f i.2).1 z
      let B := 8*R^2
      have hb : ∀ i z, |a i z| ≤ B := by
        intro i z
        have h1 := abs_le.mp (hcenter _ (f i.1).2 z)
        have h2 := abs_le.mp (hcenter _ (f i.2).2 z)
        dsimp [a,B]
        rw [abs_le]
        constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
      have hi (i : I) : Integrable (ℓ (f i).1) μ := by
        apply Integrable.of_bound (hmeas _ (f i).2).aestronglyMeasurable (1+4*R^2)
        apply ae_of_all
        intro z
        rw [Real.norm_eq_abs, abs_le]
        have h := abs_le.mp (hcenter _ (f i).2 z)
        constructor <;> linarith [h.1,h.2]
      letI : Nonempty Z := nonempty_of_isProbabilityMeasure μ
      have h := hfinite μ a (fun i => (hmeas _ (f i.1).2).sub (hmeas _ (f i.2).2))
        B (by dsimp [B]; positivity) hb M (by omega) δ hδ (by linarith)
      apply (measure_mono ?_).trans h
      intro S hS
      obtain ⟨i,hi',j,hj',hbad⟩ := hS
      let p : I × I := (⟨⟨i,by omega⟩⟩,⟨⟨j,by omega⟩⟩)
      let G := Finset.univ.sup' Finset.univ_nonempty (fun p : I × I =>
        M*(∫ z, a p z ∂μ) - ∑ k, a p (S k))
      let rad := avg (Fin M → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun p : I × I => Q (fun k => a p (S k)) s))
      change 12*B*Real.sqrt (M*Real.log (1/δ)) < G - 2*rad
      have hr : rad ≤ 128 * R * rademacherAvg F S := by
        have he := hpairRad (fun (i : I) (k : Fin M) => ℓ (f i).1 (S k))
        change rad = _ at he
        rw [he]
        have h := hrad F hR.le hF hinge S f
        change avg _ (fun s => Finset.univ.sup' Finset.univ_nonempty
          (fun i => Q (fun k => ℓ (f i).1 (S k)) s)) ≤ _ at h
        linarith
      have hg : (M:ℝ)*(V (f₀ i) S - V (f₀ j) S) ≤ G := by
        apply le_trans _ (Finset.le_sup' (fun p : I × I => M*(∫ z, a p z ∂μ) - ∑ k, a p (S k)) (Finset.mem_univ p))
        unfold a
        rw [integral_sub (hi p.1) (hi p.2),Finset.sum_sub_distrib]
        have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        apply le_of_eq
        dsimp only [V,unsupLoss,empUnsupLoss,μ,ℓ,f,p]
        field_simp [hm']
        <;> ring
      have hm' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hs : Real.sqrt (M*Real.log (1/δ)) = M * Real.sqrt (Real.log (1/δ) / M) := by
        rw [Real.sqrt_mul hm'.le, Real.sqrt_div (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith)))]
        field_simp [(Real.sqrt_pos.mpr hm').ne']
        linear_combination Real.sqrt (Real.log (1/δ)) * Real.sq_sqrt hm'.le
      have hbad' := mul_lt_mul_of_pos_left hbad hm'
      change (M:ℝ)*genError 256 R 1 M (rademacherAvg F S) δ < _ at hbad'
      simp only [genError, Nat.cast_one, Real.sqrt_one, mul_one, Real.log_one, add_zero] at hbad'
      have hex : (M:ℝ)*(256*(R*rademacherAvg F S / M + R^2*Real.sqrt (Real.log (1/δ)/M))) =
          256*R*rademacherAvg F S + 256*R^2*Real.sqrt (M*Real.log (1/δ)) := by
        rw [hs]
        field_simp
        <;> ring
      rw [hex] at hbad'
      dsimp only [B]
      linarith only [hbad',hg,hr,
        mul_nonneg (sq_nonneg R) (Real.sqrt_nonneg ((M:ℝ)*Real.log (1/δ)))]
    · intro S hS
      by_contra hnot
      have hbound (f g) (hf : f ∈ F) (hg : g ∈ F) : V f S - V g S ≤ T S := by
        obtain ⟨u,hu,hfu⟩ := hdense f hf
        obtain ⟨w,hw,hgw⟩ := hdense g hg
        apply le_of_tendsto ((hV (fun n => hsub (hu n)) hfu S).sub (hV (fun n => hsub (hw n)) hgw S))
        apply Filter.Eventually.of_forall
        intro n
        obtain ⟨i,hi⟩ := hrange ▸ hu n
        obtain ⟨j,hj⟩ := hrange ▸ hw n
        apply le_of_not_gt
        intro h
        exact hnot (Set.mem_iUnion.mpr ⟨max i j, i, le_max_left _ _, j, le_max_right _ _, hi ▸ hj ▸ h⟩)
      apply hS
      intro f hf
      have h := hbound _ _ (hopt S).1 hf
      dsimp [V] at h
      change unsupLoss hinge D ρ 1 (fhat S) ≤ unsupLoss hinge D ρ 1 f + T S
      linarith [(hopt S).2 f hf]
  · have hempty : (Set.univ : Set (Fin M → Z)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro S _
      obtain ⟨v,hv,_⟩ := hdense _ (hopt S).1
      exact hne ⟨_,hv 0⟩
    exact le_trans (measure_mono (Set.subset_univ _)) (by rw [hempty, measure_empty]; exact bot_le)

end ContrastiveUnsupervised
end

open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

theorem _root_.solution :
    ∃ K : ℝ, ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d : ℕ}
      (D : C → Measure X) (ρ : C → ℝ), IsLatentClassModel D ρ → collisionProb ρ < 1 →
      ∀ (hinge : Bool) (R : ℝ), 0 < R →
      ∀ (F : Set (X → Rep d)), (∀ f ∈ F, IsBoundedRep f R) → IsPointwiseSeparable F →
      ∀ (M : ℕ), 1 ≤ M →
      ∀ (fhat : (Fin M → X × X × (Fin 1 → X)) → X → Rep d),
        (∀ S, fhat S ∈ F ∧ ∀ f ∈ F, empUnsupLoss hinge 1 (fhat S) S ≤ empUnsupLoss hinge 1 f S) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        sampleMeasure D ρ 1 M {S | ¬ ∀ f ∈ F,
            avgMeanSupLoss (stdLoss hinge) D ρ 1 (fhat S) ≤
              1 / (1 - collisionProb ρ) * (unsupLoss hinge D ρ 1 f - collisionProb ρ) +
                1 / (1 - collisionProb ρ) * genError K R 1 M (rademacherAvg F S) δ} ≤
          ENNReal.ofReal δ := by
  have htransfer (τ a u v e : ℝ) (hτ : τ < 1)
      (ha : a ≤ (u-τ)/(1-τ)) (hu : u ≤ v+e) :
      a ≤ 1/(1-τ)*(v-τ) + 1/(1-τ)*e := by
    calc
      a ≤ (u-τ)/(1-τ) := ha
      _ ≤ (v+e-τ)/(1-τ) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  obtain ⟨K, hK⟩ := aetherSampleGuarantee.{u,v}
  refine ⟨K, ?_⟩
  intro X _ C _ d D ρ hDρ hτ hinge R hR F hF hsep M hM fhat hopt δ hδ hδ'
  have hb := hK D ρ hDρ hinge R hR F hF hsep M hM fhat hopt δ hδ hδ'
  refine (measure_mono ?_).trans hb
  intro S hbad good
  apply hbad
  intro f hf
  exact htransfer _ _ _ _ _ hτ
    (aetherMeanClassifier D ρ hDρ hτ hinge (fhat S) R (hF _ (hopt S).1))
    (good f hf)

end ContrastiveUnsupervised
