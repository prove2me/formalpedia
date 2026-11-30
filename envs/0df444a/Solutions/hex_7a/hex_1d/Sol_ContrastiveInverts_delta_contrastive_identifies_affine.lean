-- Prove2me | solution 1 for ContrastiveInverts.delta_contrastive_identifies_affine
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:40:10.840395+00:00
-- url     : https://prove2.me/submissions/da5b1865-1333-42e9-b683-676c368ecfd0

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N K : ℕ} (hNK : N ≤ K) (Z : Set (Vec N))
    (hZ : IsConvexBody Z) (τ : ℝ) (hτ : 0 < τ)
    (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ)
    (X : Set (Vec K)) (g : Vec N → Vec K) (hgX : ∀ z ∈ Z, g z ∈ X) (hg_inj : Set.InjOn g Z)
    (hg_diff : DifferentiableOn ℝ g Z)
    (F : Set (Vec K → Vec N))
    (hF : ∀ f' ∈ F, (∀ x ∈ X, f' x ∈ Z) ∧ AEMeasurable (f' ∘ g) (volume.restrict Z))
    (hflex : ∃ f₀ ∈ F, ∀ z ∈ Z, ∀ z' ∈ Z,
      bodyModelCond τ δ Z (f₀ ∘ g) z z' = expCond 1 δ Z z z')
    (f : Vec K → Vec N) (hfF : f ∈ F) (hf_diff : DifferentiableOn ℝ f X)
    (hmin : ∀ f' ∈ F,
      deltaInfoNCELimit 1 δ τ δ Z (f ∘ g) ≤ deltaInfoNCELimit 1 δ τ δ Z (f' ∘ g)) :
    ∃ A : Vec N ≃ᵃ[ℝ] Vec N, ∀ z ∈ Z, f (g z) = A z := by
  revert N K hNK Z hZ τ hτ δ hδ X g hgX hg_inj hg_diff F hF hflex f hfF hf_diff hmin
  have metricFacts {N : ℕ} (δ : Vec N → Vec N → ℝ) (ν : Vec N → ℝ) (j : ℝ → ℝ)
      (hn : IsNormFn ν) (hj : IsReparam j) (hd : ∀ x y, δ x y = j (ν (x-y))) :
      (∀ x, ν (-x) = ν x) ∧ ν 0 = 0 ∧ (∀ x, 0 ≤ ν x) ∧ Continuous ν ∧
      Continuous (fun p : Vec N × Vec N => δ p.1 p.2) ∧ (∀ x y, δ x y = δ y x) := by
    clear * - hd hn hj
    have nneg (x : Vec N) : ν (-x) = ν x := by simpa using hn.smul (-1) x
    have nz := (hn.eq_zero_iff 0).2 rfl
    have nn (x : Vec N) : 0 ≤ ν x := by
      have hh := hn.add_le x (-x)
      rw [add_neg_cancel, nz, nneg] at hh
      linarith only [hh]
    have cv : ConvexOn ℝ Set.univ ν := by
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb hab
      simpa [hn.smul, abs_of_nonneg ha, abs_of_nonneg hb] using hn.add_le (a • x) (b • y)
    have cn : Continuous ν := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
    have cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2) := by
      simp only [hd]
      apply ContinuousOn.comp_continuous hj.2.1 (cn.comp (continuous_fst.sub continuous_snd))
      exact fun x => nn _
    have sym (x y : Vec N) : δ x y = δ y x := by rw [hd, hd, ← neg_sub x y, nneg]
    exact ⟨nneg,nz,nn,cn,cd,sym⟩
  have iidLimit {E : Type} [MeasurableSpace E] (P : Measure (E × E)) (q : Measure E)
      [IsProbabilityMeasure P] [IsProbabilityMeasure q] (X : E → E → ℝ)
      (joint : Measurable (fun p : E × E => X p.1 p.2)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (bd : ∀ y x, X y x ∈ Set.Icc a b) :
      (∀ z, 0 < ∫ x, X z x ∂q) ∧
      Integrable (fun p : E × E => -Real.log (X p.1 p.2) + Real.log (∫ x, X p.1 x ∂q)) P ∧
      Tendsto (fun M : ℕ => (∫ w : (E × E) × (Fin M → E),
        -Real.log (X w.1.1 w.1.2 / (X w.1.1 w.1.2 + ∑ i, X w.1.1 (w.2 i)))
        ∂P.prod (Measure.pi fun _ : Fin M => q)) - Real.log M) atTop
        (𝓝 (∫ p : E × E, -Real.log (X p.1 p.2) + Real.log (∫ x, X p.1 x ∂q) ∂P)) := by
    clear * - P q X joint a b ha hb bd
    classical
    let W := Measure.infinitePi fun _ : ℕ => q
    let μ := P.prod W
    let U (y : E) := ∫ x, X y x ∂q
    let L (p : E × E) := -Real.log (X p.1 p.2) + Real.log (U p.1)
    have mx (y : E) : Measurable (X y) := joint.comp (measurable_const.prodMk measurable_id)
    have ix (y : E) := (memLp_of_bounded (ae_of_all q (bd y)) (mx y).aestronglyMeasurable 1).integrable (by simp)
    have ub (y : E) : U y ∈ Set.Icc a b := by
      constructor
      · simpa [U] using integral_mono (integrable_const (μ := q) a) (ix y) (fun x => (bd y x).1)
      · simpa [U] using integral_mono (ix y) (integrable_const (μ := q) b) (fun x => (bd y x).2)
    have mU : Measurable U := joint.stronglyMeasurable.integral_prod_right'.measurable
    let C := max |Real.log a| |Real.log b|
    have logBound {t : ℝ} (ht : t ∈ Set.Icc a b) : |Real.log t| ≤ C :=
      abs_le_max_abs_abs (Real.log_le_log ha ht.1) (Real.log_le_log (ha.trans_le ht.1) ht.2)
    have base : Integrable L P := by
      apply Integrable.of_bound (joint.log.neg.add (mU.comp measurable_fst).log).aestronglyMeasurable (C+C)
      exact ae_of_all _ fun p => (abs_add_le _ _).trans
        (add_le_add ((abs_neg _).trans_le (logBound (bd _ _))) (logBound (ub _)))
    refine ⟨fun z => ha.trans_le (ub z).1,base,?_⟩
    let Y (n : ℕ) (w : ((E × E) × (ℕ → E))) := X w.1.1 (w.2 n)
    let T (M : ℕ) (w : ((E × E) × (ℕ → E))) := (X w.1.1 w.1.2 + ∑ n ∈ Finset.range M, Y n w) / M
    let G (M : ℕ) (w : ((E × E) × (ℕ → E))) := -Real.log (X w.1.1 w.1.2) + Real.log (T M w)
    have mY (n : ℕ) : Measurable (Y n) := by
      have c : Measurable (fun w : (E × E) × (ℕ → E) => (w.1.1, w.2 n)) := by fun_prop
      exact joint.comp c
    have mT (M : ℕ) : Measurable (T M) :=
      ((joint.comp measurable_fst).add (Finset.measurable_sum _ fun n _ => mY n)).div_const _
    have mG (M : ℕ) : Measurable (G M) := (joint.comp measurable_fst).log.neg.add (mT M).log
    have pt (p : E × E) : ∀ᵐ ω ∂W, Tendsto (fun M => T M (p,ω)) atTop (𝓝 (U p.1)) := by
      have mp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => q) i
      have ind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => q) (X := fun _ => X p.1) (fun _ => mx _)
      have law := ProbabilityTheory.strong_law_ae_real (fun n (ω : ℕ → E) => X p.1 (ω n))
        ((mp 0).integrable_comp_of_integrable (ix p.1)) (fun i j hij => ind.indepFun hij)
        (fun i => ((mp i).hasLaw.identDistrib (mp 0).hasLaw).comp (mx p.1))
      have mean := (mp 0).hasLaw.integral_comp (mx p.1).aestronglyMeasurable
      change (∫ ω, X p.1 (ω 0) ∂W) = U p.1 at mean
      filter_upwards [law] with ω hw
      rw [mean] at hw
      have zero : Tendsto (fun M : ℕ => X p.1 p.2 / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [T, Y, add_div, Function.comp_def, zero_add] using zero.add hw
    have aeT : ∀ᵐ w ∂μ, Tendsto (fun M => T M w) atTop (𝓝 (U w.1.1)) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun mT (mU.comp (measurable_fst.comp measurable_fst)))).mpr (ae_of_all _ pt)
    have aeG : ∀ᵐ w ∂μ, Tendsto (fun M => G M w) atTop (𝓝 (L w.1)) :=
      aeT.mono fun w hw => tendsto_const_nhds.add (hw.log (ha.trans_le (ub w.1.1).1).ne')
    let D := C + max |Real.log a| |Real.log (2*b)|
    have bound (M : ℕ) (hm : 1 ≤ M) (w : ((E × E) × (ℕ → E))) : ‖G M w‖ ≤ D := by
      have m1 : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hm
      have m0 := zero_lt_one.trans_le m1
      have lo : M*a ≤ ∑ i ∈ Finset.range M, Y i w := by
        simpa using Finset.sum_le_sum (s := Finset.range M) (fun i _ => (bd w.1.1 (w.2 i)).1)
      have hi : ∑ i ∈ Finset.range M, Y i w ≤ M*b := by
        simpa using Finset.sum_le_sum (s := Finset.range M) (fun i _ => (bd w.1.1 (w.2 i)).2)
      have tb : T M w ∈ Set.Icc a (2*b) := by
        exact ⟨(le_div_iff₀ m0).mpr (by linarith only [ha,(bd w.1.1 w.1.2).1,lo]),
          (div_le_iff₀ m0).mpr (by linarith only [(bd w.1.1 w.1.2).2,hi,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
      exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le (logBound (bd _ _)))
        (abs_le_max_abs_abs (Real.log_le_log ha tb.1) (Real.log_le_log (ha.trans_le tb.1) tb.2)))
    have dct := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => D)
      (.of_forall fun M => (mG M).aestronglyMeasurable)
      ((eventually_ge_atTop 1).mono fun M hM => ae_of_all _ (bound M hM)) (integrable_const _) aeG
    have lim : Tendsto (fun M => ∫ w, G M w ∂μ) atTop (𝓝 (∫ p, L p ∂P)) := by
      simpa [μ, integral_fun_fst] using dct
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 1] with M hM
    let r : (ℕ → E) → (Fin M → E) := fun ω i => ω i
    have pr : MeasurePreserving r W (Measure.pi fun _ : Fin M => q) := by
      refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply i.val, ?_⟩
      exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => q) (Fin.val_injective (n := M))).trans (Measure.infinitePi_eq_pi _)
    let B (w : (E × E) × (Fin M → E)) := -Real.log (X w.1.1 w.1.2 / (X w.1.1 w.1.2 + ∑ i, X w.1.1 (w.2 i)))
    have mB : Measurable B := by
      apply Measurable.neg
      apply Measurable.log
      apply Measurable.div (joint.comp measurable_fst)
      apply Measurable.add (joint.comp measurable_fst)
      apply Finset.measurable_sum
      intro i _
      have c : Measurable (fun w : (E × E) × (Fin M → E) => (w.1.1, w.2 i)) := by fun_prop
      exact joint.comp c
    have tr := ((MeasurePreserving.id P).prod pr).hasLaw.integral_comp mB.aestronglyMeasurable
    change _ = (∫ w, B w ∂P.prod (Measure.pi fun _ : Fin M => q)) - Real.log M
    rw [← tr]
    have ig := Integrable.of_bound (mG M).aestronglyMeasurable D (ae_of_all μ (bound M hM))
    apply (eq_sub_iff_add_eq).mpr
    calc
      _ = ∫ w, G M w + Real.log M ∂μ := by
        rw [integral_add ig (integrable_const _)]
        simp <;> rfl
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with w
        change -Real.log (X w.1.1 w.1.2) + Real.log ((X w.1.1 w.1.2 +
          ∑ n ∈ Finset.range M, Y n w) / M) + Real.log M = -Real.log (X w.1.1 w.1.2 /
          (X w.1.1 w.1.2 + ∑ i : Fin M, Y i w))
        rw [Fin.sum_univ_eq_sum_range (fun i => Y i w)]
        have pos := ha.trans_le (bd w.1.1 w.1.2).1
        have ps := add_pos_of_pos_of_nonneg pos (Finset.sum_nonneg (s := Finset.range M) fun i _ => (ha.trans_le (bd w.1.1 (w.2 i)).1).le)
        have pm : 0 < (M:ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr hM)
        rw [Real.log_div ps.ne' pm.ne', Real.log_div pos.ne' ps.ne']
        ring
  have limitLaw {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ) (hτ : 0 < τ)
      (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ) (k : Vec N → Vec N)
      (hf : Set.MapsTo k Z Z) (hmeas : AEMeasurable k (volume.restrict Z)) :
      deltaInfoNCELimit lam δ τ δ Z k + Real.log (bodyVolume Z) =
        bodyCrossEntropy lam δ τ δ Z k := by
    clear * - hZ hτ hδ k hf hmeas metricFacts iidLimit
    classical
    obtain ⟨ν,j,hn,hj,hd⟩ := hδ
    obtain ⟨nneg,nz,nn,cn,cd,sym⟩ := metricFacts δ ν j hn hj hd
    have bounded := (hZ.2.1.prod hZ.2.1).bddAbove_image cd.continuousOn
    obtain ⟨B,hB⟩ := bounded
    have lower (x y : Vec N) : 0 ≤ δ x y := by
      rw [hd]
      exact hj.1.1 (nn _)
    have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
    let _ : IsFiniteMeasure (volume.restrict Z) := ⟨by simpa using hZ.2.1.measure_lt_top (μ := volume)⟩
    let _ : IsProbabilityMeasure (bodyUnif Z) := ⟨by simpa [bodyUnif] using ENNReal.inv_mul_cancel mass.ne' (hZ.2.1.measure_ne_top (μ := volume))⟩
    let V (p : Vec N × Vec N) := Real.exp (-lam * δ p.1 p.2)
    have mv : Continuous V := (continuous_const.mul cd).rexp
    have iv (z : Vec N) : Integrable (fun w => V (z,w)) (volume.restrict Z) :=
      (mv.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hZ.2.1
    have cvp (z : Vec N) : 0 < expConst lam δ Z z := by
      change 0 < ∫ w in Z, V (z,w)
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (iv z)]
      simpa [Function.support, V, (Real.exp_pos _).ne'] using mass
    have mc : Measurable (expConst lam δ Z) := mv.stronglyMeasurable.integral_prod_right'.measurable
    let d (p : Vec N × Vec N) := expCond lam δ Z p.1 p.2
    have de (z w : Vec N) : d (z,w) = V (z,w) / expConst lam δ Z z := by simp only [d,expCond,V,sym w z]
    have md : Measurable d := (mv.measurable.comp measurable_swap).div (mc.comp measurable_fst)
    have dn (z : Vec N) : ∫⁻ w, ENNReal.ofReal (d (z,w)) ∂volume.restrict Z = 1 := by
      simp only [de]
      rw [← ofReal_integral_eq_lintegral_ofReal ((iv z).div_const _) (ae_of_all _ fun w => (div_pos (Real.exp_pos _) (cvp z)).le)]
      change ENNReal.ofReal (∫ w in Z, V (z,w) / expConst lam δ Z z) = 1
      rw [integral_div, show (∫ w in Z, V (z,w)) = expConst lam δ Z z from rfl, div_self (cvp z).ne', ENNReal.ofReal_one]
    let P := bodyPosPairLaw lam δ Z
    let _ : IsProbabilityMeasure P := ⟨by
      change ((bodyUnif Z).prod (volume.restrict Z)).withDensity _ Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ md.ennreal_ofReal.aemeasurable]
      simpa only [dn, lintegral_const, measure_univ, mul_one]⟩
    obtain ⟨v,hv⟩ := hZ.2.2.mono interior_subset
    let F (z : Vec N) := if hmeas.mk k z ∈ Z then hmeas.mk k z else v
    have mf : Measurable F := Measurable.ite (hmeas.measurable_mk hZ.2.1.measurableSet) hmeas.measurable_mk measurable_const
    have fr (z) : F z ∈ Z := by dsimp [F]; split <;> assumption
    have eV : k =ᵐ[volume.restrict Z] F := by
      filter_upwards [hmeas.ae_eq_mk, ae_restrict_mem hZ.2.1.measurableSet] with z he hz
      have hm : hmeas.mk k z ∈ Z := he ▸ hf hz
      exact he.trans (if_pos hm).symm
    have eU : k =ᵐ[bodyUnif Z] F := Measure.ae_smul_measure eV _
    have eP : ∀ᵐ p ∂P, k p.1 = F p.1 ∧ k p.2 = F p.2 :=
      (withDensity_absolutelyContinuous _ _).ae_le ((Measure.quasiMeasurePreserving_fst.ae eU).and (Measure.quasiMeasurePreserving_snd.ae eV))
    have eqLoss (M : ℕ) : deltaInfoNCE lam δ τ δ Z k M = deltaInfoNCE lam δ τ δ Z F M := by
      unfold deltaInfoNCE
      apply integral_congr_ae
      have ec : ∀ᵐ z ∂Measure.pi (fun _ : Fin M => bodyUnif Z), ∀ i, k (z i) = F (z i) :=
        ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin M => bodyUnif Z) i).quasiMeasurePreserving.ae eU
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae eP, Measure.quasiMeasurePreserving_snd.ae ec] with w hp hn
      simp only [hp.1,hp.2,hn]
    have bound (y x : Vec N) : |-δ (F y) (F x)| ≤ B := by
      rw [abs_neg,abs_of_nonneg (lower _ _)]
      exact hB ⟨(F y,F x),⟨fr y,fr x⟩,rfl⟩
    let X (y x : Vec N) := Real.exp (-δ (F y) (F x)/τ)
    let a := Real.exp (-(B)/τ)
    let b := Real.exp (B/τ)
    have bd (y x : Vec N) : X y x ∈ Set.Icc a b := by
      exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).1 hτ.le),
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).2 hτ.le)⟩
    have joint : Measurable (fun p : Vec N × Vec N => X p.1 p.2) :=
      ((cd.measurable.comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))).neg.div_const τ).exp
    let U (y : Vec N) := ∫ x, X y x ∂(bodyUnif Z)
    let L (p : Vec N × Vec N) := -(-δ (F p.1) (F p.2) / τ) + Real.log (U p.1)
    have ha : 0 < a := Real.exp_pos _
    have aux := iidLimit P (bodyUnif Z) X joint a b ha (Real.exp_pos _) bd
    have base : Integrable L P := by simpa only [X, Real.log_exp] using aux.2.1
    have limB : Tendsto (fun M : ℕ => deltaInfoNCE lam δ τ δ Z F M - Real.log M) atTop
        (𝓝 (∫ p, L p ∂P)) := by simpa only [deltaInfoNCE, P, L, U, X, Real.log_exp] using aux.2.2
    have vol : 0 < bodyVolume Z := ENNReal.toReal_pos mass.ne' (hZ.2.1.measure_ne_top (μ := volume))
    have partition (z : Vec N) (hz : k z = F z) :
        bodyModelConst τ δ Z k z = bodyVolume Z * U z := by
      unfold U bodyUnif
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      change _ = bodyVolume Z * ((bodyVolume Z)⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ vol.ne', one_mul]
      unfold bodyModelConst
      apply integral_congr_ae
      filter_upwards [eV] with w hw
      rw [hw,hz,sym]
    let H (p : Vec N × Vec N) := L p + Real.log (bodyVolume Z)
    have ih : Integrable H P := base.add (integrable_const _)
    have he (z w : Vec N) (hz : k z = F z) (hw : k w = F w) :
        H (z,w) = -Real.log (bodyModelCond τ δ Z k z w) := by
      have up := aux.1 z
      unfold bodyModelCond
      rw [partition z hz, Real.log_div (Real.exp_pos _).ne' (mul_pos vol up).ne',
        Real.log_exp, Real.log_mul vol.ne' up.ne', hw,hz,sym (F w) (F z)]
      dsimp only [H,L]
      ring
    let ρ := (bodyUnif Z).prod (volume.restrict Z)
    have ft : ∀ᵐ p ∂ρ, ENNReal.ofReal (d p) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have iw := (integrable_withDensity_iff_integrable_smul' md.ennreal_ofReal ft).mp ih
    have idCE : (∫ p, L p ∂P) + Real.log (bodyVolume Z) =
        bodyCrossEntropy lam δ τ δ Z k := by
      calc
        _ = ∫ p, H p ∂P := by simp [H, integral_add base (integrable_const _)]
        _ = ∫ p, (ENNReal.ofReal (d p)).toReal • H p ∂ρ :=
          integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal ft H
        _ = _ := by
          rw [integral_prod _ iw]
          unfold bodyCrossEntropy bodyCondCrossEntropy
          apply integral_congr_ae
          filter_upwards [eU] with z hz
          apply integral_congr_ae
          filter_upwards [eV] with w hw
          have dp : 0 ≤ d (z,w) := by rw [de]; exact (div_pos (Real.exp_pos _) (cvp z)).le
          rw [ENNReal.toReal_ofReal dp, he z w hz hw, smul_eq_mul]
    rw [← idCE]
    unfold deltaInfoNCELimit
    simp only [eqLoss, limB.limUnder_eq]
  have center_fixed {N : ℕ} {ν : Vec N → ℝ} (hn : IsNormFn ν) (nn : ∀ x, 0 ≤ ν x)
      (nneg : ∀ x, ν (-x) = ν x) (S : Set (Vec N)) (m : Vec N) (hm : m ∈ S)
      (reflects : ∀ x ∈ S, m + (m - x) ∈ S)
      (bounded : ∃ C : ℝ, ∀ x ∈ S, ν (x-m) ≤ C) :
      ∀ e : S ≃ S, (∀ x y : S, ν ((e x : Vec N) - e y) = ν ((x : Vec N) - y)) →
      (e ⟨m,hm⟩ : Vec N) = m := by
    clear * - hn nn nneg hm reflects bounded
    classical
    let o : S := ⟨m, hm⟩
    let R : S → S := fun x => ⟨m + (m - x), reflects _ x.property⟩
    have inv : Function.Involutive R := by
      intro x
      apply Subtype.ext
      change m + (m - (m + (m - x))) = x
      abel
    let r := inv.toPerm R
    let G := {e : S ≃ S // ∀ x y : S, ν ((e x : Vec N) - e y) = ν ((x : Vec N) - y)}
    let disp := fun e : G => ν ((e.val o : Vec N) - m)
    have bd : BddAbove (Set.range disp) := by
      obtain ⟨C,hC⟩ := bounded
      exact ⟨C, Set.forall_mem_range.mpr fun e => hC _ (e.val o).property⟩
    let _ : Nonempty G := ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩
    have double (e : G) : ∃ t : G, disp t = 2 * disp e := by
      let q := (e.val.trans r).trans e.val.symm
      have qi (x y : S) : ν ((q x : Vec N) - q y) = ν ((x : Vec N) - y) := by
        rw [← e.property (q x) (q y)]
        simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
        change ν ((m + (m - e.val x)) - (m + (m - e.val y))) = _
        rw [show (m + (m - (e.val x : Vec N))) - (m + (m - e.val y)) = -((e.val x : Vec N) - e.val y) by abel, nneg, e.property]
      refine ⟨⟨q,qi⟩, ?_⟩
      change ν ((q o : Vec N) - o) = 2 * ν ((e.val o : Vec N) - m)
      rw [← e.property (q o) o]
      simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
      change ν (m + (m - (e.val o : Vec N)) - e.val o) = _
      rw [show m + (m - (e.val o : Vec N)) - e.val o = -((2 : ℝ) • ((e.val o : Vec N) - m)) by rw [two_smul]; abel, nneg, hn.smul]
      norm_num
    have hsup : (⨆ e : G, disp e) ≤ (⨆ e : G, disp e) / 2 := by
      apply ciSup_le
      intro e
      obtain ⟨t, ht⟩ := double e
      have ht' := le_ciSup bd t
      linarith only [ht,ht']
    intro e he
    have hh := le_ciSup bd (⟨e,he⟩ : G)
    have hz : disp ⟨e,he⟩ = 0 := le_antisymm (by linarith only [hh,hsup]) (nn _)
    exact sub_eq_zero.mp ((hn.eq_zero_iff _).mp hz)
  have conditionalScale {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ)
      (hτ : 0 < τ) (δ : Vec N → Vec N → ℝ) (cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2))
      (sym : ∀ x y, δ x y = δ y x) (diag : ∀ x, δ x x = 0)
      (h k : Vec N → Vec N) (hc : ContinuousOn h Z)
      (he : ∀ z ∈ Z, ∀ w ∈ Z, bodyModelCond τ δ Z k z w = expCond lam δ Z z w)
      (optimal : bodyCrossEntropy lam δ τ δ Z h ≤ bodyCrossEntropy lam δ τ δ Z k)
      (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) : δ (h w) (h z) = (lam * τ) * δ w z := by
    clear * - hZ hc cd diag sym optimal he hτ hz hw
    classical
    have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
    have hs := hZ.2.1.measurableSet
    have ci (k : Vec N → Vec N → ℝ)
        (ck : Continuous (fun p : Z × Z => k p.1 p.2)) :
        ContinuousOn (fun z => ∫ w in Z, k z w) Z := by
      let μ : Measure Z := Measure.comap Subtype.val volume
      let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.2.1
      let _ : IsFiniteMeasure μ := ⟨by
        change Measure.comap Subtype.val volume Set.univ < ⊤
        rw [(MeasurableEmbedding.subtype_coe hs).comap_apply]
        simpa using hZ.2.1.measure_lt_top (μ := volume)⟩
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun z : Z => ∫ w in Z, k z w)
      simp_rw [← integral_subtype_comap hs]
      apply continuousOn_univ.mp
      apply continuousOn_integral_of_compact_support (μ := μ) (k := Set.univ) isCompact_univ
      · exact ck.continuousOn
      · simp
    have ch : Continuous (fun z : Z => h z) := continuousOn_iff_continuous_restrict.mp hc
    have cδ : Continuous (fun p : Z × Z => δ p.2 p.1) :=
      cd.comp ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
    have cδh : Continuous (fun p : Z × Z => δ (h p.2) (h p.1)) :=
      cd.comp ((ch.comp continuous_snd).prodMk (ch.comp continuous_fst))
    let a := expConst lam δ Z
    let b := bodyModelConst τ δ Z h
    have ca : ContinuousOn a Z := ci _ ((continuous_const.mul (cδ.comp continuous_swap)).rexp)
    have cb : ContinuousOn b Z := ci _ ((cδh.neg.div_const τ).rexp)
    have posint (k : Vec N → ℝ) (ck : ContinuousOn k Z) (pk : ∀ w, 0 < k w) : 0 < ∫ w in Z, k w := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (pk x).le) (ck.integrableOn_compact hZ.2.1)]
      simpa [Function.support, fun x => (pk x).ne'] using mass
    have ap (z : Vec N) : 0 < a z := posint _ ((continuous_const.mul (cd.comp (continuous_const.prodMk continuous_id))).rexp.continuousOn) (fun _ => Real.exp_pos _)
    have bp (z : Vec N) : 0 < b z := posint _ (((cd.continuousOn.comp (hc.prodMk continuousOn_const) (Set.mapsTo_univ _ _)).neg.div_const τ).rexp) (fun _ => Real.exp_pos _)
    let P := expCond lam δ Z
    let Q := bodyModelCond τ δ Z h
    have cp : Continuous (fun p : Z × Z => P p.1 p.2) := (continuous_const.mul cδ).rexp.div
      ((continuousOn_iff_continuous_restrict.mp ca).comp continuous_fst) (fun p => (ap p.1).ne')
    have cq : Continuous (fun p : Z × Z => Q p.1 p.2) := (cδh.neg.div_const τ).rexp.div
      ((continuousOn_iff_continuous_restrict.mp cb).comp continuous_fst) (fun p => (bp p.1).ne')
    have pp (z w) : 0 < P z w := div_pos (Real.exp_pos _) (ap z)
    have qp (z w) : 0 < Q z w := div_pos (Real.exp_pos _) (bp z)
    let L := fun z w => P z w * -Real.log (Q z w)
    let E := fun z w => P z w * -Real.log (P z w)
    have cL : Continuous (fun p : Z × Z => L p.1 p.2) := cp.mul ((cq.log fun p => (qp p.1 p.2).ne').neg)
    have cE : Continuous (fun p : Z × Z => E p.1 p.2) := cp.mul ((cp.log fun p => (pp p.1 p.2).ne').neg)
    have row (k : Vec N → Vec N → ℝ) (ck : Continuous (fun p : Z × Z => k p.1 p.2)) (z : Z) :
        IntegrableOn (k z) Z volume := by
      apply ContinuousOn.integrableOn_compact hZ.2.1
      apply continuousOn_iff_continuous_restrict.mpr
      exact ck.comp ((continuous_const (y := z)).prodMk continuous_id)
    let D := fun z w => L z w - E z w + (Q z w - P z w)
    have cD : Continuous (fun p : Z × Z => D p.1 p.2) := (cL.sub cE).add (cq.sub cp)
    have dpos (z w) (hne : Q z w ≠ P z w) : 0 < D z w := by
      have formula : D z w = P z w * ((Q z w / P z w - 1) - Real.log (Q z w / P z w)) := by
        dsimp only [D,L,E]
        rw [Real.log_div (qp z w).ne' (pp z w).ne']
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ (pp z w).ne']
        ring
      rw [formula]
      exact mul_pos (pp z w) (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos (qp z w) (pp z w)) (fun he => hne ((div_eq_one_iff_eq (pp z w).ne').1 he))))
    have dn (z w) : 0 ≤ D z w := by
      by_cases e : Q z w = P z w
      · simp [D,L,E,e]
      · exact (dpos z w e).le
    have ri (z : Z) : (∫ w in Z, D z w) = (∫ w in Z, L z w) - ∫ w in Z, E z w := by
      have ip : (∫ w in Z, P z w) = 1 := by
        change (∫ w in Z, Real.exp (-lam * δ w z) / a z) = 1
        rw [integral_div, show (∫ w in Z, Real.exp (-lam * δ w z)) = a z from
          setIntegral_congr_fun hs (fun w _ => by rw [sym w z]), div_self (ap z).ne']
      have iq : (∫ w in Z, Q z w) = 1 := by
        change (∫ w in Z, Real.exp (-δ (h w) (h z) / τ) / b z) = 1
        rw [integral_div]
        exact div_self (bp z).ne'
      change (∫ w in Z, (L z - E z) w + (Q z - P z) w) = _
      rw [integral_add ((row _ cL z).sub (row _ cE z)) ((row _ cq z).sub (row _ cp z))]
      simp only [Pi.sub_apply]
      rw [integral_sub (row _ cL z) (row _ cE z), integral_sub (row _ cq z) (row _ cp z), ip, iq]
      simp
    have opt : (∫ z in Z, ∫ w in Z, L z w) ≤ ∫ z in Z, ∫ w in Z, E z w := by
      unfold bodyCrossEntropy bodyUnif at optimal
      simp only [integral_smul_measure, smul_eq_mul] at optimal
      have pos : 0 < ((volume Z)⁻¹).toReal := ENNReal.toReal_pos (by simpa using hZ.2.1.measure_ne_top) (by simpa using mass.ne')
      apply (le_of_mul_le_mul_left optimal pos).trans_eq
      apply setIntegral_congr_fun hs
      intro z hz
      apply setIntegral_congr_fun hs
      intro w hw
      simp [E,P,he z hz w hw]
    have whole : (∫ z in Z, ∫ w in Z, D z w) = 0 := by
      apply le_antisymm _ (integral_nonneg fun z => integral_nonneg (dn z))
      rw [setIntegral_congr_fun (g := fun z => (∫ w in Z, L z w) - ∫ w in Z, E z w) hs (fun z hz => ri ⟨z,hz⟩),
        integral_sub ((ci _ cL).integrableOn_compact hZ.2.1) ((ci _ cE).integrableOn_compact hZ.2.1)]
      exact sub_nonpos.mpr opt
    have supp : Z ⊆ closure (interior Z) := by
      rw [hZ.1.closure_interior_eq_closure_of_nonempty_interior hZ.2.2]
      exact subset_closure
    have vanish (z) (hz : z ∈ Z) : (∫ w in Z, D z w) = 0 :=
      Measure.eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun z => integral_nonneg (dn z))
        ((ci _ cD).integrableOn_compact hZ.2.1)).mp whole) (ci _ cD) continuousOn_const supp hz
    have eq (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) : Q z w = P z w := by
      have cz : ContinuousOn (D z) Z := continuousOn_iff_continuous_restrict.mpr
        (cD.comp ((continuous_const (y := (⟨z,hz⟩ : Z))).prodMk continuous_id))
      have e := (integral_eq_zero_iff_of_nonneg (dn z) (row _ cD ⟨z,hz⟩)).mp (vanish z hz)
      by_contra hn
      exact (dpos z w hn).ne' (Measure.eqOn_of_ae_eq e cz continuousOn_const supp hw)
    have hab := eq z hz z hz
    change Real.exp (-δ (h z) (h z) / τ) / b z = Real.exp (-lam * δ z z) / a z at hab
    simp [diag] at hab
    have ba : b z = a z := by simpa using hab
    have e := eq z hz w hw
    change Real.exp (-δ (h w) (h z) / τ) / b z = Real.exp (-lam * δ w z) / a z at e
    rw [ba] at e
    have ee := Real.exp_injective ((div_left_inj' (ap z).ne').mp e)
    have e' := (div_eq_iff hτ.ne').mp ee
    linarith only [e']
  have extendFromMidpoints {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z)
      (h : Vec N → Vec N) (dh : DifferentiableOn ℝ h Z)
      (regular : ∀ x ∈ interior Z, Function.Injective (fderiv ℝ h x))
      (mid : ∀ x ∈ interior Z, ∀ᶠ y in 𝓝 x,
        h (x + (1/2 : ℝ) • (y-x)) = h x + (1/2 : ℝ) • (h y-h x)) :
      ∃ A : Vec N ≃ᵃ[ℝ] Vec N, ∀ z ∈ Z, h z = A z := by
    clear * - dh hZ regular mid
    classical
    have hc := dh.continuousOn
    have dhat {x : Vec N} (hx : x ∈ interior Z) : DifferentiableAt ℝ h x :=
      (dh x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
    let J := fderiv ℝ h
    have tangent (x v : Vec N) (hx : x ∈ interior Z) :
        HasDerivAt (fun t : ℝ => h (x + t • v)) (J x v) 0 := by
      have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hd' : HasFDerivAt h (J x) (x + (0 : ℝ) • v) := by simpa using (dhat hx).hasFDerivAt
      exact hd'.comp_hasDerivAt 0 line
    let aff (x y : Vec N) := J x y + (h x - J x x)
    have daff (x y : Vec N) : HasFDerivAt (aff x) (J x) y := (J x).hasFDerivAt.add_const _
    have locally (x : Vec N) (hx : x ∈ interior Z) : h =ᶠ[𝓝 x] aff x := by
      clear * - hx mid tangent
      obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (mid x hx)
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      let v := y-x
      let c := (1/2 : ℝ)
      have cpos : 0 < c := by norm_num [c]
      have clt : c < 1 := by norm_num [c]
      have bound (n : ℕ) : x + c^n • v ∈ Metric.ball x r := by
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg cpos.le _)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ cpos.le clt.le)) hy
      have iter (n : ℕ) : h (x + c^n • v) - h x = c^n • (h y - h x) := by
        induction n with
        | zero => simp [v]
        | succ n ih =>
          have step := hm (bound n)
          change h (x + c • ((x + c^n • v) - x)) = h x + c • (h (x + c^n • v) - h x) at step
          rw [add_sub_cancel_left, ih, smul_smul, smul_smul, ← pow_succ'] at step
          rw [step,add_sub_cancel_left]
      have seq := (tangent x v hx).tendsto_slope_zero_right.comp (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one cpos clt)
      have lim : Tendsto (fun _ : ℕ => h y - h x) atTop (𝓝 (J x v)) := by
        apply seq.congr
        intro n
        simp [Function.comp_apply,iter,smul_smul,cpos.ne']
      have key := tendsto_nhds_unique lim tendsto_const_nhds
      change J x (y-x) = h y - h x at key
      rw [map_sub] at key
      dsimp [aff]
      linear_combination (norm := abel) -key
    let _ : PreconnectedSpace (interior Z) := isPreconnected_iff_preconnectedSpace.mp hZ.1.interior.isPreconnected
    clear * - hZ h hc dh J daff locally regular
    have lc : IsLocallyConstant (fun z : interior Z => J z) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      have eqd := (locally z z.property).fderiv (𝕜 := ℝ)
      have ev : ∀ᶠ y in 𝓝 (z : Vec N), J y = J z := eqd.mono fun y eq => eq.trans (daff z y).fderiv
      exact continuous_subtype_val.continuousAt.tendsto ev
    obtain ⟨x,hx⟩ := hZ.2.2
    have same : Set.EqOn h (aff x) (interior Z) := by
      apply isOpen_interior.eqOn_of_fderiv_eq hZ.1.interior.isPreconnected (dh.mono interior_subset)
        (fun y _ => (daff x y).differentiableAt.differentiableWithinAt) _ hx
      · dsimp [aff]; abel
      · intro y hy
        rw [(daff x y).fderiv]
        exact lc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (⟨y,hy⟩ : interior Z)) (Set.mem_univ ⟨x,hx⟩)
    let e := LinearEquiv.ofInjectiveEndo (J x).toLinearMap (regular x hx)
    refine ⟨e.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (h x - J x x)), ?_⟩
    have supp : Z ⊆ closure (interior Z) := by
      rw [hZ.1.closure_interior_eq_closure_of_nonempty_interior hZ.2.2]
      exact subset_closure
    exact fun y hy => same.of_subset_closure hc
      (fun z _ => (daff x z).continuousAt.continuousWithinAt) interior_subset supp hy
  have affineLaw {N : ℕ} (Z : Set (Vec N)) (hZ : IsConvexBody Z) (lam τ : ℝ)
      (hlam : 0 < lam) (hτ : 0 < τ) (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ)
      (h k : Vec N → Vec N) (dh : DifferentiableOn ℝ h Z)
      (he : ∀ z ∈ Z, ∀ w ∈ Z, bodyModelCond τ δ Z k z w = expCond lam δ Z z w)
      (optimal : bodyCrossEntropy lam δ τ δ Z h ≤ bodyCrossEntropy lam δ τ δ Z k) :
      ∃ A : Vec N ≃ᵃ[ℝ] Vec N, ∀ z ∈ Z, h z = A z := by
    clear * - hZ hδ hτ hlam dh he optimal metricFacts conditionalScale center_fixed extendFromMidpoints
    classical
    obtain ⟨ν,j,hn,hj,hd⟩ := hδ
    obtain ⟨nneg,nz,nn,cn,cd,sym⟩ := metricFacts δ ν j hn hj hd
    have diag (x : Vec N) : δ x x = 0 := by simp [hd, nz, hj.2.2]
    have hc := dh.continuousOn
    have scale := conditionalScale Z hZ lam τ hτ δ cd sym diag h k hc he optimal
    have radii (x y u v : Vec N) (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
        (e : ν (x-y) = ν (u-v)) : ν (h x - h y) = ν (h u - h v) := by
      apply hj.1.injOn (nn _) (nn _)
      rw [← hd, ← hd, scale y hy x hx, scale v hv u hu, hd, hd, e]
    have dhat {x : Vec N} (hx : x ∈ interior Z) : DifferentiableAt ℝ h x :=
      (dh x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
    let J := fderiv ℝ h
    have tangent (x v : Vec N) (hx : x ∈ interior Z) :
        HasDerivAt (fun t : ℝ => h (x + t • v)) (J x v) 0 := by
      have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hd' : HasFDerivAt h (J x) (x + (0 : ℝ) • v) := by simpa using (dhat hx).hasFDerivAt
      exact hd'.comp_hasDerivAt 0 line
    have slopes (x v : Vec N) (hx : x ∈ interior Z) :
        Tendsto (fun t : ℝ => ν (t⁻¹ • (h (x + t • v) - h x))) (𝓝[≠] 0) (𝓝 (ν (J x v))) := by
      simpa [Function.comp_def] using cn.continuousAt.tendsto.comp (tangent x v hx).tendsto_slope_zero
    have deqr (x y v w : Vec N) (hx : x ∈ interior Z) (hy : y ∈ interior Z)
        (vw : ν v = ν w) : ν (J x v) = ν (J y w) := by
      have nearline (p u : Vec N) (hp : p ∈ interior Z) : ∀ᶠ t : ℝ in 𝓝[≠] 0, p + t • u ∈ Z := by
        have cont : Continuous (fun t : ℝ => p + t • u) := continuous_const.add (continuous_id.smul continuous_const)
        have nh : Z ∈ 𝓝 (p + (0 : ℝ) • u) := by simpa using mem_interior_iff_mem_nhds.mp hp
        exact (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) nh
      apply tendsto_nhds_unique (slopes x v hx)
      apply (slopes y w hy).congr'
      filter_upwards [nearline x v hx, nearline y w hy] with t tx ty
      rw [hn.smul, hn.smul, radii _ _ _ _ ty (interior_subset hy) tx (interior_subset hx) (by simp [hn.smul,vw])]
    have inj : Set.InjOn h Z := by
      intro x hx y hy e
      have eq0 := scale y hy x hx
      rw [e,diag] at eq0
      have dz : δ x y = 0 := (mul_eq_zero.mp eq0.symm).resolve_left (mul_pos hlam hτ).ne'
      have nv : ν (x - y) = 0 := hj.1.injOn (nn _) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (by rw [← hd, dz, hj.2.2])
      exact sub_eq_zero.mp ((hn.eq_zero_iff _).mp nv)
    have regular (x : Vec N) (hx : x ∈ interior Z) : Function.Injective (J x) := by
      apply (LinearMap.ker_eq_bot (f := (J x).toLinearMap)).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change J x v = 0 at hv
      by_contra hv0
      have vpos := lt_of_le_of_ne (nn v) (Ne.symm (mt (hn.eq_zero_iff v).mp hv0))
      have hall (y : Vec N) (hy : y ∈ interior Z) (w : Vec N) : J y w = 0 := by
        let u := (ν w / ν v) • v
        have hu : ν u = ν w := by
          dsimp [u]
          rw [hn.smul, abs_of_nonneg (div_nonneg (nn w) vpos.le), div_mul_cancel₀ _ vpos.ne']
        have key := deqr x y u w hx hy hu
        have eqv : ν (J y w) = 0 := by
          rw [← key]
          simp [u,hv,nz]
        exact (hn.eq_zero_iff _).mp eqv
      have const (y : Vec N) (hy : y ∈ interior Z) : h y = h x := by
        apply hZ.1.interior.is_const_of_fderivWithin_eq_zero (dh.mono interior_subset) _ hy hx
        intro z hz
        rw [fderivWithin_of_isOpen isOpen_interior hz]
        exact ContinuousLinearMap.ext (hall z hz)
      have cont : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
      have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • v ∈ interior Z :=
        (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by simpa using isOpen_interior.mem_nhds hx)
      obtain ⟨t,hb,ht⟩ := (near.and self_mem_nhdsWithin).exists
      have same := inj (interior_subset hb) (interior_subset hx) (const _ hb)
      have tv : t • v = 0 := by simpa using same
      exact (smul_eq_zero.mp tv).elim ht hv0
    have op (x : Vec N) (hx : x ∈ interior Z) : h '' Z ∈ 𝓝 (h x) := by
      let B := h '' (Z \ interior Z)
      have cbnd : IsClosed B := ((hZ.2.1.diff isOpen_interior).image_of_continuousOn (hc.mono Set.diff_subset)).isClosed
      have outside : h x ∉ B := by
        rintro ⟨z,⟨hz,hnz⟩,eqh⟩
        exact hnz ((inj hz (interior_subset hx) eqh) ▸ hx)
      obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp cbnd.isOpen_compl _ outside
      apply Metric.mem_nhds_iff.mpr
      refine ⟨r/2, by positivity, ?_⟩
      intro y hy
      have cy : ContinuousOn (fun z => ‖h z - y‖ ^ 2) Z := ((hc.sub continuousOn_const).norm).pow 2
      obtain ⟨z,hz,hminz⟩ := hZ.2.1.exists_isMinOn ⟨x,interior_subset hx⟩ cy
      have dd : dist (h z) y ≤ dist (h x) y := by
        have le := hminz (interior_subset hx)
        change ‖h z - y‖ ^ 2 ≤ ‖h x - y‖ ^ 2 at le
        simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp le
      have zz : z ∈ interior Z := by
        by_contra hbad
        have bd := hrB (show h z ∈ Metric.ball (h x) r by
          have tri := dist_triangle (h z) y (h x)
          rw [dist_comm (h x) y] at dd
          change dist y (h x) < r/2 at hy
          change dist (h z) (h x) < r
          linarith only [dd,hy,tri])
        exact bd ⟨z,⟨hz,hbad⟩,rfl⟩
      have dz := (dhat zz).hasFDerivAt.sub_const y
      have zero := (hminz.isLocalMin (mem_interior_iff_mem_nhds.mp zz)).hasFDerivAt_eq_zero dz.norm_sq
      obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (f := (J z).toLinearMap) (regular z zz) (h z - y)
      change J z v = h z - y at hv
      have ev := DFunLike.congr_fun zero v
      change 2 • inner ℝ (h z - y) (J z v) = (0 : ℝ) at ev
      rw [hv, real_inner_self_eq_norm_sq] at ev
      have hnz : ‖h z - y‖ = 0 := by simpa using ev
      exact ⟨z,hz,sub_eq_zero.mp (norm_eq_zero.mp hnz)⟩
    have rev (x y u v : Vec N) (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
        (e : ν (h x - h y) = ν (h u - h v)) : ν (x-y) = ν (u-v) := by
      apply hj.1.injOn (nn _) (nn _)
      rw [← hd, ← hd]
      apply mul_left_cancel₀ (mul_pos hlam hτ).ne'
      rw [← scale y hy x hx, ← scale v hv u hu, hd, hd, e]
    have mid (x : Vec N) (hx : x ∈ interior Z) :
        ∀ᶠ y in 𝓝 x, h (x + (1/2 : ℝ) • (y-x)) = h x + (1/2 : ℝ) • (h y-h x) := by
      clear * - hx hZ op dhat cn hn nn nz nneg rev inj center_fixed
      have zx := mem_interior_iff_mem_nhds.mp hx
      have cx : ContinuousAt h x := (dhat hx).continuousAt
      have reflSource : ContinuousAt (fun p : Vec N × Vec N => x + (p.1-p.2)) (x,x) := continuousAt_const.add (continuousAt_fst.sub continuousAt_snd)
      have reflTarget : ContinuousAt (fun p : Vec N × Vec N => h x + (h p.1-h p.2)) (x,x) := by
        apply ContinuousAt.add continuousAt_const
        apply ContinuousAt.sub
        · exact ContinuousAt.comp (g := h) (f := Prod.fst) (x := (x,x)) cx continuousAt_fst
        · exact ContinuousAt.comp (g := h) (f := Prod.snd) (x := (x,x)) cx continuousAt_snd
      have mask : {p : Vec N × Vec N | x + (p.1-p.2) ∈ Z ∧ h x + (h p.1-h p.2) ∈ h '' Z} ∈ 𝓝 (x,x) :=
        inter_mem (reflSource.tendsto (by simpa using zx)) (reflTarget.tendsto (by simpa using op x hx))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at mask
      obtain ⟨U,hU,V,hV,mask⟩ := mask
      obtain ⟨W,hWV,hWo,hxW⟩ := mem_nhds_iff.mp hV
      let bad := (fun z => ν (z-x)) '' (Z \ W)
      have closed : IsClosed bad := ((hZ.2.1.diff hWo).image (cn.comp (continuous_id.sub continuous_const))).isClosed
      have good : 0 ∉ bad := by
        rintro ⟨z,⟨_,hnz⟩,hz⟩
        exact hnz (sub_eq_zero.mp ((hn.eq_zero_iff _).mp hz) ▸ hxW)
      let m := fun y => x + (1/2 : ℝ) • (y-x)
      have cm : Continuous m := by dsimp [m]; fun_prop
      have small := (cn.comp (cm.sub (continuous_const (y := x)))).continuousAt (x := x) |>.tendsto
      have small' : ∀ᶠ y in 𝓝 x, ν (m y - x) ∉ bad := small (by simpa [m,nz] using closed.isOpen_compl.mem_nhds good)
      have mz : ∀ᶠ y in 𝓝 x, m y ∈ Z := cm.continuousAt.tendsto (by simpa [m] using zx)
      filter_upwards [small',hU,zx,mz] with y hybad hyU hy hym
      let S := {z : Vec N | z ∈ Z ∧ ν (z-x) = ν (m y-x) ∧ ν (z-y) = ν (m y-x)}
      have refl (z : Vec N) (hz : z ∈ S) : x + (y-z) ∈ Z ∧ h x + (h y-h z) ∈ h '' Z := by
        have zz : z ∈ W := by
          by_contra hnz
          exact hybad ⟨z,⟨hz.1,hnz⟩,hz.2.1⟩
        exact mask (show (y,z) ∈ U ×ˢ V from ⟨hyU,hWV zz⟩)
      have mm : m y + m y = x+y := by dsimp [m]; module
      have sm : m y ∈ S := ⟨hym,rfl,by rw [show m y - y = -(m y - x) by linear_combination (norm := abel) mm, nneg]⟩
      have distRef (a b c : Vec N) : ν (a + (b-c) - a) = ν (c-b) := by
        rw [show a + (b-c) - a = -(c-b) by abel, nneg]
      have distRef' (a b c : Vec N) : ν (a + (b-c) - b) = ν (c-a) := by
        rw [show a + (b-c) - b = -(c-a) by abel, nneg]
      have sr (z : Vec N) (hz : z ∈ S) : m y + (m y-z) ∈ S := by
        rw [show m y + (m y-z) = x + (y-z) by rw [← add_sub_assoc,mm]; abel]
        exact ⟨(refl z hz).1,(distRef x y z).trans hz.2.2,(distRef' x y z).trans hz.2.1⟩
      have lift (z : S) : ∃ u : S, h u = h x + (h y-h z) := by
        obtain ⟨u,hu,heu⟩ := (refl z z.property).2
        have u1 := rev u x z y hu (interior_subset hx) z.property.1 hy (by rw [heu,distRef])
        have u2 := rev u y z x hu hy z.property.1 (interior_subset hx) (by rw [heu,distRef'])
        exact ⟨⟨u,hu,u1.trans z.property.2.2,u2.trans z.property.2.1⟩,heu⟩
      choose R hR using lift
      have invol : Function.Involutive R := by
        intro z
        apply Subtype.ext
        apply inj (R (R z)).property.1 z.property.1
        rw [hR,hR]
        abel
      let e := invol.toPerm R
      have iso (z w : S) : ν ((e z : Vec N) - e w) = ν ((z : Vec N) - w) := by
        apply rev _ _ _ _ (e z).property.1 (e w).property.1 z.property.1 w.property.1
        change ν (h (R z) - h (R w)) = _
        rw [hR,hR,show h x + (h y - h z) - (h x + (h y - h w)) = -(h z-h w) by abel,nneg]
      have bounded : ∃ C, ∀ z ∈ S, ν (z-m y) ≤ C := by
        refine ⟨ν (m y-x) + ν (x-m y), fun z hz => ?_⟩
        calc
          ν (z-m y) = ν ((z-x)+(x-m y)) := by congr 1; abel
          _ ≤ _ := (hn.add_le _ _).trans_eq (by rw [hz.2.1])
      have fixed := center_fixed hn nn nneg S (m y) sm sr bounded e iso
      have eqh := hR (⟨m y,sm⟩ : S)
      change (R ⟨m y,sm⟩ : Vec N) = m y at fixed
      rw [fixed] at eqh
      change h (m y) = h x + (h y - h (m y)) at eqh
      change h (m y) = _
      have sum : h (m y) + h (m y) = h x + h y := by linear_combination (norm := abel) eqh
      calc
        h (m y) = (1/2 : ℝ) • (h (m y) + h (m y)) := by module
        _ = _ := by rw [sum]; module
    exact extendFromMidpoints Z hZ h dh regular mid
  intro N K hNK Z hZ τ hτ δ hδ X g hgX hg_inj hg_diff F hF hflex f hfF hf_diff hmin
  classical
  have val (u) (hu : u ∈ F) := limitLaw Z hZ 1 τ hτ δ hδ (u ∘ g)
    (fun z hz => (hF u hu).1 _ (hgX z hz)) (hF u hu).2
  obtain ⟨u,hu,he⟩ := hflex
  apply affineLaw Z hZ 1 τ zero_lt_one hτ δ hδ (f ∘ g) (u ∘ g) (hf_diff.comp hg_diff hgX) he
  linarith only [hmin u hu, val f hfF, val u hu]

end ContrastiveInverts
