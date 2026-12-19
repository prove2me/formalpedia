-- Prove2me | solution 1 for TestableSanitization.Robust.isolation_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:30:22.527544+00:00
-- url     : https://prove2.me/submissions/c9843eea-42cd-41ac-a880-0df7fe53d5f5

import Theorems.hex_72.hex_90.Thm_TestableSanitization_Robust_lemma_11
import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory
open ProbabilityTheory Set
open TestableSanitization.Robust

theorem solution (d : ℕ) (_hd : 1 ≤ d) (L b a ζ : ℝ) (_hL : 0 < L) (hb : 0 < b)
    (hb' : b ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (hζ : 0 < ζ) (hζ' : ζ < 1 / 2)
    (D : Measure (Pt d)) [IsProbabilityMeasure D] (f : Pt d → ℝ) (hf : IsClassifier f)
    (hfa : NS D L f ≤ ENNReal.ofReal (2 * a * b / 5) ∨ Iso D L f (b / 4) ≤ ENNReal.ofReal (a / 2)) :
    isoLaw D (mParam a ζ) (KParam b (mParam a ζ) ζ)
        {ω | a < isoStat f L b (mParam a ζ) (KParam b (mParam a ζ) ζ) ω} ≤
      ENNReal.ofReal (ζ / 4) := by


  classical
  have upper {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω)
      (hS : MeasurableSet S) (n : ℕ) (hn : 0 < n) (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
      (ht : 0 < t) (ht' : t ≤ 1) (hme : (P S).toReal ≤ p) :
      (Measure.pi fun _ : Fin n => P) {w |
        (1+t)*p ≤ ((Finset.univ.filter fun i => w i ∈ S).card : ℝ) / n} ≤
      ENNReal.ofReal (Real.exp (-(n*p*t^2/(2+t)))) := by
    let g := S.indicator (fun _ => (1:ℝ))
    have hg : Measurable g := measurable_const.indicator hS
    let Q := Measure.pi fun _ : Fin n => P
    have h := (lemma_11 Q).2.2.2.1 n (fun i w => g (w i)) p hn hp hp'
      (fun i => hg.comp (measurable_pi_apply i))
      (iIndepFun_pi (X := fun _ : Fin n => g) (fun _ => hg.aemeasurable))
      (fun i => Filter.Eventually.of_forall fun w => by simp [g,Set.indicator]; tauto)
      (fun i => by
        have he := measurePreserving_eval (fun _ : Fin n => P) i
        change (∫ w, g (Function.eval i w) ∂Q) ≤ p
        rw [← integral_map he.measurable.aemeasurable hg.aestronglyMeasurable,he.map_eq]
        simpa [g,integral_indicator_const _ hS,measureReal_def] using hme) t ht ht'
    simpa only [g,Set.indicator,Finset.sum_boole] using h
  let m := mParam a ζ
  let k := KParam b m ζ
  have lm : 0 < Real.log (8/ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ]; linarith)
  have cm : 50/a * Real.log (8/ζ) ≤ m := Nat.le_ceil _
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_of_lt_of_le (by positivity) cm)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have lk : 0 < Real.log (8*m/ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ]; linarith)
  have ck : 12/b * Real.log (8*m/ζ) ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_of_lt_of_le (by positivity) ck)
  have em : Real.exp (-(m*(4*a/5)*(1/4:ℝ)^2/(9/4))) ≤ ζ/8 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      show ζ/8 = (8/ζ)⁻¹ by rw [inv_div],Real.log_inv]
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at cm
    linarith
  have ek : Real.exp (-(k*(b/4)*(1:ℝ)^2/(2+1))) ≤ ζ/(8*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      show ζ/(8*m) = (8*m/ζ)⁻¹ by rw [inv_div],Real.log_inv]
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at ck
    linarith
  have countMeas {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (p : Ω → Fin n → Prop)
      [∀ w, DecidablePred (p w)] (hm' : ∀ i, MeasurableSet {w | p w i}) :
      Measurable (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) := by
    have he : (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) =
        fun w => (∑ i, {u | p u i}.indicator (fun _ => (1:ℝ)) w) / n := by
      funext w
      simp [Set.indicator,Finset.sum_boole]
    rw [he]
    exact (Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hm' i))).div_const _
  let Z := Measure.pi fun _ : Fin k => U d
  let P := D.prod Z
  let X := Measure.pi fun _ : Fin m => D
  let Y := Measure.pi fun _ : Fin m => Z
  let F := fun w : (Fin m → Pt d) × (Fin m → Fin k → Pt d) => fun i => (w.1 i,w.2 i)
  have hF : Measurable F := by unfold F; fun_prop
  have law : Measure.pi (fun _ : Fin m => P) = (X.prod Y).map F := by
    apply Measure.pi_eq_generateFrom (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
      (fun _ => ⟨fun _ => univ,fun _ => ⟨univ,MeasurableSet.univ,univ,MeasurableSet.univ,by simp⟩,
        fun _ => measure_lt_top _ _,by ext y; exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr ⟨0,trivial⟩⟩⟩)
    intro s hs
    choose A ha B hb he using hs
    have hm' : MeasurableSet (univ.pi s) := by
      apply (measurableSet_pi (Set.countable_univ)).mpr
      left
      intro i _
      rw [← he i]
      exact MeasurableSet.prod (ha i) (hb i)
    have eq : F ⁻¹' (univ.pi s) = (univ.pi A) ×ˢ (univ.pi B) := by
      ext w
      simp [F,Set.mem_pi,← he,forall_and]
    rw [Measure.map_apply hF hm',eq, Measure.prod_prod]
    unfold X Y P
    rw [Measure.pi_pi,Measure.pi_pi]
    simp_rw [← he,Measure.prod_prod,Finset.prod_mul_distrib]
  let E := {w : Pt d × (Fin k → Pt d) | b/2 < phiTilde f L w.1 w.2}
  have me : MeasurableSet E := by
    apply measurableSet_lt measurable_const
    unfold phiTilde
    apply countMeas
    intro i
    exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp (by fun_prop))).compl
  let T := fun x : Pt d => {z : Pt d | f (x + L • z) ≠ f x}
  have mt (x : Pt d) : MeasurableSet (T x) :=
    (measurableSet_eq_fun (hf.1.comp (by fun_prop)) measurable_const).compl
  have low (x : Pt d) (hx : lns f L x ≤ b/4) :
      Z (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (ζ/(8*m)) := by
    have h := upper (U d) (T x) (mt x) k hk (b/4) 1 (by positivity) (by linarith)
      (by norm_num) le_rfl hx
    rw [show (1+1)*(b/4) = b/2 by ring] at h
    refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ek))
    intro z hz
    change b/2 < phiTilde f L x z at hz
    simpa [T,phiTilde] using hz.le
  have mark (x : Pt d) :
      ENNReal.ofReal (b/2) * Z (Prod.mk x ⁻¹' E) ≤ lnsE f L x := by
    let A := fun i : Fin k => (fun z : Fin k → Pt d => z i) ⁻¹' (T x)
    have ma (i : Fin k) : MeasurableSet (A i) := (measurable_pi_apply i) (mt x)
    let B := Prod.mk x ⁻¹' E
    have mb : MeasurableSet B := (measurable_const.prodMk measurable_id) me
    have h (z : Fin k → Pt d) : B.indicator (fun _ => b/2) z ≤
        (∑ i, (A i).indicator (fun _ => (1:ℝ)) z) / k := by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        change b/2 < phiTilde f L x z at hz
        simp only [Set.indicator,Finset.sum_boole]; simpa [A,T,phiTilde] using hz.le
      rw [indicator_of_notMem hz]
      exact div_nonneg (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
    have hi (i : Fin k) : Integrable ((A i).indicator (fun _ => (1:ℝ))) Z :=
      (integrable_const _).indicator (ma i)
    have hsum (i : Fin k) : (∫ z, (A i).indicator (fun _ => (1:ℝ)) z ∂Z) = lns f L x := by
      rw [integral_indicator_const _ (ma i),smul_eq_mul,mul_one,measureReal_def]
      exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin k => U d) i).measure_preimage
        (mt x).nullMeasurableSet)
    have hn := integral_mono ((integrable_const _).indicator mb)
      ((integrable_finsetSum _ (fun i _ => hi i)).div_const _) h
    rw [integral_indicator_const _ mb,integral_div,integral_finsetSum _ (fun i _ => hi i)] at hn
    simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (show (k:ℝ) ≠ 0 by positivity),smul_eq_mul,measureReal_def] at hn
    rw [← ENNReal.ofReal_toReal (measure_ne_top Z (Prod.mk x ⁻¹' E)),
      ← ENNReal.ofReal_mul (by positivity),mul_comm]
    exact (ENNReal.ofReal_le_ofReal hn).trans ENNReal.ofReal_toReal_le
  have row : P E ≤ ENNReal.ofReal (4*a/5) := by
    unfold P
    rw [Measure.prod_apply me]
    rcases hfa with hns|hiso
    · have h := lintegral_mono (μ := D) mark
      rw [lintegral_const_mul'' _ (measurable_measure_prodMk_left me).aemeasurable] at h
      have hn := h.trans hns
      have hp : 0 < b/2 := by positivity
      apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
      rw [← ENNReal.ofReal_mul hp.le,show b/2*(4*a/5) = 2*a*b/5 by ring]
      exact hn
    · let S := {x : Pt d | b/4 < lns f L x}
      have ms : MeasurableSet S := by
        have h : Measurable (lnsE f L) := by
          apply measurable_measure_prodMk_left (ν := U d)
            (s := {p : Pt d × Pt d | f (p.1 + L • p.2) ≠ f p.1})
          exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp measurable_fst)).compl
        exact measurableSet_lt measurable_const h.ennreal_toReal
      have h (x : Pt d) : Z (Prod.mk x ⁻¹' E) ≤ S.indicator (fun _ => (1:ENNReal)) x +
          ENNReal.ofReal (ζ/(8*m)) := by
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          exact prob_le_one.trans le_self_add
        rw [indicator_of_notMem hx,zero_add]
        exact low x (le_of_not_gt hx)
      refine (lintegral_mono h).trans ?_
      rw [lintegral_add_left (measurable_const.indicator ms),lintegral_indicator_const ms,
        lintegral_const,measure_univ,mul_one,one_mul]
      refine (add_le_add hiso le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hl : 1 ≤ Real.log (8/ζ) := by
        rw [← Real.exp_le_exp,Real.exp_log (by positivity),le_div_iff₀ hζ]
        nlinarith [Real.exp_one_lt_d9]
      rw [div_mul_eq_mul_div,div_le_iff₀ ha] at cm
      rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
      linarith
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top row
  rw [ENNReal.toReal_ofReal (by positivity)] at hp
  have ht := upper P E me m hm (4*a/5) (1/4) (by positivity) (by linarith)
    (by norm_num) (by norm_num) hp
  rw [show (1+1/4)*(4*a/5) = a by ring, show (2+1/4:ℝ) = 9/4 by norm_num,law] at ht
  let H := {w : Fin m → Pt d × (Fin k → Pt d) |
    a ≤ ((Finset.univ.filter fun i => w i ∈ E).card : ℝ) / m}
  have mh : MeasurableSet H := measurableSet_le measurable_const
    (countMeas m (fun (w : Fin m → Pt d × (Fin k → Pt d)) i => w i ∈ E)
      (fun i => (measurable_pi_apply i) me))
  rw [Measure.map_apply hF mh] at ht
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal (em.trans (by linarith))))
  intro w hw
  change a < isoStat f L b m k w at hw
  change a ≤ ((Finset.univ.filter fun i => F w i ∈ E).card : ℝ) / m
  simpa [H,F,E,isoStat] using hw.le
