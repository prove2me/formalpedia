-- Prove2me | solution 1 for TestableSanitization.Robust.isolation_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:25:25.6647+00:00
-- url     : https://prove2.me/submissions/4e30905f-b562-4337-81ea-a5d9469f215f

import Theorems.hex_72.hex_90.Thm_TestableSanitization_Robust_lemma_11
import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory
open ProbabilityTheory
open TestableSanitization.Robust

theorem solution (d : ℕ) (_hd : 1 ≤ d) (L b a ζ : ℝ) (_hL : 0 < L) (hb : 0 < b)
    (hb' : b ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (hζ : 0 < ζ) (hζ' : ζ < 1 / 2)
    (D : Measure (Pt d)) [IsProbabilityMeasure D] (f : Pt d → ℝ) (hf : IsClassifier f)
    (hIso : ENNReal.ofReal (3 * a / 2) < Iso D L f b) :
    isoLaw D (mParam a ζ) (KParam b (mParam a ζ) ζ)
        {ω | isoStat f L b (mParam a ζ) (KParam b (mParam a ζ) ζ) ω ≤ a} ≤
      ENNReal.ofReal (ζ / 4) := by


  classical
  have lower (P : Measure (Pt d)) [IsProbabilityMeasure P] (S : Set (Pt d))
      (hS : MeasurableSet S) (n : ℕ) (hn : 0 < n) (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
      (ht : 0 < t) (ht' : t ≤ 1) (hme : p ≤ (P S).toReal) :
      (Measure.pi fun _ : Fin n => P) {w |
        ((Finset.univ.filter fun i => w i ∈ S).card : ℝ) / n ≤ (1-t)*p} ≤
      ENNReal.ofReal (Real.exp (-(n*p*t^2/2))) := by
    let g := S.indicator (fun _ => (1:ℝ))
    have hg : Measurable g := measurable_const.indicator hS
    let Q := Measure.pi fun _ : Fin n => P
    have h := (lemma_11 Q).2.2.1 n (fun i w => g (w i)) p hn hp hp'
      (fun i => hg.comp (measurable_pi_apply i))
      (iIndepFun_pi (X := fun _ : Fin n => g) (fun _ => hg.aemeasurable))
      (fun i => Filter.Eventually.of_forall fun w => by simp [g,Set.indicator]; tauto)
      (fun i => by
        have he := measurePreserving_eval (fun _ : Fin n => P) i
        change p ≤ ∫ w, g (Function.eval i w) ∂Q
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
  have em : Real.exp (-(m*(3*a/2)*(1/3:ℝ)^2/2)) ≤ ζ/8 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      show ζ/8 = (8/ζ)⁻¹ by rw [inv_div],Real.log_inv]
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at cm
    linarith
  have ek : Real.exp (-(k*b*(1/2:ℝ)^2/2)) ≤ ζ/(8*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      show ζ/(8*m) = (8*m/ζ)⁻¹ by rw [inv_div],Real.log_inv]
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at ck
    linarith
  let S := {x : Pt d | b < lns f L x}
  have hS : MeasurableSet S := by
    have h : Measurable (lnsE f L) := by
      apply measurable_measure_prodMk_left (ν := U d)
        (s := {p : Pt d × Pt d | f (p.1 + L • p.2) ≠ f p.1})
      exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp measurable_fst)).compl
    exact measurableSet_lt measurable_const h.ennreal_toReal
  let X := Measure.pi fun _ : Fin m => D
  let Z := Measure.pi fun _ : Fin k => U d
  let Y := Measure.pi fun _ : Fin m => Z
  let A := {x : Fin m → Pt d | ((Finset.univ.filter fun i => x i ∈ S).card : ℝ) / m ≤ a}
  have hA : X A ≤ ENNReal.ofReal (ζ/8) := by
    have hp : 3*a/2 ≤ (D S).toReal := by
      have h := ENNReal.toReal_mono (measure_ne_top D S) hIso.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have h := lower D S hS m hm (3*a/2) (1/3) (by positivity) (by linarith)
      (by norm_num) (by norm_num) hp
    rw [show (1-1/3)*(3*a/2) = a by ring] at h
    exact h.trans (ENNReal.ofReal_le_ofReal em)
  have innerBound (x : Pt d) (hx : x ∈ S) :
      Z {z | phiTilde f L x z ≤ b/2} ≤ ENNReal.ofReal (ζ/(8*m)) := by
    let T := {z : Pt d | f (x + L • z) ≠ f x}
    have ht : MeasurableSet T :=
      (measurableSet_eq_fun (hf.1.comp (by fun_prop)) measurable_const).compl
    have h := lower (U d) T ht k hk b (1/2) hb.le hb' (by norm_num) (by norm_num) (le_of_lt hx)
    rw [show (1-1/2)*b = b/2 by ring] at h
    simpa [Z,T,phiTilde] using h.trans (ENNReal.ofReal_le_ofReal ek)
  have countMeas {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (p : Ω → Fin n → Prop)
      [∀ w, DecidablePred (p w)] (hm' : ∀ i, MeasurableSet {w | p w i}) :
      Measurable (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) := by
    have he : (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) =
        fun w => (∑ i, {u | p u i}.indicator (fun _ => (1:ℝ)) w) / n := by
      funext w
      simp [Set.indicator,Finset.sum_boole]
    rw [he]
    exact (Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hm' i))).div_const _
  have ma : MeasurableSet A := measurableSet_le
    (countMeas m (fun (x : Fin m → Pt d) i => x i ∈ S) (fun i => (measurable_pi_apply i) hS)) measurable_const
  let E := {w | isoStat f L b m k w ≤ a}
  have me : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    unfold isoStat
    apply countMeas
    intro i
    apply measurableSet_lt measurable_const
    unfold phiTilde
    apply countMeas
    intro j
    exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp (by fun_prop))).compl
  change X.prod Y E ≤ _
  rw [Measure.prod_apply me]
  let c := ENNReal.ofReal (ζ/8)
  have point (x : Fin m → Pt d) : Y (Prod.mk x ⁻¹' E) ≤ A.indicator (fun _ => (1:ENNReal)) x + c := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact prob_le_one.trans le_self_add
    rw [Set.indicator_of_notMem hx,zero_add]
    let B := fun i : Fin m => {z : Fin m → Fin k → Pt d |
      x i ∈ S ∧ phiTilde f L (x i) (z i) ≤ b/2}
    have sub : Prod.mk x ⁻¹' E ⊆ ⋃ i, B i := by
      intro z hz
      by_contra hn
      apply hx
      change ((Finset.univ.filter fun i => x i ∈ S).card : ℝ) / m ≤ a
      change ((Finset.univ.filter fun i => b/2 < phiTilde f L (x i) (z i)).card : ℝ) / m ≤ a at hz
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hz
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge fun h => ?_⟩
      exact hn (Set.mem_iUnion.mpr ⟨i,⟨(Finset.mem_filter.mp hi).2,h⟩⟩)
    have each (i : Fin m) : Y (B i) ≤ ENNReal.ofReal (ζ/(8*m)) := by
      by_cases hi : x i ∈ S
      · let T := {z : Fin k → Pt d | phiTilde f L (x i) z ≤ b/2}
        have mt : MeasurableSet T := by
          apply measurableSet_le _ measurable_const
          unfold phiTilde
          apply countMeas
          intro j
          exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) measurable_const).compl
        have ev := measurePreserving_eval (fun _ : Fin m => Z) i
        have subT : B i ⊆ (fun z : Fin m → Fin k → Pt d => z i) ⁻¹' T := fun _ h => h.2
        refine (measure_mono subT).trans ?_
        exact (ev.measure_preimage mt.nullMeasurableSet).le.trans (innerBound (x i) hi)
      · simp [B,hi]
    refine (measure_mono sub).trans ((measure_iUnion_fintype_le Y B).trans
      ((Finset.sum_le_sum (fun i _ => each i)).trans ?_))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold c
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp)
  refine (lintegral_mono point).trans ?_
  rw [lintegral_add_left (measurable_const.indicator ma),lintegral_indicator_const ma,
    lintegral_const,measure_univ,mul_one,one_mul]
  refine (add_le_add hA le_rfl).trans ?_
  unfold c
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
