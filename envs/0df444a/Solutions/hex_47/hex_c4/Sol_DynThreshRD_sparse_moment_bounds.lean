-- Prove2me | solution 1 for DynThreshRD.sparse_moment_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:14.571382+00:00
-- url     : https://prove2.me/submissions/2bd6e486-d09e-44da-8660-e257bd8b11b9

import Theorems.hex_d8.hex_75.Thm_DynThreshRD_sparse_forced_returns
import Theorems.hex_6f.hex_e0.Thm_DynThreshRD_sparse_label_envelope
import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private lemma mr (t : ℕ) (R : Resp) : Measurable (retFrom ⊤ (1/2) R t) := by
  apply Measurable.tsum; intro k
  simp only [le_top,if_true]
  apply measurable_const.mul
  cases R with
  | Y => exact measurable_snd.snd.comp (measurable_pi_apply _)
  | A =>
    exact (Measurable.of_discrete (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
      (measurable_snd.fst.comp (measurable_pi_apply _))

private lemma mrr (t) : Measurable (returns t) := (mr t .Y).prodMk (mr t .A)
private lemma mmark (t j : ℕ) (a : Bool) : Measurable (markReturns t j a) := by
  unfold markReturns resultA
  have hm : Measurable (fun x => bval (thr 0 x)) := (Measurable.of_discrete (f := bval)).comp (measurable_thr 0)
  split_ifs <;> fun_prop

private lemma lint {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) {F : ℝ × ℝ → ℝ≥0∞}
    (mF : Measurable F) : (∫⁻ ω, F (returns t ω) ∂forcedLaw model 0 t s z a) =
        ∫⁻ p, F p ∂returnLaw t s a := by
  rw [← sparse_forced_returns t s z a,lintegral_map mF (mrr _)]
private lemma int' {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) {F : ℝ × ℝ → ℝ}
    (mF : Measurable F) : (∫ ω, F (returns t ω) ∂forcedLaw model 0 t s z a) =
        ∫ p, F p ∂returnLaw t s a := by
  rw [← sparse_forced_returns t s z a,integral_map (mrr _).aemeasurable mF.aestronglyMeasurable]
private lemma Y2 {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) :
    m2 model ⊤ (1/2) 0 .Y t s z a = ∫⁻ p, ENNReal.ofReal (p.1^2) ∂returnLaw t s a :=
  lint s z a (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2))
private lemma mtail {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) (b : ℝ) :
    tailM2 model ⊤ (1/2) 0 t s z a b =
      ∫⁻ p in {p : ℝ × ℝ | b < |p.1|}, ENNReal.ofReal (p.1^2) ∂returnLaw t s a := by
  rw [tailM2,← lintegral_indicator (measurableSet_lt measurable_const (mr t .Y).abs),
    ← lintegral_indicator (measurableSet_lt measurable_const measurable_fst.abs)]
  simpa only [Set.indicator,Set.mem_setOf_eq,Function.comp_apply,returns] using lint s z a
    ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).indicator
        (measurableSet_lt measurable_const measurable_fst.abs) :
        Measurable ({p : ℝ × ℝ | b < |p.1|}.indicator (fun p => ENNReal.ofReal (p.1^2))))

private lemma env1 (t) (s : PHist t) : 1 ≤ envelope t s := by
  unfold envelope
  split_ifs
  · linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) t]
  · simp
private lemma iGeom : Integrable (fun j : ℕ => ((j:ℝ)+1)^2) geom := by
  unfold geom
  rw [integrable_geometricMeasure_iff (by intro h; have hh := congrArg Subtype.val h; norm_num at hh)]
  have h (n : ℕ) := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := 1/2) (by norm_num))
  have g := ((h 2).add ((h 1).mul_left 2)).add (h 0)
  apply (g.mul_right (1/2 : ℝ)).congr
  intro j
  norm_num [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((j:ℝ)+1))]
  ring
private lemma init1 : 1 ≤ initBound := by
  unfold initBound
  linarith [integral_nonneg (f := fun j : ℕ => ((j:ℝ)+1)^2) (μ := geom) (fun j : ℕ => sq_nonneg ((j:ℝ)+1))]
private lemma y0_bound (j : ℕ) : |resultY 0 j| ≤ (j:ℝ)+1 := by
  classical
  unfold resultY slot signal width
  split_ifs <;> simp_all [width,← mul_pow,abs_of_nonneg (by positivity : (0:ℝ)≤(j:ℝ)+1)] <;> try positivity
private lemma ys_bound (t j : ℕ) :
    resultY (t+1) j ^2 ≤ 1 + if 2*(t+1) ≤ j then (4:ℝ)^(t+1) else 0 := by
  classical
  unfold resultY
  simp only [Nat.succ_ne_zero,if_false,zero_add]
  by_cases ha : active (j/2) ∧ j%2=0
  · have e : slot j = j/2 := if_pos ha.1
    have e' : signal j = (width (j/2))⁻¹ := if_pos ha
    rw [e,e']
    by_cases hh : t+1 ≤ j/2
    · rw [if_pos hh,if_pos (by omega)]
      have eq : (1/2:ℝ)^(j/2-(t+1))*(width (j/2))⁻¹ = (2:ℝ)^(t+1) := by
        unfold width
        nth_rw 2 [show j/2 = (j/2-(t+1)) + (t+1) by omega]
        rw [pow_add,mul_inv_rev]; field_simp; rw [← mul_pow]; norm_num
      rw [eq,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    · rw [if_neg hh]; split_ifs <;> simp <;> first | positivity | linarith [pow_nonneg (by norm_num : (0:ℝ)≤4) (t+1)]
  · rw [show signal j = 0 from if_neg ha]; split_ifs <;> simp <;> first | positivity | linarith [pow_nonneg (by norm_num : (0:ℝ)≤4) (t+1)]

private lemma m2_bound (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    m2 model ⊤ (1/2) 0 .Y t s z a ≤ ENNReal.ofReal (initBound * envelope t s) := by
  rw [Y2]
  have mg : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1^2)) := by fun_prop
  cases t with
  | zero =>
    simp only [returnLaw]
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      mg.aemeasurable]
    calc
      _ ≤ ∫⁻ j, ENNReal.ofReal (((j:ℝ)+1)^2) ∂geom := by
        apply lintegral_mono; intro j
        change (∫⁻ p, ENNReal.ofReal (p.1^2) ∂(scheduled j).map (markReturns 0 j a)) ≤ _
        rw [lintegral_map mg (mmark 0 j a)]
        simp only [markReturns,lintegral_const,measure_univ,mul_one]
        apply ENNReal.ofReal_le_ofReal
        exact sq_le_sq' (by linarith [neg_abs_le (resultY 0 j),y0_bound j]) (by linarith [le_abs_self (resultY 0 j),y0_bound j])
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal iGeom (.of_forall fun j => sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have h := env1 0 s
        exact (show (∫ j, ((j:ℝ)+1)^2 ∂geom) ≤ initBound by unfold initBound; linarith).trans (le_mul_of_one_le_right (zero_le_one.trans init1) h)
  | succ t =>
    simp only [returnLaw]
    rw [lintegral_map mg (mmark _ _ a)]
    simp only [markReturns,lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal ((ys_bound t ⌊first s⌋₊).trans
      (le_mul_of_one_le_left (zero_le_one.trans (env1 _ s)) init1))

private lemma tail_zero {μ : Measure (ℝ × ℝ)}
    (hf : (∫⁻ p, ENNReal.ofReal (p.1^2) ∂μ) ≠ ⊤) :
    Tendsto (fun b : ℝ => ∫⁻ p in {p : ℝ × ℝ | b < |p.1|}, ENNReal.ofReal (p.1^2) ∂μ) atTop (𝓝 0) := by
  let ν := μ.withDensity (fun p => ENNReal.ofReal (p.1^2))
  let A (b : ℝ) := {p : ℝ × ℝ | b < |p.1|}
  have mA b : MeasurableSet (A b) := measurableSet_lt measurable_const measurable_fst.abs
  have hν : ν univ < ⊤ := by simpa [ν,withDensity_apply] using hf.lt_top
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun b => (mA b).nullMeasurableSet)
    (show Antitone A from fun _ _ hab _ hp => hab.trans_lt hp)
    ⟨0,(measure_mono (subset_univ _) |>.trans_lt hν).ne⟩
  have he : ⋂ b, A b = ∅ := by ext p; simp [A]; exact ⟨|p.1|,le_rfl⟩
  rw [he,measure_empty] at h
  exact h.congr (fun b => withDensity_apply _ (mA b))

private lemma qY_eq {t : ℕ} (s : PHist (t+1)) (z : EReal) (a : Bool) :
    Q model ⊤ (1/2) 0 .Y (t+1) s z a = resultY (t+1) ⌊first s⌋₊ := by
  rw [show Q model ⊤ (1/2) 0 .Y (t+1) s z a = _ from int' s z a measurable_fst]
  simp only [returnLaw,integral_map (mmark _ _ _).aemeasurable measurable_fst.aestronglyMeasurable,
    markReturns,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

private lemma offset_bound (t j : ℕ) (x : EReal) :
    |if t < slot j then (1/2:ℝ)^(slot j-t)*bval (thr 0 x) else 0| ≤ 1 := by
  by_cases h : t < slot j
  · rw [if_pos h,abs_of_nonneg (mul_nonneg (by positivity) (by unfold bval; split <;> norm_num))]
    apply mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num))
    all_goals unfold bval; split <;> norm_num
  · simp [h]

private lemma qA_eq {t : ℕ} (s : PHist (t+1)) (z : EReal) (a : Bool) :
    Q model ⊤ (1/2) 0 .A (t+1) s z a = bval a +
      ∫ x, (if t+1 < slot ⌊first s⌋₊ then (1/2:ℝ)^(slot ⌊first s⌋₊-(t+1))*bval (thr 0 x) else 0)
        ∂scheduled ⌊first s⌋₊ := by
  let j := ⌊first s⌋₊
  let v (x : EReal) := (if t+1 < slot j then (1/2:ℝ)^(slot j-(t+1))*bval (thr 0 x) else 0)
  have mv : Measurable v := by
    have hm : Measurable (fun x => bval (thr 0 x)) := (Measurable.of_discrete (f := bval)).comp (measurable_thr 0)
    unfold v; split_ifs <;> fun_prop
  have hi : Integrable v (scheduled j) := Integrable.of_bound mv.aestronglyMeasurable 1
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using offset_bound (t+1) j x)
  rw [show Q model ⊤ (1/2) 0 .A (t+1) s z a = _ from int' s z a measurable_snd]
  simp only [returnLaw,integral_map (mmark _ _ _).aemeasurable measurable_snd.aestronglyMeasurable,markReturns,resultA]
  rw [integral_add (integrable_const _) hi,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem solution :
    (∀ (t : ℕ) (s : PHist t) (z : EReal) (a : Bool),
      (∀ R : Resp, Q model ⊤ (1/2) 0 R t s z a = Q model ⊤ (1/2) 0 R t s 0 a ∧
        m2 model ⊤ (1/2) 0 R t s z a = m2 model ⊤ (1/2) 0 R t s 0 a) ∧
      crossMoment model ⊤ (1/2) 0 t s z a = crossMoment model ⊤ (1/2) 0 t s 0 a ∧
      m2 model ⊤ (1/2) 0 .Y t s z a ≤ ENNReal.ofReal (initBound * envelope t s)) ∧
    (∀ (t : ℕ) (s : PHist (t+1)) (a : Bool),
      Q model ⊤ (1/2) 0 .Y (t+1) s 0 a = resultY (t+1) ⌊first s⌋₊ ∧
      dQ model ⊤ (1/2) 0 .A (t+1) s = 1 ∧ |Q model ⊤ (1/2) 0 .A (t+1) s 0 a| ≤ 2) ∧
    LocalTailUI model ⊤ (1/2) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro t s z a
    refine ⟨?_,?_,m2_bound _ _ _ _⟩
    · intro R
      cases R with
      | Y => exact ⟨(int' s z a measurable_fst).trans (int' s 0 a measurable_fst).symm,(Y2 s z a).trans (Y2 s 0 a).symm⟩
      | A =>
        have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)) := by fun_prop
        exact ⟨(int' s z a measurable_snd).trans (int' s 0 a measurable_snd).symm,(lint s z a hm).trans (lint s 0 a hm).symm⟩
    · have hm : Measurable (fun p : ℝ × ℝ => p.1*p.2) := by fun_prop
      exact (int' s z a hm).trans (int' s 0 a hm).symm
  · intro t s a
    refine ⟨qY_eq _ _ _,?_,?_⟩
    · unfold dQ; rw [qA_eq,qA_eq]; simp [bval]
    · rw [qA_eq]
      apply (abs_add_le _ _).trans
      have h1 : |bval a| ≤ 1 := by cases a <;> norm_num [bval]
      conv_rhs => rw [show (2:ℝ) = 1+1 by norm_num]
      apply add_le_add h1
      let j := ⌊first s⌋₊
      let off (x : EReal) : ℝ := if t+1 < slot j then (1/2:ℝ)^(slot j-(t+1))*bval (thr 0 x) else 0
      rw [← Real.norm_eq_abs]
      change ‖∫ x, off x ∂scheduled j‖ ≤ 1
      have he : ∀ᵐ x ∂scheduled j, ‖off x‖ ≤ 1 := .of_forall fun x => offset_bound (t+1) j x
      simpa [measureReal_def] using norm_integral_le_of_norm_le_const he
  · refine ⟨1,by norm_num,fun t _ => .of_forall (fun ω a => ?_)⟩
    let s := St ω t
    have h := m2_bound t s 0 a
    rw [Y2] at h
    have H := tail_zero (h.trans_lt ENNReal.ofReal_lt_top).ne
    apply H.congr
    intro b
    simp only [mtail]
    apply le_antisymm
    · exact le_iSup_of_le (0:ℝ) (le_iSup_of_le (show (0:ℝ) ∈ Set.Icc (0-1) (0+1) by norm_num) le_rfl)
    · exact iSup_le fun _ => iSup_le fun _ => le_rfl
