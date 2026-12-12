-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_proposition_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:37:45.843976+00:00
-- url     : https://prove2.me/submissions/152f8fab-a02e-4908-a722-5bcdf92ef62e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Theorems.hex_6a.hex_81.Thm_ExPostPrivacy_jump_prefix_change
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} (hB : Measurable (Function.uncurry B)) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.comp (((T.meas n).comp ih).prodMk measurable_id))
      apply measurable_pi_lambda
      intro i
      by_cases h : i = n
      · subst i
        simpa only [collected, Function.update_self] using hZ
      · simp only [collected, Function.update_of_ne h]
        exact (measurable_pi_apply i).comp ih
  exact measurable_pi_lambda _ (fun n => (measurable_pi_apply n).comp (aux (n+1)))

private def markAt (k : ℕ) (z : Marks) : ℝ × ℝ :=
  if h : k < z.1 then z.2 ⟨k,h⟩ else 0

private theorem marks_meas {Y : Type} [MeasurableSpace Y] {f : Marks → Y}
    (h : ∀ n, Measurable (fun x : Fin n → ℝ × ℝ => f ⟨n,x⟩)) : Measurable f := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun n => h n hA

private theorem jumps_meas (η U : ℝ) :
    Measurable (fun p : ℝ≥0 × JumpSeed => jumps η U p.1 p.2) := by
  have hm (k : ℕ) : Measurable (markAt k) := by
    apply marks_meas
    intro n
    by_cases h : k < n
    · simpa [markAt,h] using measurable_pi_apply (⟨k,h⟩ : Fin n) (X := fun _ => ℝ × ℝ)
    · simp [markAt,h,measurable_const]
  have hn : Measurable (fun z : Marks => z.1) := marks_meas (fun _ => measurable_const)
  let f (n : ℕ) (p : ℝ≥0 × JumpSeed) := p.2.1 + ∑ i : Fin n,
    let r := jumpTime η U (markAt i.val p.2.2).1
    if r ≤ p.1 then r * (markAt i.val p.2.2).2 else 0
  have hf (n : ℕ) : Measurable (f n) := by
    apply Measurable.add measurable_snd.fst
    apply Finset.measurable_fun_sum
    intro i _
    have hz : Measurable (fun p : ℝ≥0 × JumpSeed => markAt i.val p.2.2) := (hm i.val).comp measurable_snd.snd
    have hr : Measurable (fun p : ℝ≥0 × JumpSeed => jumpTime η U (markAt i.val p.2.2).1) :=
      measurable_const.mul (hz.fst.mul measurable_const).exp
    exact Measurable.ite (measurableSet_le hr measurable_fst.coe_nnreal_real)
      (hr.mul hz.snd) measurable_const
  have h : Measurable (fun p : ℕ × (ℝ≥0 × JumpSeed) => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hh : Measurable (fun p : ℝ≥0 × JumpSeed => f p.2.2.1 p) :=
    h.comp ((hn.comp measurable_snd.snd).prodMk measurable_id)
  convert hh using 1
  funext p
  unfold jumps f
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [markAt,dif_pos i.isLt]

private theorem inverse_bound {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : Y → ℝ) (hp : P ≪ Q)
    (h : ∀ᵐ y ∂P, logRatio P Q y ≤ ε y) :
    ∀ᵐ y ∂P, ENNReal.ofReal (Real.exp (-ε y)) ≤ Q.rnDeriv P y := by
  filter_upwards [h, Measure.inv_rnDeriv hp, Measure.rnDeriv_pos hp,
    hp.ae_le (Measure.rnDeriv_lt_top P Q)] with y hy hr h1 h2
  rw [← hr, Pi.inv_apply, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ENNReal.inv_le_inv]
  have h := Real.exp_le_exp.mpr hy
  unfold logRatio at h
  rw [Real.exp_log (ENNReal.toReal_pos h1.ne' h2.ne)] at h
  simpa [ENNReal.ofReal_toReal h2.ne] using ENNReal.ofReal_le_ofReal h



variable {d : ℕ}

private def ratioAt (T : Clock d) (a b : Vec d) (y : Report d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((taxicab (y.2 y.1 - b) - taxicab (y.2 y.1 - a)) / whenSeen T y))

private theorem ratioAt_meas (T : Clock d) (a b : Vec d) : Measurable (ratioAt T a b) := by
  apply measurable_from_prod_countable_right
  intro n
  have hm := T.meas n
  simp only [ratioAt, whenSeen, taxicab]
  fun_prop

private theorem changeAt (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U)
    (s : Stop d) (a b : Vec d) :
    jumpReport T η U s a = (jumpReport T η U s b).withDensity (ratioAt T a b) := by
  let f := ratioAt T a b
  let P := sequenceLaw T (jumpVector η U) (jumpProduct d η U) a
  let Q := sequenceLaw T (jumpVector η U) (jumpProduct d η U) b
  change P.map s.observe = (Q.map s.observe).withDensity f
  have hclip (n : ℕ) : Measurable (clip (Y := Vec d) n) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hobs : Measurable s.observe := by
    have h : Measurable (fun p : Report d => clip p.1 p.2) :=
      measurable_from_prod_countable_right hclip
    exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))
  let slices : ℕ → Set (Report d) := fun n => {y | y.1 = n}
  have hu : ⋃ n, slices n = Set.univ := by
    ext y
    simp [slices]
  apply Measure.ext_of_iUnion_eq_univ hu
  intro n
  ext S hS
  have hs : MeasurableSet (S ∩ slices n) :=
    hS.inter (measurable_fst (measurableSet_singleton n))
  let A := {y : Trace d | (n,y) ∈ S} ∩ {y | s.index y = n}
  have ha : MeasurableSet A :=
    (measurable_prodMk_left hS).inter (s.meas (measurableSet_singleton n))
  have he : s.observe ⁻¹' (S ∩ slices n) = clip n ⁻¹' A := by
    ext y
    have hc : clip n y = clip n (clip n y) := by
      funext i
      simp [clip]
    change (s.observe y ∈ S ∧ s.index y = n) ↔
      ((n,clip n y) ∈ S ∧ s.index (clip n y) = n)
    rw [← s.causal y _ n hc]
    by_cases h : s.index y = n <;> simp [Stop.observe,h]
  have hp : P.map (clip n) = (Q.map (clip n)).withDensity (fun y => f (n,y)) :=
    jump_prefix_change η U hη hU T ht a b n
  have hm : Measurable f := ratioAt_meas T a b
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Measure.map_apply hobs hs,
    withDensity_apply _ hs, setLIntegral_map hs hm hobs, he, ← Measure.map_apply (hclip n) ha,
    hp, withDensity_apply _ ha, setLIntegral_map (f := fun y => f (n,y)) ha (hm.comp measurable_prodMk_left) (hclip n)]
  apply setLIntegral_congr_fun ((hclip n) ha)
  intro y hy
  rw [← he] at hy
  have hn : s.index y = n := hy.2
  simp only [Stop.observe, hn]


theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop)
    (f : X → Vec d) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → taxicab (f x - f x') ≤ D)
    (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) (T : Clock d)
    (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U) (s : Stop d) :
    let M := fun x => jumpReport T η U s (f x)
    Certified adj M (fun y => D / whenSeen T y) 0 ∧
    ∀ x x', adj x x' → M x ≪ M x' ∧ M x' ≪ M x ∧
      ∀ᵐ y ∂(M x), logRatio (M x) (M x') y =
        (taxicab (y.2 y.1 - f x') - taxicab (y.2 y.1 - f x)) / whenSeen T y := by

  have hμ := (whitehouse_theorem_D_1 η U hη hU).1
  let M := fun x => jumpReport T η U s (f x)
  let e := fun y : Report d => D / whenSeen T y
  have hp (y : Report d) : 0 < whenSeen T y := NNReal.coe_pos.mpr (T.pos _ _)
  have he : Measurable e := measurable_const.div
    (Measurable.coe_nnreal_real (measurable_from_prod_countable_right (fun i => T.meas i)))
  have hM (x : X) : IsProbabilityMeasure (M x) := by
    have hV : Measurable (Function.uncurry (jumpVector (d := d) η U)) :=
      measurable_pi_lambda _ fun i =>
        (jumps_meas η U).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hobs : Measurable s.observe := by
      have h : Measurable (fun p : Report d => clip p.1 p.2) :=
        measurable_from_prod_countable_right fun n =>
          measurable_pi_lambda _ fun i => measurable_pi_apply (min i n)
      exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))
    have hpr : IsProbabilityMeasure (jumpProduct d η U) := by unfold jumpProduct; infer_instance
    unfold M jumpReport stopped sequenceLaw
    have hz : IsProbabilityMeasure ((jumpProduct d η U).map (sample T (jumpVector η U) (f x))) :=
      Measure.isProbabilityMeasure_map (sample_meas hV T _).aemeasurable
    exact Measure.isProbabilityMeasure_map hobs.aemeasurable
  have hab (x x' : X) : M x ≪ M x' := by
    rw [show M x = (M x').withDensity (ratioAt T (f x) (f x')) from
      changeAt η U hη hU T ht s _ _]
    exact withDensity_absolutelyContinuous _ _
  have hlog (x x' : X) : ∀ᵐ y ∂(M x), logRatio (M x) (M x') y =
      (taxicab (y.2 y.1 - f x') - taxicab (y.2 y.1 - f x)) / whenSeen T y := by
    have hd : (M x).rnDeriv (M x') =ᵐ[M x'] ratioAt T (f x) (f x') := by
      rw [show M x = (M x').withDensity (ratioAt T (f x) (f x')) from
        changeAt η U hη hU T ht s _ _]
      exact Measure.rnDeriv_withDensity _ (ratioAt_meas _ _ _)
    filter_upwards [(hab x x').ae_le hd] with y hy
    unfold logRatio
    rw [hy, ratioAt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  refine ⟨⟨hM,he,fun y => div_nonneg hD (hp y).le,le_rfl,?_⟩,
    fun x x' _ => ⟨hab x x',hab x' x,hlog x x'⟩⟩
  intro x x' hx
  have hle : ∀ᵐ y ∂M x, logRatio (M x) (M x') y ≤ e y := by
    filter_upwards [hlog x x'] with y hy
    rw [hy]
    refine div_le_div_of_nonneg_right (le_trans ?_ (hf x x' hx)) (hp y).le
    unfold taxicab
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.sub_apply]
    exact sub_le_iff_le_add.mpr (by
      rw [add_comm]
      simpa only [sub_add_sub_cancel] using abs_add_le (y.2 y.1 i - f x i) (f x i - f x' i))
  have hinv := inverse_bound _ _ e (hab x x') hle
  rw [ENNReal.ofReal_zero]
  exact le_of_eq (by simpa only [ae_iff, not_le, fails] using hinv)
