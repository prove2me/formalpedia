-- Prove2me | solution 1 for ExPostPrivacy.jump_prefix_change
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:28:02.119043+00:00
-- url     : https://prove2.me/submissions/f31bc421-2ec3-4ef4-a9c0-c569fe306d9a

import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Theorems.hex_78.hex_90.Thm_ExPostPrivacy_laplace_terminal_weight

open MeasureTheory ProbabilityTheory ExPostPrivacy Finset Filter
open scoped ProbabilityTheory ENNReal NNReal Topology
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

private theorem sample_at {Ω : Type} {d : ℕ} (B : ℝ≥0 → Ω → Vec d)
    (T : Clock d) (a : Vec d) (w : Ω) (n : ℕ) :
    clip n (sample T B a w) n = a + B (T.time n (clip n (sample T B a w))) w := by
  let Z := fun t => a + B t w
  have old : ∀ m i, i < m → collected T Z m i = sample T B a w i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases he : i = m
      · subst i; rfl
      · rw [collected, Function.update_of_ne he]
        exact ih i (by omega)
  have ht : T.time n (collected T Z n) = T.time n (clip n (sample T B a w)) := by
    apply T.past n
    intro i hi
    rw [old n i hi]
    simp [clip, min_eq_left hi.le]
  rw [← ht]
  simp only [clip, min_self]
  change collected T Z (n+1) n = _
  rw [collected, Function.update_self]

private theorem jmeas {d : ℕ} (η U : ℝ) :
    Measurable (Function.uncurry (jumpVector (d := d) η U)) := by
  apply measurable_pi_lambda
  intro i
  exact (jumps_meas η U).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private noncomputable def obs {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ)
    (w : Fin d → JumpSeed) := clip n (sample T (jumpVector η U) a w)

private theorem obs_meas {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ) :
    Measurable (obs η U T a n) := by
  have hc : Measurable (clip (Y := Vec d) n) := by unfold clip;fun_prop
  exact hc.comp (sample_meas (jmeas η U) T a)

private theorem obs_at {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ)
    (w : Fin d → JumpSeed) (i : ℕ) (hi : i ≤ n) :
    obs η U T a n w i = a + jumpVector η U (T.time i (obs η U T a n w)) w := by
  have he : T.time i (clip i (sample T (jumpVector η U) a w)) =
      T.time i (obs η U T a n w) := by
    apply T.past
    intro j hj
    simp only [obs,clip,min_eq_left hj.le,min_eq_left (hj.le.trans hi)]
  have h := sample_at (jumpVector η U) T a w i
  rw [he] at h
  simpa only [obs,clip,min_self,min_eq_left hi] using h

private noncomputable def fixed {d : ℕ} (η U : ℝ) (g : Schedule) (a : Vec d) (n : ℕ)
    (w : Fin d → JumpSeed) :=
  clip n (fun i => a + jumpVector η U (g.t i).toNNReal w)

private theorem fixed_meas {d : ℕ} (η U : ℝ) (g : Schedule) (a : Vec d) (n : ℕ) :
    Measurable (fixed η U g a n) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_const.add ((jmeas η U).comp (measurable_const.prodMk measurable_id))

private noncomputable def weight {d : ℕ} (a b : Vec d) (n : ℕ) (t : ℝ) (y : Trace d) :=
  ENNReal.ofReal (Real.exp ((taxicab (y n-b) - taxicab (y n-a))/t))

private theorem fixed_law {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (g : Schedule) (hg : ∀ i, η ≤ g.t i ∧ g.t i ≤ U) (a b : Vec d) (n : ℕ) :
    (jumpProduct d η U).map (fixed η U g a n) =
      ((jumpProduct d η U).map (fixed η U g b n)).withDensity (weight a b n (g.t n)) := by
  let Y := fun (w : Fin d → JumpSeed) i => jumpVector η U (g.t i).toNNReal w
  let μ := (jumpProduct d η U).map Y
  have hm : LaplacePath g μ := (whitehouse_theorem_D_1 η U hη hU).2.2 d g hg
  have hp := hm.1
  have he : μ.map (fun w => w n) = Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace (g.t n)) := by
    have h := (hm.2 n).2 (Fin.last n)
    unfold parts at h
    simpa using h
  have hf (x : Vec d) : (shifted μ x).map (clip n) =
      (jumpProduct d η U).map (fixed η U g x n) := by
    have hY : Measurable Y := measurable_pi_lambda _ (fun _ =>
      (jmeas η U).comp (measurable_const.prodMk measurable_id))
    have hc : Measurable (clip (Y := Vec d) n) := by unfold clip;fun_prop
    have h : Measurable (fun (w : Trace d) i => x + w i) := by fun_prop
    unfold shifted μ
    rw [Measure.map_map h hY,Measure.map_map hc (h.comp hY)]
    rfl
  rw [← hf,← hf]
  exact laplace_terminal_weight μ n _ (g.pos n) (hm.2 n).1 he a b

private theorem obs_fixed {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ)
    (w : Fin d → JumpSeed) (g : Schedule) (h :
        (∀ i ≤ n, (T.time i (obs η U T a n w) : ℝ) = g.t i) ∨
        (∀ i ≤ n, (T.time i (fixed η U g a n w) : ℝ) = g.t i)) :
    obs η U T a n w = fixed η U g a n w := by
  have he : ∀ i ≤ n, obs η U T a n w i = fixed η U g a n w i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have ht : (T.time i (obs η U T a n w) : ℝ) = g.t i := by
        rcases h with h|h
        · exact h i hi
        rw [T.past i _ (fixed η U g a n w) (fun j hj => ih j hj (hj.le.trans hi))]
        exact h i hi
      rw [obs_at η U T a n w i hi]
      simp only [fixed,clip,min_eq_left hi,← ht,Real.toNNReal_coe]
  funext i
  have h' := he (min i n) (min_le_right _ _)
  simpa only [obs,fixed,clip,min_assoc,min_self] using h'

private theorem slice {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ)
    (g : Schedule) (s : Set (Trace d)) (hs : MeasurableSet s)
    (h : ∀ y ∈ s, ∀ i ≤ n, (T.time i y : ℝ) = g.t i) :
    ((jumpProduct d η U).map (obs η U T a n)).restrict s =
    ((jumpProduct d η U).map (fixed η U g a n)).restrict s := by
  ext R hR
  rw [Measure.restrict_apply hR,Measure.restrict_apply hR,
    Measure.map_apply (obs_meas ..) (hR.inter hs),Measure.map_apply (fixed_meas ..) (hR.inter hs)]
  congr 1
  ext w
  simp only [Set.mem_preimage,Set.mem_inter_iff]
  constructor
  · intro hw
    rw [← obs_fixed η U T a n w g (.inl (h _ hw.2))]
    exact hw
  · intro hw
    rw [obs_fixed η U T a n w g (.inr (h _ hw.2))]
    exact hw

private theorem simple_law {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U)
    (a b : Vec d) (n : ℕ) (F : Trace d → Fin (n+1) → ℕ) (hF : Measurable F)
    (hT : ∀ x y, F x = F y → ∀ i ≤ n, T.time i x = T.time i y) :
    (jumpProduct d η U).map (obs η U T a n) =
      ((jumpProduct d η U).map (obs η U T b n)).withDensity
        (fun y => weight a b n (T.time n y) y) := by
  let S := fun p => {y | F y = p}
  have hS (p) : MeasurableSet (S p) := hF (measurableSet_singleton p)
  have hu : (⋃ p, S p) = Set.univ := by ext; simp [S]
  apply Measure.ext_of_iUnion_eq_univ hu
  intro p
  rcases (S p).eq_empty_or_nonempty with hp|⟨y,hy⟩
  · simp [hp]
  let g : Schedule := ⟨fun i => T.time i y, fun i => NNReal.coe_pos.mpr (T.pos i y),
    fun i j hij => NNReal.coe_le_coe.mpr (T.dec y hij)⟩
  have hs : ∀ x ∈ S p, ∀ i ≤ n, (T.time i x : ℝ) = g.t i := by
    intro x hx i hi
    have h : F y = p := hy
    exact congrArg NNReal.toReal (hT x y ((show F x = p from hx).trans h.symm) i hi)
  rw [slice η U T a n g _ (hS p) hs,fixed_law η U hη hU g (fun i => ht i y) a b n,
    restrict_withDensity (hS p), restrict_withDensity (hS p),slice η U T b n g _ (hS p) hs]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (hS p)] with x hx
  rw [hs x hx n le_rfl]

private noncomputable def code (k : ℕ) (t : ℝ≥0) : ℕ := ⌈(t : ℝ)*((k : ℝ)+1)⌉₊
private noncomputable def ceilTime (U : ℝ) (k : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (min U ((code k t : ℝ)/(k+1))).toNNReal

private theorem code_meas (k : ℕ) : Measurable (code k) := by
  unfold code
  exact Measurable.nat_ceil (by fun_prop)

private theorem ceil_meas (U : ℝ) (k : ℕ) : Measurable (ceilTime U k) := by
  have h := code_meas k
  unfold ceilTime
  fun_prop

private theorem ceil_range {U : ℝ} (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ≤ U) :
    (t:ℝ) ≤ ceilTime U k t ∧ (ceilTime U k t : ℝ) ≤ U ∧
    (ceilTime U k t : ℝ) ≤ (t:ℝ) + 1/((k:ℝ)+1) := by
  have hm : (t:ℝ) ≤ min U ((code k t : ℝ)/(k+1)) :=
    le_min ht ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _))
  unfold ceilTime
  rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hm)]
  refine ⟨hm,min_le_left _ _,(min_le_right _ _).trans ?_⟩
  rw [div_le_iff₀ (by positivity), add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (t : ℝ)*((k:ℝ)+1))).le

private theorem ceil_limit {U : ℝ} (t : ℝ≥0) (ht : (t:ℝ) ≤ U) :
    Tendsto (fun k => (ceilTime U k t : ℝ)) atTop (𝓝 (t:ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => (ceil_range k t ht).1) (fun k => (ceil_range k t ht).2.2)
  simpa using (tendsto_const_nhds (x := (t:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def rounded {d : ℕ} (T : Clock d) (U : ℝ)
    (ht : ∀ i y, (T.time i y : ℝ) ≤ U) (k : ℕ) : Clock d where
  time i y := ceilTime U k (T.time i y)
  pos i y := NNReal.coe_pos.mp ((NNReal.coe_pos.mpr (T.pos i y)).trans_le
    (ceil_range k _ (ht i y)).1)
  meas i := (ceil_meas U k).comp (T.meas i)
  past i y z he := congrArg _ (T.past i y z he)
  dec y := by
    intro i j hij
    apply Real.toNNReal_mono
    apply min_le_min_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Nat.ceil_mono
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (T.dec y hij)) (by positivity)))

private theorem rounded_law {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U)
    (a b : Vec d) (n k : ℕ) :
    let R := rounded T U (fun i y => (ht i y).2) k
    (jumpProduct d η U).map (obs η U R a n) =
      ((jumpProduct d η U).map (obs η U R b n)).withDensity
        (fun y => weight a b n (R.time n y) y) := by
  let R := rounded T U (fun i y => (ht i y).2) k
  let F := fun y (i : Fin (n+1)) => code k (T.time i.val y)
  have hF : Measurable F := measurable_pi_lambda _ (fun _ => (code_meas k).comp (T.meas _))
  have hr (i : ℕ) (y : Trace d) : η ≤ R.time i y ∧ (R.time i y : ℝ) ≤ U := by
    have h := ceil_range k _ (ht i y).2
    exact ⟨(ht i y).1.trans h.1,h.2.1⟩
  refine simple_law η U hη hU R hr a b n F hF ?_
  intro x y he i hi
  have h : code k (T.time i x) = code k (T.time i y) := congrFun he ⟨i,by omega⟩
  simp only [R,rounded,ceilTime,h]

private theorem jump_stable {d : ℕ} (η U : ℝ) (t : ℝ≥0) (ht : (t:ℝ) ≤ U)
    (w : Fin d → JumpSeed) :
    ∀ᶠ k in atTop, jumpVector η U (ceilTime U k t) w = jumpVector η U t w := by
  have h (z : JumpSeed) : ∀ᶠ k in atTop, jumps η U (ceilTime U k t) z = jumps η U t z := by
    let r := fun i : Fin z.2.1 => jumpTime η U (z.2.2 i).1
    have he : ∀ᶠ k in atTop, ∀ i, r i ≤ ceilTime U k t ↔ r i ≤ t := by
      apply eventually_all.mpr
      intro i
      by_cases hi : r i ≤ t
      · exact Eventually.of_forall fun k => iff_of_true (hi.trans (ceil_range k t ht).1) hi
      filter_upwards [(ceil_limit t ht).eventually (gt_mem_nhds (lt_of_not_ge hi))] with k hk
      exact iff_of_false (not_le_of_gt hk) hi
    filter_upwards [he] with k hk
    unfold jumps
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    unfold r at hk
    simp only [hk i]
  have hh : ∀ᶠ k in atTop, ∀ i, jumps η U (ceilTime U k t) (w i) = jumps η U t (w i) :=
    eventually_all.mpr (fun i => h (w i))
  exact hh.mono fun _ he => funext he

private theorem obs_stable {d : ℕ} (η U : ℝ) (T : Clock d)
    (ht : ∀ i y, (T.time i y : ℝ) ≤ U) (a : Vec d) (n : ℕ) (w : Fin d → JumpSeed) :
    ∀ᶠ k in atTop, obs η U (rounded T U ht k) a n w = obs η U T a n w := by
  let y := obs η U T a n w
  let z := fun k => obs η U (rounded T U ht k) a n w
  have hi (i : ℕ) (h : i ≤ n) : ∀ᶠ k in atTop, z k i = y i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hp : ∀ᶠ k in atTop, ∀ j ∈ range i, z k j = y j :=
        (eventually_all_finset _).mpr (fun j hj =>
          ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans h))
      filter_upwards [hp,jump_stable η U _ (ht i y) w] with k hk hs
      change obs η U (rounded T U ht k) a n w i = obs η U T a n w i
      rw [obs_at η U _ _ n w i h, obs_at η U T _ n w i h]
      have he : (rounded T U ht k).time i (z k) = ceilTime U k (T.time i y) :=
        congrArg (ceilTime U k) (T.past i _ _ (fun j hj => hk j (mem_range.mpr hj)))
      change a + jumpVector η U ((rounded T U ht k).time i (z k)) w =
        a + jumpVector η U (T.time i y) w
      rw [he,hs]
  have hall : ∀ᶠ k in atTop, ∀ i ∈ range (n+1), z k i = y i :=
    (eventually_all_finset _).mpr (fun i h => hi i (Nat.le_of_lt_succ (mem_range.mp h)))
  filter_upwards [hall] with k hk
  funext i
  have he := hk (min i n) (mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
  simpa only [z,y,obs,clip,min_assoc,min_self] using he

private theorem weight_bound {d : ℕ} (a b : Vec d) (n : ℕ) (η t : ℝ) (hη : 0 < η)
    (ht : η ≤ t) (y : Trace d) :
    weight a b n t y ≤ ENNReal.ofReal (Real.exp (taxicab (a-b)/η)) := by
  have hu : taxicab (y n-b) - taxicab (y n-a) ≤ taxicab (a-b) := by
    unfold taxicab
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.sub_apply]
    rw [sub_le_iff_le_add',show y n i - b i = y n i - a i + (a i - b i) by ring]
    exact abs_add_le _ _
  have h : 0 ≤ taxicab (a-b) := sum_nonneg (fun _ _ => abs_nonneg _)
  exact ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
    (div_le_div_of_nonneg_right hu (hη.le.trans ht)).trans
      (div_le_div_of_nonneg_left h hη ht)

private noncomputable def tilted {d : ℕ} (η U : ℝ) (T : Clock d) (a b : Vec d)
    (n : ℕ) : Measure (Trace d) :=
  ((jumpProduct d η U).map (obs η U T b n)).withDensity (fun y => weight a b n (T.time n y) y)

private noncomputable def integrand {d : ℕ} (η U : ℝ) (T : Clock d) (a b : Vec d)
    (n : ℕ) (s : Set (Trace d)) (w : Fin d → JumpSeed) :=
  s.indicator (fun y => weight a b n (T.time n y) y) (obs η U T b n w)

private theorem weight_measurable {d : ℕ} (T : Clock d) (a b : Vec d) (n : ℕ) :
    Measurable (fun y => weight a b n (T.time n y) y) := by
  have ht := T.meas n
  unfold weight taxicab
  fun_prop

private theorem tilted_apply {d : ℕ} (η U : ℝ) (T : Clock d) (a b : Vec d) (n : ℕ)
    (s : Set (Trace d)) (hs : MeasurableSet s) :
    tilted η U T a b n s = ∫⁻ w, integrand η U T a b n s w ∂jumpProduct d η U := by
  rw [tilted,withDensity_apply _ hs,← lintegral_indicator hs,
    lintegral_map ((weight_measurable T a b n).indicator hs) (obs_meas ..)]
  rfl

private theorem tilted_limit {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ i y, η ≤ T.time i y ∧ (T.time i y : ℝ) ≤ U)
    (a b : Vec d) (n : ℕ) (s : Set (Trace d)) (hs : MeasurableSet s) :
    Tendsto (fun k => tilted η U (rounded T U (fun i y => (ht i y).2) k) a b n s) atTop
      (𝓝 (tilted η U T a b n s)) := by
  let R := rounded T U (fun i y => (ht i y).2)
  have hp := (whitehouse_theorem_D_1 η U hη hU).1
  have hm : IsProbabilityMeasure (jumpProduct d η U) := by unfold jumpProduct;infer_instance
  let c := ENNReal.ofReal (Real.exp (taxicab (a-b)/η))
  simp_rw [tilted_apply η U _ a b n s hs]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => c) ?_ ?_ ?_ ?_
  · intro k
    exact ((weight_measurable (R k) a b n).indicator hs).comp (obs_meas ..)
  · intro k
    refine ae_of_all _ (fun w => ?_)
    let y := obs η U (R k) b n w
    change s.indicator (fun x => weight a b n ((R k).time n x) x) y ≤ c
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      exact weight_bound a b n η _ hη ((ht n y).1.trans (ceil_range k _ (ht n y).2).1) y
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  · simp [c]
  · refine ae_of_all _ (fun w => ?_)
    let y := obs η U T b n w
    have hlim : Tendsto (fun k => s.indicator (fun x => weight a b n ((R k).time n x) x) y) atTop
        (𝓝 (s.indicator (fun x => weight a b n (T.time n x) x) y)) := by
      by_cases hy : y ∈ s
      · simp only [Set.indicator_of_mem hy,weight]
        exact ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.div (ceil_limit _ (ht n y).2) (hη.trans_le (ht n y).1).ne'))
      · simp only [Set.indicator_of_notMem hy]
        exact tendsto_const_nhds
    apply hlim.congr'
    filter_upwards [obs_stable η U T (fun i y => (ht i y).2) b n w] with k hk
    unfold integrand
    rw [hk]

private theorem tilted_self {d : ℕ} (η U : ℝ) (T : Clock d) (a : Vec d) (n : ℕ) :
    tilted η U T a a n = (jumpProduct d η U).map (obs η U T a n) := by
  have h : (fun y => weight a a n (T.time n y) y) = 1 := by
    funext y
    simp [weight]
  rw [tilted,h,withDensity_one]

theorem solution {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U)
    (a b : Vec d) (n : ℕ) :
    let M := fun u => sequenceLaw T (jumpVector η U) (jumpProduct d η U) u
    (M a).map (clip n) = ((M b).map (clip n)).withDensity (fun y => ENNReal.ofReal
      (Real.exp ((taxicab (y n - b) - taxicab (y n - a)) / T.time n y))) := by
  let M := fun u => sequenceLaw T (jumpVector η U) (jumpProduct d η U) u
  have he (u : Vec d) : (M u).map (clip n) = (jumpProduct d η U).map (obs η U T u n) := by
    have hc : Measurable (clip (Y := Vec d) n) := by unfold clip;fun_prop
    unfold M sequenceLaw
    rw [Measure.map_map hc (sample_meas (jmeas η U) T u)]
    rfl
  dsimp only
  rw [he,he,← tilted_self]
  change tilted η U T a a n = tilted η U T a b n
  ext s hs
  have ha := tilted_limit η U hη hU T ht a a n s hs
  have hb := tilted_limit η U hη hU T ht a b n s hs
  refine tendsto_nhds_unique (ha.congr' (Eventually.of_forall (fun k => ?_))) hb
  rw [tilted_self]
  exact congrArg (fun μ : Measure (Trace d) => μ s) (rounded_law η U hη hU T ht a b n k)
