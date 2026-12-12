-- Prove2me | solution 1 for ExPostPrivacy.adaptive_bridge_step
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:13:37.95537+00:00
-- url     : https://prove2.me/submissions/761a86ba-dadb-4b94-ad9f-c31c6d48dbf9

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {B : ℝ≥0 → Ω → Vec d}

private def sig (s t : ℝ≥0) := Real.sqrt (((s:ℝ)-t)*t/s)
private def resid (B : ℝ≥0 → Ω → Vec d) (s t : ℝ≥0) (w : Ω) :=
  B t w - ((t:ℝ)/s) • B s w
private def fut (B : ℝ≥0 → Ω → Vec d) (s : ℝ≥0) (w : Ω) (i : Fin d) (u : Set.Ici s) :=
  B u.val w i
private abbrev gauss (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private theorem scalar_indep {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal X μ)
    {s t : ℝ≥0} (ht : 0 < t) (hst : t ≤ s) :
    IndepFun (fun w => X t w - ((t:ℝ)/s) * X s w) (fun w (u : Set.Ici s) => X u.val w) μ := by
  have hs := ht.trans_le hst
  let r := 1 / t - 1 / s
  let U : Set.Ici s → Set.Iic (1 / s) :=
    fun u => ⟨1/u.val, one_div_le_one_div_of_le hs u.property⟩
  let f := fun z : ℝ≥0 → ℝ => (t:ℝ) * z r
  let g := fun (y : Set.Iic (1/s) → ℝ) (u : Set.Ici s) => (u.val:ℝ) * y (U u)
  have hi := (h.inv.indepFun_shift (1/s)).comp (φ := f) (ψ := g)
    (by unfold f; fun_prop) (by unfold g; fun_prop)
  have hr : 1 / s + r = 1 / t := add_tsub_cancel_of_le (one_div_le_one_div_of_le ht hst)
  have hf : (f ∘ fun w x => ((1 / s + x : ℝ≥0):ℝ) * X (1 / (1 / s + x)) w -
      ((1 / s : ℝ≥0):ℝ) * X (1 / (1 / s)) w) = fun w => X t w - ((t:ℝ)/s) * X s w := by
    funext w
    simp only [Function.comp_apply, f, hr, one_div_one_div, NNReal.coe_div, NNReal.coe_one]
    have ht' : (0:ℝ) < t := ht
    field_simp
  have hg : (g ∘ fun w (u : Set.Iic (1/s)) => (u.val:ℝ) * X (1/u.val) w) =
      fun w (u : Set.Ici s) => X u.val w := by
    funext w u
    simp only [Function.comp_apply, g, U, one_div_one_div, NNReal.coe_div, NNReal.coe_one]
    have hu : (0:ℝ) < u.val := hs.trans_le u.property
    field_simp
  rw [← hf, ← hg]
  exact hi

private theorem scalar_map {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal X μ)
    {s t : ℝ≥0} (ht : 0 < t) (hst : t ≤ s) :
    μ.map (fun w => X t w - ((t:ℝ)/s) * X s w) =
      (gaussianReal 0 1).map (fun z => sig s t * z) := by
  have hs : (0:ℝ) < s := ht.trans_le hst
  have ht' : (0:ℝ) < t := ht
  have hst' : (t:ℝ) ≤ s := hst
  let Y := fun r w => (r:ℝ≥0) * X (1/r) w
  have he : (fun w => X t w - ((t:ℝ)/s) * X s w) =
      (fun z : ℝ => (t:ℝ) * z) ∘ (Y (1/t) - Y (1/s)) := by
    funext w
    simp only [Function.comp_apply, Y, Pi.sub_apply, one_div_one_div, NNReal.coe_div, NNReal.coe_one]
    field_simp
  have hm : HasLaw (Y (1/t) - Y (1/s)) (gaussianReal 0 (nndist ((1/t:ℝ≥0):ℝ) ((1/s:ℝ≥0):ℝ))) μ := h.inv.hasLaw_sub (1/t) (1/s)
  rw [he, ← AEMeasurable.map_map_of_aemeasurable (g := fun z : ℝ => (t:ℝ) * z) (by fun_prop) hm.aemeasurable, hm.map_eq,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, coe_nndist, NNReal.coe_div, NNReal.coe_one, Real.dist_eq]
  change (t:ℝ)^2 * |1 / (t:ℝ) - 1 / (s:ℝ)| = Real.sqrt (((s:ℝ)-t)*t/s)^2
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le ht' hst')),
    Real.sq_sqrt (by have := sub_nonneg.mpr hst'; positivity)]
  field_simp

private theorem meas_eval (hB : VectorBM B μ) (t : ℝ≥0) : Measurable (B t) :=
  hB.2.1.comp (measurable_const.prodMk measurable_id)

private theorem meas_resid (hB : VectorBM B μ) (s t : ℝ≥0) : Measurable (resid B s t) :=
  (meas_eval hB t).sub ((meas_eval hB s).const_smul ((t:ℝ)/s))

private theorem vec_indep (hB : VectorBM B μ) {s t : ℝ≥0} (ht : 0 < t) (hst : t ≤ s) :
    IndepFun (fut B s) (resid B s t) μ ∧
    μ.map (resid B s t) = (gauss d).map (fun z => sig s t • z) := by
  have : IsProbabilityMeasure μ := hB.1
  let F := fun i w => fut B s w i
  let R := fun i w => resid B s t w i
  have hf (i : Fin d) : Measurable (F i) :=
    measurable_pi_lambda _ (fun u => (measurable_pi_apply i).comp (meas_eval hB u.val))
  have hr (i : Fin d) : Measurable (R i) :=
    (measurable_pi_apply i).comp (meas_resid hB s t)
  have ifr : iIndepFun (fun i w => (F i w, R i w)) μ :=
    hB.2.2.2.comp (γ := fun _ => (Set.Ici s → ℝ) × ℝ)
      (fun _ z => (fun u => z u.val, z t - ((t:ℝ)/s) * z s)) (by intro; fun_prop)
  have iF : iIndepFun F μ := ifr.comp (γ := fun _ => Set.Ici s → ℝ)
    (fun _ => Prod.fst) (fun _ => measurable_fst)
  have iR : iIndepFun R μ := ifr.comp (γ := fun _ => ℝ)
    (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hF : μ.map (fut B s) = Measure.pi (fun i => μ.map (F i)) :=
    iF.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  have hR : μ.map (resid B s t) = Measure.pi (fun i => μ.map (R i)) :=
    iR.map_fun_eq_pi_map (fun i => (hr i).aemeasurable)
  constructor
  · have : ∀ i, IsProbabilityMeasure (μ.map (F i)) :=
      fun i => Measure.isProbabilityMeasure_map (hf i).aemeasurable
    have : ∀ i, IsProbabilityMeasure (μ.map (R i)) :=
      fun i => Measure.isProbabilityMeasure_map (hr i).aemeasurable
    apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_lambda _ hf).aemeasurable (meas_resid hB s t).aemeasurable).mpr
    have hfr (i : Fin d) : μ.map (fun w => (F i w, R i w)) = (μ.map (F i)).prod (μ.map (R i)) :=
      (scalar_indep (hB.2.2.1 i).toIsPreBrownianReal ht hst).symm.map_prod_eq_prod_map_map
        (hf i).aemeasurable (hr i).aemeasurable
    have he := ifr.map_fun_eq_pi_map (fun i => ((hf i).prodMk (hr i)).aemeasurable)
    simp_rw [hfr] at he
    have e := measurePreserving_arrowProdEquivProdArrow _ _ (Fin d)
      (fun i => μ.map (F i)) (fun i => μ.map (R i))
    change μ.map (fun w => (fut B s w, resid B s t w)) = (μ.map (fut B s)).prod _
    rw [hF, hR, ← e.map_eq, ← he, Measure.map_map e.measurable
      (measurable_pi_lambda _ (fun i => (hf i).prodMk (hr i)))]
    rfl
  · let f := fun (_ : Fin d) (z : ℝ) => sig s t * z
    have hm (i : Fin d) : Measurable (f i) := measurable_const.mul measurable_id
    have : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).map (f i)) :=
      fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable
    have hv (i : Fin d) : μ.map (R i) = (gaussianReal 0 1).map (f i) :=
      scalar_map (hB.2.2.1 i).toIsPreBrownianReal ht hst
    rw [hR]
    simp_rw [hv]
    exact (Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := f) (fun i => (hm i).aemeasurable)).symm

private def idx (m : ℕ) (x : ℝ≥0) : ℕ := ⌊(x:ℝ)⁻¹ * (m+1)⌋₊
private def lvl (m k : ℕ) : ℝ≥0 := ((m:ℝ≥0)+1) / (k+1)
private def lo (m : ℕ) (x : ℝ≥0) := lvl m (idx m x)
private theorem idx_meas (m : ℕ) : Measurable (idx m) := by
  unfold idx
  apply Measurable.nat_floor
  fun_prop
private theorem lo_meas (m : ℕ) : Measurable (lo m) :=
  (measurable_of_countable (lvl m)).comp (idx_meas m)
private theorem lo_pos (m : ℕ) (x : ℝ≥0) : 0 < lo m x := by
  unfold lo lvl
  positivity
private theorem lo_le (m : ℕ) {x : ℝ≥0} (hx : 0 < x) : lo m x ≤ x := by
  have hx' : (0:ℝ) < x := hx
  rw [← NNReal.coe_le_coe]
  simp only [lo, lvl, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact (div_le_iff₀ (by positivity)).mpr
    ((inv_mul_le_iff₀ hx').mp (Nat.lt_floor_add_one _).le)
private theorem lo_mono (m : ℕ) {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : lo m x ≤ lo m y := by
  have hi : idx m y ≤ idx m x := by
    have hi' := one_div_le_one_div_of_le (show (0:ℝ) < x from hx) (show (x:ℝ) ≤ y from h)
    simp only [one_div] at hi'
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hi' (by positivity))
  unfold lo lvl
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
private theorem lo_tendsto {x : ℝ≥0} (hx : 0 < x) : Tendsto (fun m => lo m x) atTop (𝓝 x) := by
  have hx' : (0:ℝ) < x := hx
  have hg : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hx'.le)).comp hg
  have h' := (h.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hg)).inv₀ (by positivity)
  apply NNReal.tendsto_coe.mp
  simpa only [lo, lvl, idx, Function.comp_apply, NNReal.coe_div, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_one, ← add_div, inv_div, add_zero, inv_inv] using h'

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
    sample T B a w n = a + B (T.time n (sample T B a w)) w := by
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
  have ht : T.time n (collected T Z n) = T.time n (sample T B a w) := by
    apply T.past n
    intro i hi
    exact old n i hi
  rw [← ht]
  change collected T Z (n+1) n = _
  rw [collected, Function.update_self]

private def pref (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (n : ℕ) (w : Ω) :=
  clip n (sample T B a w)

private theorem meas_clip (n : ℕ) : Measurable (clip n (Y := Vec d)) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n))

private theorem meas_pref (T : Clock d) (a : Vec d) (n : ℕ) (hB : Measurable (Function.uncurry B)) :
    Measurable (pref T B a n) := (meas_clip n).comp (sample_meas hB T a)

omit [MeasurableSpace Ω] in
private theorem pref_time (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (n i : ℕ)
    (w : Ω) (hi : i ≤ n+1) : T.time i (pref T B a n w) = T.time i (sample T B a w) := by
  apply T.past
  intro j hj
  simp only [pref, clip, min_eq_left (show j ≤ n by omega)]

omit [MeasurableSpace Ω] in
private theorem pref_congr (T : Clock d) (a : Vec d) (n : ℕ) (w : Ω)
    {D : ℝ≥0 → Ω → Vec d} {s : ℝ≥0} (hs : s ≤ T.time n (pref T B a n w))
    (hBD : ∀ u, s ≤ u → B u w = D u w) :
    pref T B a n w = pref T D a n w := by
  rw [pref_time T B a n n w (by omega)] at hs
  have base : ∀ i, i ≤ n → sample T B a w i = sample T D a w i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have h := T.past i (sample T B a w) (sample T D a w) (fun j hj => ih j hj (by omega))
      rw [sample_at B, sample_at D, ← h, hBD _ (hs.trans (T.dec _ hi))]
  funext i
  exact base _ (min_le_right _ _)

private def key (T : Clock d) (n m : ℕ) (y : Trace d) :=
  (idx m (T.time n y), idx m (T.time (n+1) y))

private theorem key_meas (T : Clock d) (n m : ℕ) : Measurable (key T n m) :=
  ((idx_meas m).comp (T.meas n)).prodMk ((idx_meas m).comp (T.meas (n+1)))

omit [MeasurableSpace Ω] in
private theorem cell_meas (hc : ∀ w, Continuous (fun t => B t w))
    (T : Clock d) (a : Vec d) (n m : ℕ) (k : ℕ × ℕ) {A : Set (Trace d)} (hA : MeasurableSet A) :
    MeasurableSet[MeasurableSpace.comap (fut B (lvl m k.1)) inferInstance]
      {w | pref T B a n w ∈ A ∧ key T n m (pref T B a n w) = k} := by
  let s := lvl m k.1
  let D := fun u w => B (max s u) w
  have he (w : Ω) (u : ℝ≥0) (hu : s ≤ u) : B u w = D u w := by simp [D, max_eq_right hu]
  have hx (X : ℝ≥0 → Ω → Vec d) (w : Ω) (h : key T n m (pref T X a n w) = k) :
      s ≤ T.time n (pref T X a n w) := by
    unfold s
    rw [← h]
    exact lo_le m (T.pos _ _)
  have hset : {w | pref T B a n w ∈ A ∧ key T n m (pref T B a n w) = k} =
      {w | pref T D a n w ∈ A ∧ key T n m (pref T D a n w) = k} := by
    ext w
    constructor
    · intro h
      simp only [Set.mem_ofPred_eq, ← pref_congr T a n w (hx B w h.2) (he w)]
      exact h
    · intro h
      simp only [Set.mem_ofPred_eq, ← pref_congr T a n w (hx D w h.2) (fun u hu => (he w u hu).symm)]
      exact h
  rw [hset]
  let : MeasurableSpace Ω := MeasurableSpace.comap (fut B s) inferInstance
  have hf : Measurable (fut B s) := Measurable.of_comap_le le_rfl
  have hd (u : ℝ≥0) : Measurable (D u) := measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply (⟨max s u, le_max_left s u⟩ : Set.Ici s)).comp ((measurable_pi_apply i).comp hf))
  have hdc (w : Ω) : Continuous (fun u => D u w) := (hc w).comp (continuous_const.max continuous_id)
  have hp := meas_pref T a n (measurable_uncurry_of_continuous_of_measurable hdc hd)
  exact (hp hA).inter (((key_meas T n m).comp hp) (measurableSet_singleton k))

private theorem split_law (P : Measure Ω) {Y : Ω → Trace d} {R : Ω → Vec d}
    {K : Trace d → ℕ × ℕ} (hy : Measurable Y) (hr : Measurable R) (hk : Measurable K)
    {A : Set (Trace d)} {U : Set (Vec d)} (ha : MeasurableSet A) (hu : MeasurableSet U) :
    (P.map (fun w => (Y w,R w))) (A ×ˢ U) =
      ∑' k, P ({w | Y w ∈ A ∧ K (Y w) = k} ∩ R ⁻¹' U) := by
  rw [Measure.map_apply (hy.prodMk hr) (ha.prod hu)]
  let E := fun k => {w | Y w ∈ A ∧ K (Y w) = k} ∩ R ⁻¹' U
  have hp : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun w hi hj => hij (hi.1.2.symm.trans hj.1.2))
  have hm (k : ℕ × ℕ) : MeasurableSet (E k) :=
    ((hy ha).inter ((hk.comp hy) (measurableSet_singleton k))).inter (hr hu)
  rw [← measure_iUnion hp hm]
  apply congrArg (fun s => P s)
  ext w
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨K (Y w), ⟨h.1,rfl⟩, h.2⟩
  · intro h
    obtain ⟨_,hw⟩ := Set.mem_iUnion.mp h
    exact ⟨hw.1.1,hw.2⟩

private def inn (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (n : ℕ) (l : ℝ≥0 → ℝ≥0)
    (w : Ω) :=
  resid B (l (T.time n (pref T B a n w))) (l (T.time (n+1) (pref T B a n w))) w

private def noise (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (n : ℕ) (l : ℝ≥0 → ℝ≥0)
    (p : Ω × Vec d) :=
  sig (l (T.time n (pref T B a n p.1))) (l (T.time (n+1) (pref T B a n p.1))) • p.2

private theorem inn_meas (T : Clock d) (a : Vec d) (n : ℕ) (hB : VectorBM B μ)
    {l : ℝ≥0 → ℝ≥0} (hl : Measurable l) : Measurable (inn T B a n l) := by
  have h (i : ℕ) := hl.comp ((T.meas i).comp (meas_pref T a n hB.2.1))
  have he (i : ℕ) : Measurable (fun w => B (l (T.time i (pref T B a n w))) w) :=
    hB.2.1.comp ((h i).prodMk measurable_id)
  have hq : Measurable (fun w => (l (T.time (n+1) (pref T B a n w)):ℝ) /
      l (T.time n (pref T B a n w))) :=
    (NNReal.continuous_coe.measurable.comp (h (n+1))).div
      (NNReal.continuous_coe.measurable.comp (h n))
  exact (he (n+1)).sub (hq.smul (he n))

private theorem noise_meas (T : Clock d) (a : Vec d) (n : ℕ) (hB : VectorBM B μ)
    {l : ℝ≥0 → ℝ≥0} (hl : Measurable l) : Measurable (noise T B a n l) := by
  have h (i : ℕ) : Measurable (fun p : Ω × Vec d => (l (T.time i (pref T B a n p.1)):ℝ)) := (NNReal.continuous_coe.measurable.comp
    (hl.comp ((T.meas i).comp (meas_pref T a n hB.2.1)))).comp (measurable_fst (β := Vec d))
  exact (Real.continuous_sqrt.measurable.comp
    ((((h n).sub (h (n+1))).mul (h (n+1))).div (h n))).smul measurable_snd

private theorem grid_eq (hB : VectorBM B μ) (hc : ∀ w, Continuous (fun t => B t w))
    (T : Clock d) (a : Vec d) (n m : ℕ) :
    μ.map (fun w => (pref T B a n w, inn T B a n (lo m) w)) =
    (μ.prod (gauss d)).map (fun p => (pref T B a n p.1, noise T B a n (lo m) p)) := by
  have : IsProbabilityMeasure μ := hB.1
  let Y := pref T B a n
  have hy : Measurable Y := meas_pref T a n hB.2.1
  apply Measure.ext_prod
  intro A U ha hu
  rw [split_law μ hy (inn_meas T a n hB (lo_meas m)) (key_meas T n m) ha hu,
    split_law (μ.prod (gauss d)) (Y := fun p => Y p.1) (hy.comp measurable_fst) (noise_meas T a n hB (lo_meas m)) (key_meas T n m) ha hu]
  apply tsum_congr
  intro k
  let E := {w | Y w ∈ A ∧ key T n m (Y w) = k}
  let s := lvl m k.1
  let t := lvl m k.2
  have he (w : Ω) (hw : w ∈ E) : lo m (T.time n (Y w)) = s ∧ lo m (T.time (n+1) (Y w)) = t := by
    unfold s t
    rw [← hw.2]
    exact ⟨rfl,rfl⟩
  have he1 : E ∩ (inn T B a n (lo m)) ⁻¹' U = E ∩ (resid B s t) ⁻¹' U := by
    apply Set.ext
    intro w
    apply and_congr_right
    intro hw
    change resid B (lo m (T.time n (Y w))) (lo m (T.time (n+1) (Y w))) w ∈ U ↔ _
    rw [(he w hw).1,(he w hw).2]
    rfl
  have he2 : (Prod.fst ⁻¹' E) ∩ (noise T B a n (lo m)) ⁻¹' U =
      E ×ˢ ((fun z => sig s t • z) ⁻¹' U) := by
    apply Set.ext
    intro p
    apply and_congr_right
    intro hw
    change sig (lo m (T.time n (Y p.1))) (lo m (T.time (n+1) (Y p.1))) • p.2 ∈ U ↔ _
    rw [(he p.1 hw).1,(he p.1 hw).2]
    rfl
  change μ (E ∩ (inn T B a n (lo m)) ⁻¹' U) = (μ.prod (gauss d))
    ((Prod.fst ⁻¹' E) ∩ (noise T B a n (lo m)) ⁻¹' U)
  rw [he1,he2, Measure.prod_prod]
  by_cases h : E.Nonempty
  · obtain ⟨w,hw⟩ := h
    have ht : 0 < t := (he w hw).2 ▸ lo_pos m _
    have hst : t ≤ s := by
      rw [← (he w hw).1, ← (he w hw).2]
      exact lo_mono m (T.pos _ _) (T.dec _ (Nat.le_succ _))
    obtain ⟨hi,hm⟩ := vec_indep hB ht hst
    have hs : Measurable (fun z : Vec d => sig s t • z) := by fun_prop
    rw [hi.meas_inter (cell_meas hc T a n m k ha)
      (show MeasurableSet[MeasurableSpace.comap (resid B s t) inferInstance] ((resid B s t) ⁻¹' U) from
        ⟨U, hu, rfl⟩), ← Measure.map_apply (meas_resid hB _ _) hu, hm, Measure.map_apply hs hu]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private theorem map_lim {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [HasOuterApproxClosed E] [BorelSpace E] {Ω' : Type} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → E} {Y : Ω' → E} {F : ℕ → Ω → E} {G : ℕ → Ω' → E}
    (hx : Measurable X) (hy : Measurable Y)
    (hf : ∀ m, Measurable (F m)) (hg : ∀ m, Measurable (G m))
    (hf' : ∀ w, Tendsto (fun m => F m w) atTop (𝓝 (X w)))
    (hg' : ∀ w, Tendsto (fun m => G m w) atTop (𝓝 (Y w)))
    (he : ∀ m, μ.map (F m) = ν.map (G m)) : μ.map X = ν.map Y := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hx.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hy.aemeasurable f.continuous.aestronglyMeasurable]
  have hL := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => ‖f‖)
    (F := fun m w => f (F m w)) (f := fun w => f (X w))
    (fun m => (f.continuous.measurable.comp (hf m)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (ae_of_all _ fun w => (f.continuous.tendsto _).comp (hf' w))
  have hR := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => ‖f‖)
    (F := fun m w => f (G m w)) (f := fun w => f (Y w))
    (fun m => (f.continuous.measurable.comp (hg m)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (ae_of_all _ fun w => (f.continuous.tendsto _).comp (hg' w))
  have h : (fun m => ∫ w, f (F m w) ∂μ) = fun m => ∫ w, f (G m w) ∂ν := by
    funext m
    rw [← integral_map (hf m).aemeasurable f.continuous.aestronglyMeasurable, he m,
      integral_map (hg m).aemeasurable f.continuous.aestronglyMeasurable]
  rw [h] at hL
  exact tendsto_nhds_unique hL hR

private theorem adapt_eq (hB : VectorBM B μ) (hc : ∀ w, Continuous (fun t => B t w))
    (T : Clock d) (a : Vec d) (n : ℕ) :
    μ.map (fun w => (pref T B a n w, inn T B a n id w)) =
    (μ.prod (gauss d)).map (fun p => (pref T B a n p.1, noise T B a n id p)) := by
  have : IsProbabilityMeasure μ := hB.1
  have hy := meas_pref T a n hB.2.1
  have ht (i : ℕ) (w : Ω) := lo_tendsto (T.pos i (pref T B a n w))
  have hr (i : ℕ) (w : Ω) := NNReal.tendsto_coe.mpr (ht i w)
  have hs (w : Ω) : (T.time n (pref T B a n w):ℝ) ≠ 0 :=
    ne_of_gt (show (0:ℝ) < T.time n (pref T B a n w) from T.pos _ _)
  refine map_lim (hy.prodMk (inn_meas T a n hB measurable_id))
    ((hy.comp measurable_fst).prodMk (noise_meas T a n hB measurable_id))
    (fun m => hy.prodMk (inn_meas T a n hB (lo_meas m)))
    (fun m => (hy.comp measurable_fst).prodMk (noise_meas T a n hB (lo_meas m)))
    ?_ ?_ (grid_eq hB hc T a n)
  · intro w
    have hb (i : ℕ) := ((hc w).tendsto _).comp (ht i w)
    exact tendsto_const_nhds.prodMk_nhds
      ((hb (n+1)).sub (((hr (n+1) w).div (hr n w) (hs w)).smul (hb n)))
  · intro p
    have hs' := (Real.continuous_sqrt.tendsto _).comp
      ((((hr n p.1).sub (hr (n+1) p.1)).mul (hr (n+1) p.1)).div (hr n p.1) (hs p.1))
    exact tendsto_const_nhds.prodMk_nhds (hs'.smul tendsto_const_nhds)

private def appendVal (T : Clock d) (a : Vec d) (n : ℕ) (p : Trace d × Vec d) : Trace d :=
  fun i => if i ≤ n then p.1 i else
    a + ((T.time (n+1) p.1:ℝ) / T.time n p.1) • (p.1 n - a) + p.2

private def appendNoise (T : Clock d) (a : Vec d) (n : ℕ) (p : Trace d × Vec d) : Trace d :=
  appendVal T a n (p.1, sig (T.time n p.1) (T.time (n+1) p.1) • p.2)

private theorem append_meas (T : Clock d) (a : Vec d) (n : ℕ) :
    Measurable (appendVal T a n) ∧ Measurable (appendNoise T a n) := by
  have h (i : ℕ) : Measurable (fun p : Trace d × Vec d => (T.time i p.1:ℝ)) :=
    (NNReal.continuous_coe.measurable.comp (T.meas i)).comp measurable_fst
  have hv : Measurable (appendVal T a n) := by
    apply measurable_pi_lambda
    intro i
    unfold appendVal
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_const.add (((h (n+1)).div (h n)).smul
        (((measurable_pi_apply _).comp measurable_fst).sub measurable_const))).add measurable_snd
  have hs : Measurable (fun p : Trace d × Vec d => sig (T.time n p.1) (T.time (n+1) p.1)) :=
    Real.continuous_sqrt.measurable.comp ((((h n).sub (h (n+1))).mul (h (n+1))).div (h n))
  exact ⟨hv, hv.comp (measurable_fst.prodMk (hs.smul measurable_snd))⟩

omit [MeasurableSpace Ω] in
private theorem append_eq (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (n : ℕ) :
    appendVal T a n ∘ (fun w => (pref T B a n w, inn T B a n id w)) = pref T B a (n+1) := by
  funext w i
  by_cases hi : i ≤ n
  · simp only [Function.comp_apply, appendVal, if_pos hi, pref, clip,
      min_eq_left hi, min_eq_left (show i ≤ n+1 by omega)]
  simp only [Function.comp_apply, appendVal, if_neg hi, inn, id_eq, resid]
  have h1 := pref_time T B a n n w (by omega)
  have h2 := pref_time T B a n (n+1) w le_rfl
  rw [h1, h2]
  simp only [pref, clip, min_self, min_eq_right (show n+1 ≤ i by omega)]
  rw [sample_at B T a w n, sample_at B T a w (n+1), add_sub_cancel_left]
  abel

private theorem step_cont (hB : VectorBM B μ) (hc : ∀ w, Continuous (fun t => B t w))
    (T : Clock d) (a : Vec d) (n : ℕ) :
    (sequenceLaw T B μ a).map (clip (n+1)) =
      (((sequenceLaw T B μ a).map (clip n)).prod (gauss d)).map (appendNoise T a n) := by
  have : IsProbabilityMeasure μ := hB.1
  have hy := meas_pref T a n hB.2.1
  obtain ⟨hv,hn⟩ := append_meas T a n
  have hfst : Measurable (fun p : Ω × Vec d => pref T B a n p.1) := hy.comp measurable_fst
  have he := congrArg (fun P => Measure.map (appendVal T a n) P) (adapt_eq hB hc T a n)
  rw [Measure.map_map hv (hy.prodMk (inn_meas T a n hB measurable_id)),
    Measure.map_map hv (hfst.prodMk (noise_meas T a n hB measurable_id)),
    append_eq T B a n] at he
  have hp (j : ℕ) : (sequenceLaw T B μ a).map (clip j) = μ.map (pref T B a j) :=
    Measure.map_map (meas_clip j) (sample_meas hB.2.1 T a)
  have hg : (μ.map (pref T B a n)).prod (gauss d) =
      (μ.prod (gauss d)).map (Prod.map (pref T B a n) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (gauss d) hy measurable_id
  rw [hp, hp, hg, Measure.map_map hn (hy.prodMap measurable_id)]
  exact he

private theorem cont_version (hB : VectorBM B μ) :
    ∃ C : ℝ≥0 → Ω → Vec d, VectorBM C μ ∧ (∀ w, Continuous (fun t => C t w)) ∧
      ∀ᵐ w ∂μ, ∀ t, B t w = C t w := by
  have ha : ∀ᵐ w ∂μ, ∀ j, Continuous (fun t => B t w j) :=
    ae_all_iff.mpr (fun j => (hB.2.2.1 j).cont)
  obtain ⟨S,hS,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  classical
  let C := fun t w => if w ∈ S then (0 : Vec d) else B t w
  have hc (w : Ω) : Continuous (fun t => C t w) := by
    by_cases h : w ∈ S
    · simp only [C, if_pos h]
      exact continuous_const
    · simp only [C, if_neg h]
      exact continuous_pi (not_not.mp (fun hn => h (hS hn)))
  have he : ∀ᵐ w ∂μ, ∀ t, B t w = C t w := by
    have hw : ∀ᵐ w ∂μ, w ∉ S := by rw [ae_iff]; simp only [not_not]; exact h0
    filter_upwards [hw] with w h
    simp only [C, if_neg h, implies_true]
  refine ⟨C,⟨hB.1, ?_, ?_, ?_⟩,hc,he⟩
  · apply measurable_uncurry_of_continuous_of_measurable hc
    intro t
    exact Measurable.ite hm measurable_const (meas_eval hB t)
  · intro j
    refine ⟨(hB.2.2.1 j).toIsPreBrownianReal.congr ?_, ae_of_all _ (fun w =>
      (continuous_apply j).comp (hc w))⟩
    intro t
    filter_upwards [he] with w h
    exact congrFun (h t) j
  · refine iIndepFun.congr ?_ hB.2.2.2
    intro i
    filter_upwards [he] with w h
    exact funext (fun t => congrFun (h t) i)

theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) (n : ℕ) :
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    (sequenceLaw T B μ a).map (clip (n+1)) =
      (((sequenceLaw T B μ a).map (clip n)).prod γ).map
      (fun p : Trace d × Vec d =>
        let y := p.1
        let s : ℝ := T.time n y
        let t : ℝ := T.time (n+1) y
        fun i => if i ≤ n then y i else
          a + (t/s) • (y n - a) + Real.sqrt ((s-t)*t/s) • p.2) := by
  obtain ⟨C,hC,hc,he⟩ := cont_version hB
  have h : sequenceLaw T B μ a = sequenceLaw T C μ a := by
    apply Measure.map_congr
    filter_upwards [he] with w hw
    have hz : (fun t => a + B t w) = fun t => a + C t w := by
      funext t
      rw [hw t]
    change sample T B a w = sample T C a w
    unfold sample
    rw [hz]
  rw [h]
  exact step_cont hC hc T a n
