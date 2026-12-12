-- Prove2me | solution 1 for ExPostPrivacy.laplace_test_mass
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:20:23.371631+00:00
-- url     : https://prove2.me/submissions/afc8ca9b-103b-4612-a17e-178aaa5c89c5

import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test
import Theorems.hex_66.hex_c0.Thm_ExPostPrivacy_laplace_prefix
open MeasureTheory ProbabilityTheory Finset ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section
private def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ex_add (s t : ℝ) : ex (s+t) = ex s * ex t := by
  unfold ex
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem ex_pow (s t : ℝ) : ex s ^ t = ex (s*t) := by
  unfold ex
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]

private theorem ex_fin (s : ℝ) : ex s ≠ ⊤ := ENNReal.ofReal_ne_top
private theorem ex_pos (s : ℝ) : 0 < ex s := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
private theorem ex_zero : ex 0 = 1 := by simp [ex]


private theorem noise_up (s D : ℝ) (hs : 0 < s) (hd : 0 ≤ D) (U V : Set ℝ)
    (hu : MeasurableSet U) (hv : MeasurableSet V) (h : ∀ x ∈ U, D+x ∈ V) :
    ex (-(D/s)) * PrivLearn.Generic.laplace s U ≤ PrivLearn.Generic.laplace s V := by
  let d := fun x : ℝ => ENNReal.ofReal (Real.exp (-|x|/s)/(2*s))
  unfold PrivLearn.Generic.laplace
  rw [withDensity_apply _ hu, withDensity_apply _ hv, ← lintegral_indicator hu, ← lintegral_indicator hv,
    ← lintegral_const_mul' _ _ (ex_fin _), ← lintegral_add_left_eq_self (V.indicator d) D]
  apply lintegral_mono
  intro x
  change ex (-(D/s)) * U.indicator d x ≤ V.indicator d (D+x)
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h x hx)]
    unfold d ex
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [abs_add_le D x, abs_of_nonneg hd]) hs.le
  · rw [Set.indicator_of_notMem hx,mul_zero]
    exact zero_le

private def tests (n : ℕ) (b : Bool) (j : ℕ) (v : ℝ) : Prop :=
  (j < n → v < 0) ∧ (j = n → (0 ≤ v ↔ b = true))

private theorem test_meas {Z : Type} [MeasurableSpace Z] (n : ℕ) (b : Bool) (j : ℕ)
    {v : Z → ℝ} (hv : Measurable v) : MeasurableSet {z | tests n b j (v z)} := by
  have hu := measurableSet_lt hv (measurable_const (a := (0:ℝ)))
  have hw := measurableSet_le (measurable_const (a := (0:ℝ))) hv
  rcases lt_trichotomy j n with hj|hj|hj
  · simpa [tests,hj,hj.ne] using hu
  · subst j
    cases b
    · simpa [tests] using hu
    · simpa [tests] using hw
  · simp [tests,hj.not_gt,hj.ne']

private theorem mark_compare {k : ℕ} (n : ℕ) (hn : n ≤ k) (b : Bool) (D : ℝ) (hd : 0 < D)
    (v v' s m : Fin (k+1) → ℝ) (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (hg : Schedule) (hmul : ∀ i, m i * s i = 2 * hg.t i.val)
    (hsens : ∀ i, |v i - v' i| ≤ D) (w : Trace 1) :
    let P := Measure.pi fun i => PrivLearn.Generic.laplace (s i)
    ex (-(D/hg.t n)) * P {z | ∀ j, tests n b j.val (v j + m j * z j - w j.val 0)} ≤
      P {z | ∀ j, tests n b j.val (v' j + m j * z j - (D + w j.val 0))} := by
  let i : Fin (k+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  let A (j : Fin (k+1)) := {z : ℝ | tests n b j.val (v j + m j*z - w j.val 0)}
  let B (j : Fin (k+1)) := {z : ℝ | tests n b j.val (v' j + m j*z - (D+w j.val 0))}
  let L := fun j => PrivLearn.Generic.laplace (s j)
  have hsL : ∀ j, SigmaFinite (L j) := by intro j; unfold L PrivLearn.Generic.laplace; infer_instance
  have hh (j : Fin (k+1)) :
      (if j = i then ex (-(D/hg.t n)) else 1) * L j (A j) ≤ L j (B j) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hsens j)
    split
    · next he =>
      subst j
      cases b
      · have he : ex (-(D/hg.t n)) ≤ 1 := by
          rw [← ex_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg hd.le (hg.pos _).le)))
        refine (mul_le_mul_left he _).trans ?_
        rw [one_mul]
        apply measure_mono
        intro z hz
        have ht := (show tests n false n (v i + m i*z - w n 0) from hz).2 rfl
        change tests n false n _
        exact ⟨by simp, fun _ => by simp at ht ⊢; linarith⟩
      · have hv : 0 < m i := hm i
        have hw : 0 < s i := hs i
        have eq : 2*D / m i / s i = D / hg.t n := by
          rw [div_div,hmul]
          change _ = D / hg.t i.val
          exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
        rw [← eq]
        apply noise_up (s i) (2*D/m i) hw (by positivity) _ _
          (test_meas _ _ _ (by fun_prop)) (test_meas _ _ _ (by fun_prop))
        intro z hz
        have ht := (show tests n true n (v i + m i*z - w n 0) from hz).2 rfl
        change tests n true n (v' i + m i * (2 * D / m i + z) - (D + w n 0))
        rw [mul_add, mul_div_cancel₀ _ hv.ne']
        exact ⟨by simp, fun _ => by simp at ht ⊢; linarith⟩
    · next he =>
      rw [one_mul]
      apply measure_mono
      intro z hz
      have hne : j.val ≠ n := fun h => he (Fin.ext h)
      exact ⟨fun h => by linarith [(show tests n b j.val (v j + m j*z - w j.val 0) from hz).1 h],
        fun h => False.elim (hne h)⟩
  have H := Finset.prod_le_prod' (s := Finset.univ) fun j _ => hh j
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ i (fun _ => ex (-(D/hg.t n))),
    if_pos (Finset.mem_univ i), ← Measure.pi_pi L A, ← Measure.pi_pi L B] at H
  simpa [Set.pi,A,B,L] using H


private theorem threshold_integral (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν)
    (n : ℕ) (D : ℝ) (hd : 0 < D) (f f' : Trace 1 → ℝ≥0∞)
    (mf' : Measurable f')
    (hf : ∀ z, f' z = f' (clip n z))
    (h : ∀ w, ex (-(D/g.t n)) * f w ≤ f' (fun j => (fun _ => D) + w j)) :
    ex (-(2*D/g.t n)) * (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, f' w ∂ν := by
  let a := fun x : ℝ => (fun _ : Fin 1 => x)
  let shift := fun x : ℝ => (fun w : Trace 1 => fun i => a x + w i)
  let Q := fun x => (ν.map (shift x)).map (clip n)
  have ms (x : ℝ) : Measurable (shift x) :=
    measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
  have mc : Measurable (clip (Y := Vec 1) n) := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hmap (x : ℝ) : (∫⁻ w, f' w ∂Q x) = ∫⁻ w, f' (shift x w) ∂ν := by
    unfold Q
    rw [lintegral_map mf' mc,lintegral_map (f := fun w => f' (clip n w)) (mf'.comp mc) (ms x)]
    exact lintegral_congr fun w => (hf _).symm
  have hdif : ∀ x x' : ℝ, x = D ∧ x' = 0 → ∑ i, |a x i - a x' i| ≤ D := by
    rintro _ _ ⟨rfl,rfl⟩
    simp [a,abs_of_pos hd]
  have hdp : Q D ≤ ex (D/g.t n) • Q 0 := by
    apply Measure.le_iff.mpr
    intro S hS
    have hh := (laplace_prefix (fun x x' => x = D ∧ x' = 0) a D hd hdif g ν hn).2 n
      D 0 ⟨rfl,rfl⟩ S hS
    rw [Measure.smul_apply, smul_eq_mul]
    simp only [ENNReal.ofReal_zero, add_zero] at hh
    exact hh
  have bound := lintegral_mono' hdp (le_refl f')
  rw [lintegral_smul_measure,smul_eq_mul,hmap,hmap] at bound
  have h0 : shift 0 = id := by funext w i j; simp [shift,a]
  rw [h0] at bound
  rw [show -(2*D/g.t n) = -(D/g.t n)+ -(D/g.t n) by ring, ex_add,mul_assoc]
  have hi : ex (-(D/g.t n)) * (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, f' (shift D w) ∂ν := by
    rw [← lintegral_const_mul' _ _ (ex_fin _)]
    exact lintegral_mono h
  refine (mul_le_mul_right (hi.trans bound) _).trans_eq ?_
  rw [← mul_assoc, ← ex_add,neg_add_cancel,ex_zero,one_mul]
  rfl

private def slices {k : ℕ} (v m : Fin (k+1) → ℝ) (n : ℕ) (b : Bool) :
    Set (Trace 1 × (Fin (k+1) → ℝ)) :=
  {z | ∀ j, tests n b j.val (v j + m j*z.2 j - z.1 j.val 0)}

private theorem mslice {k : ℕ} (v m : Fin (k+1) → ℝ) (n : ℕ) (b : Bool) :
    MeasurableSet (slices v m n b) := by
  simp only [slices, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j => test_meas _ _ _ (by fun_prop))

private theorem slice_bound {k : ℕ} (n : ℕ) (hn : n ≤ k) (b : Bool) (D : ℝ) (hd : 0 < D)
    (v v' s m : Fin (k+1) → ℝ) (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (g : Schedule) (hmul : ∀ i, m i * s i = 2 * g.t i.val)
    (hsens : ∀ i, |v i - v' i| ≤ D) (ν : Measure (Trace 1)) (hl : LaplacePath g ν) :
    let P := ν.prod (Measure.pi fun i => PrivLearn.Generic.laplace (s i))
    ex (-(2*D/g.t n)) * P (slices v m n b) ≤ P (slices v' m n b) := by
  have hi (j : Fin (k+1)) : SigmaFinite (PrivLearn.Generic.laplace (s j)) := by
    unfold PrivLearn.Generic.laplace
    infer_instance
  dsimp only
  rw [Measure.prod_apply (mslice ..),Measure.prod_apply (mslice ..)]
  apply threshold_integral g ν hl n D hd _ _ (measurable_measure_prodMk_left (mslice ..))
  · intro z
    apply congrArg (Measure.pi _)
    ext w
    simp only [slices,Set.mem_preimage,Set.mem_ofPred_eq]
    apply forall_congr'
    intro j
    by_cases h : j.val ≤ n
    · simp [clip,min_eq_left h]
    · simp [tests,not_lt_of_ge (le_of_not_ge h),ne_of_gt (lt_of_not_ge h)]
  · exact mark_compare n hn b D hd v v' s m hs hm g hmul hsens

private theorem lap_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-|x| / t) / (2*t)) := by
  apply Integrable.div_const
  have h : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic (inv_pos.mpr ht) 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv,mul_comm]
  have k : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht)) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv,neg_mul,neg_mul,mul_comm]
  simpa using h.union k

private theorem lap_integral (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x| / t) / (2*t))) = 1 := by
  let f := fun x : ℝ => Real.exp (-|x| / t) / (2*t)
  have hl : (∫ x in Set.Iic (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (t⁻¹*x)/(2*t)) (Set.Iic 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv x,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Iic he,integral_div,
      integral_exp_mul_Iic (inv_pos.mpr ht)]
    simp only [mul_zero,Real.exp_zero,one_div,inv_inv]
    field_simp
  have hu : (∫ x in Set.Ioi (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (-t⁻¹*x)/(2*t)) (Set.Ioi 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv (-x),neg_mul,neg_mul,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div,inv_inv]
    field_simp
  have he : (∫ x, f x) = 1 := by
    rw [← integral_add_compl measurableSet_Iic (lap_integrable t ht),Set.compl_Iic,hl,hu]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (lap_integrable t ht)
    (ae_of_all _ (fun x => by positivity)), he,ENNReal.ofReal_one]



private theorem test_iff {X Y : Type} (k : ℕ) (u : Y → X → ℝ) (τ : ℝ) (x : X)
    (p : (ℕ → Y) × Trace 1 × (Fin (k+1) → ℝ)) (n : ℕ) (b : Bool) :
    ((tested k u τ x p).1, (tested k u τ x p).2.1) = (n,b) ↔
    n ≤ k ∧ (b = false → n = k) ∧
      ∀ j : Fin (k+1), tests n b j.val (u (p.1 j.val) x - τ + 1*p.2.2 j - p.2.1 j.val 0) := by
  classical
  let S := Finset.univ.filter (fun j : Fin (k+1) =>
    τ + p.2.1 j.val 0 ≤ u (p.1 j.val) x + p.2.2 j)
  let v := fun j : Fin (k+1) => u (p.1 j.val) x - τ + 1*p.2.2 j - p.2.1 j.val 0
  have hmem (j : Fin (k+1)) : j ∈ S ↔ 0 ≤ v j := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, v]
    constructor <;> intro h <;> linarith
  have valid (n : ℕ) (b : Bool) :
      (∀ j : Fin (k+1), tests n b j.val (v j)) ↔
        (∀ j ∈ S, n ≤ j.val) ∧ (∀ j : Fin (k+1), j.val = n → (j ∈ S ↔ b = true)) := by
    constructor
    · intro H
      exact ⟨fun j hj => le_of_not_gt fun h => not_lt.mpr ((hmem j).mp hj) ((H j).1 h),
        fun j hj => (hmem j).trans ((H j).2 hj)⟩
    · rintro ⟨l,m⟩ j
      exact ⟨fun h => lt_of_not_ge fun h' => not_lt.mpr (l _ ((hmem j).mpr h')) h,
        fun h => (hmem j).symm.trans (m j h)⟩
  let t := if h : S.Nonempty then ((S.min' h).val,true) else (k,false)
  have hmark : ((tested k u τ x p).1, (tested k u τ x p).2.1) = t := by
    unfold tested
    by_cases h : S.Nonempty
    · simp only [S] at h
      simp only [t,S,dif_pos h]
    · simp only [S] at h
      simp only [t,S,dif_neg h]
  rw [hmark, valid]
  unfold t
  split
  · next hs =>
    constructor
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_of_lt_succ (S.min' hs).isLt, by simp, fun j hj => S.min'_le j hj,
        fun j hj => by rw [show j = S.min' hs from Fin.ext hj]; simp [S.min'_mem hs]⟩
    · rintro ⟨h,miss,hl,hj⟩
      have h₁ := hl _ (S.min'_mem hs)
      cases b
      · have he := miss rfl
        have h₂ := Nat.le_of_lt_succ (S.min' hs).isLt
        exact False.elim (Bool.false_ne_true ((hj _ (by omega)).mp (S.min'_mem hs)))
      · let i : Fin (k+1) := ⟨n, Nat.lt_succ_of_le h⟩
        have hi := (hj i rfl).mpr rfl
        exact Prod.ext (le_antisymm (S.min'_le i hi) h₁) rfl
  · next hs =>
    have he (j : Fin (k+1)) : j ∉ S := fun hj => hs ⟨j,hj⟩
    constructor
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [he]
    · rintro ⟨h,miss,hl,hj⟩
      cases b
      · rw [miss rfl]
      · exact False.elim (he _ ((hj ⟨n,Nat.lt_succ_of_le h⟩ rfl).mpr rfl))


theorem solution {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (k : ℕ) (τ D : ℝ) (hD : 0 < D)
    (u : Y → X → ℝ) (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ D)
    (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν) :
    let P := ν.prod (Measure.pi fun i : Fin (k+1) => PrivLearn.Generic.laplace (2 * g.t i.val))
    let mark := fun x p => ((tested k u τ x p).1, (tested k u τ x p).2.1)
    IsProbabilityMeasure P ∧ (∀ x, Measurable (mark x)) ∧
    (∀ x (i : ℕ × Bool) w v z, clip i.1 w = clip i.1 v →
      (mark x (w,z) = i ↔ mark x (v,z) = i)) ∧
    ∀ x x', adj x x' → ∀ (i : ℕ × Bool) w,
      ENNReal.ofReal (Real.exp (-(2*D / g.t i.1))) * P {z | mark x (w,z) = i} ≤
        P {z | mark x' (w,z) = i} := by
  let L := fun i : Fin (k+1) => PrivLearn.Generic.laplace (2 * g.t i.val)
  have prob (i : Fin (k+1)) : IsProbabilityMeasure (L i) := by
    constructor
    unfold L PrivLearn.Generic.laplace
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lap_integral _ (mul_pos (by norm_num) (g.pos _))
  have := hn.1
  let mark := fun x p => ((tested k u τ x p).1, (tested k u τ x p).2.1)
  have hmk (x : X) : Measurable (mark x) := by
    apply measurable_to_countable'
    rintro ⟨n,b⟩
    change MeasurableSet {p | mark x p = (n,b)}
    simp only [mark,test_iff,Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter fun _ => MeasurableSet.const _
    · apply MeasurableSet.iInter
      intro j
      apply test_meas
      exact ((((hu x).comp ((measurable_pi_apply _).comp measurable_fst)).sub measurable_const).add
        (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd.snd))).sub
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd.fst))
  refine ⟨inferInstance,hmk,?_,?_⟩
  · rintro x ⟨n,b⟩ w v z eq
    simp only [test_iff]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    by_cases h : j.val ≤ n
    · have he := congrFun eq j.val
      simp only [clip,min_eq_left h] at he
      rw [he]
    · simp [tests,not_lt_of_ge (le_of_not_ge h),ne_of_gt (lt_of_not_ge h)]
  · rintro x x' hx ⟨n,b⟩ w
    by_cases hv : n ≤ k ∧ (b = false → n = k)
    · let v := fun (x : X) (j : Fin (k+1)) => u (w j.val) x - τ
      have he (x : X) : {z | mark x (w,z) = (n,b)} = slices (v x) (fun _ => 1) n b := by
        ext z
        simp only [mark,Set.mem_ofPred_eq,test_iff,hv.1,true_and,slices,v]
        exact and_iff_right hv.2
      dsimp only
      change ex (-(2*D/g.t n)) * (ν.prod (Measure.pi L)) {z | mark x (w,z) = (n,b)} ≤
        (ν.prod (Measure.pi L)) {z | mark x' (w,z) = (n,b)}
      rw [he,he]
      apply slice_bound n hv.1 b D hD (v x) (v x') (fun i => 2*g.t i.val) (fun _ => 1)
        (fun i => mul_pos (by norm_num) (g.pos _)) (fun _ => zero_lt_one) g (by simp) _ ν hn
      intro i
      simp only [v,sub_sub_sub_cancel_right]
      exact hs _ _ _ hx
    · have he : {z | mark x (w,z) = (n,b)} = ∅ := by
        ext z
        simp only [mark, Set.mem_ofPred_eq,test_iff,Set.notMem_empty,iff_false]
        exact fun e => hv ⟨e.1,e.2.1⟩
      change ex (-(2*D/g.t n)) * (ν.prod (Measure.pi L)) {z | mark x (w,z) = (n,b)} ≤ _
      rw [he,measure_empty,mul_zero]
      exact zero_le

