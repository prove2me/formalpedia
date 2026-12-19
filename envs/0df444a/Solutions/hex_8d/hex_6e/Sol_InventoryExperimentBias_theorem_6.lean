-- Prove2me | solution 1 for InventoryExperimentBias.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:15:38.311053+00:00
-- url     : https://prove2.me/submissions/6de4d09a-72f8-4563-910b-286f7d23ec97

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

section
variable {N T : ℕ} {M : System N T} {Omega : Type u} [MeasurableSpace Omega]
  {R : InventoryRun M Omega}

private lemma telescope (hRun : IsInventoryRun R) (W : Assignment N T) (ω : Omega) :
    totalReward R W ω = ∑ n, ∑ t, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) := by
  unfold totalReward
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have h : (∑ t : Fin T, (R.inventory W n (t.val + 1) ω - R.inventory W n t.val ω)) =
      R.inventory W n T ω := by
    rw [Fin.sum_univ_eq_sum_range (fun k => R.inventory W n (k+1) ω - R.inventory W n k ω),
      Finset.sum_range_sub (fun k => R.inventory W n k ω), hRun.initial_zero, sub_zero]
  rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [hRun.lost_sales_transition]
  unfold periodReward System.positiveReward System.margin System.totalMargin
  rcases le_total (R.orderUpTo W n t ω) (R.demand n t ω) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

private noncomputable def score (E : Experiment N T) (w : Bool) : ℝ :=
  if w then 1 / E.p else -1 / (1 - E.p)

private noncomputable def cell (E : Experiment N T) (weight : Assignment N T → ℝ)
    (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :=
  ∑ W, weight W * (score E (W n t) * f W)

private lemma observed (hRun : IsInventoryRun R) (W : Assignment N T) (n : Fin N) (t : Fin T)
    (hl : ∀ s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : Integrable (fun ω => M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω)) R.P) :
    (∫ ω, experimentalReward R W n t ω ∂(R.P)) =
      (∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) +
      M.orderCost n * (∫ ω, R.inventory W n t.val ω ∂(R.P)) -
      (if t.val + 1 < T then M.orderCost n * (∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)) else 0) := by
  have hi : Integrable (R.inventory W n t.val) R.P := by
    obtain ⟨k,hk⟩ := t
    cases k with
    | zero => simp [show R.inventory W n 0 = fun _ => 0 from funext (hRun.initial_zero W n)]
    | succ k =>
      let s : Fin T := ⟨k,by omega⟩
      change Integrable (R.inventory W n (s.val+1)) R.P
      rw [funext (hRun.lost_sales_transition W n s)]
      exact hl s
  have ht : Integrable (fun ω => if t.val+1 < T then M.orderCost n *
      max (R.orderUpTo W n t ω - R.demand n t ω) 0 else 0) R.P := by
    by_cases h : t.val+1 < T
    · simp only [h, if_true]; exact (hl t).const_mul _
    · simp [h]
  have eq (ω : Omega) : experimentalReward R W n t ω =
      M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) +
        M.orderCost n * R.inventory W n t.val ω -
        (if t.val+1 < T then M.orderCost n * max (R.orderUpTo W n t ω - R.demand n t ω) 0 else 0) := by
    have he : min (R.orderUpTo W n t ω) (R.demand n t ω) =
        R.orderUpTo W n t ω - max (R.orderUpTo W n t ω - R.demand n t ω) 0 := by
      rcases le_total (R.orderUpTo W n t ω) (R.demand n t ω) with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
      · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    unfold experimentalReward periodReward System.positiveReward System.totalMargin System.margin
    rw [he]
    by_cases h : t.val+1 < T
    · rw [if_neg h.ne, if_pos h]; ring
    · have hh : t.val+1 = T := by omega
      rw [if_pos hh, if_neg h, show R.inventory W n T ω = _ from hh ▸ hRun.lost_sales_transition W n t ω]
      ring
  simp only [eq]
  rw [integral_sub (f := fun ω => M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) +
      M.orderCost n * R.inventory W n t.val ω) (hr.add (hi.const_mul _)) ht, integral_add hr (hi.const_mul _),
    integral_const_mul (M.orderCost n)]
  split_ifs with h
  · simp only [h, if_true, integral_const_mul]
  · simp [h]

private lemma weighted (hRun : IsInventoryRun R) (E : Experiment N T)
    (W : Assignment N T) (n : Fin N)
    (hl : ∀ s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : ∀ s, Integrable (fun ω => M.positiveReward n (R.orderUpTo W n s ω) (R.demand n s ω)) R.P) :
    (∑ t, score E (W n t) * (∫ ω, experimentalReward R W n t ω ∂(R.P))) =
    ∑ t, (score E (W n t) * (∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) -
      if h : t.val+1 < T then M.orderCost n *
        ((score E (W n t) - score E (W n ⟨t.val+1,h⟩)) *
          (∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P))) else 0) := by
  let f (k : ℕ) := if h : k < T then score E (W n ⟨k,h⟩) * M.orderCost n *
    (∫ ω, R.inventory W n k ω ∂(R.P)) else 0
  have hsum : (∑ t : Fin T, (f (t.val+1) - f t.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k), Finset.sum_range_sub]
    simp [f, hRun.initial_zero]
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro t _
  rw [observed hRun W n t hl (hr t)]
  simp only [f, dif_pos t.isLt, Fin.eta, hRun.lost_sales_transition]
  by_cases h : t.val+1 < T
  · rw [if_pos h, dif_pos h, dif_pos h]; ring
  · rw [if_neg h, dif_neg h, dif_neg h]; ring

private lemma ipw_eq (hRun : IsInventoryRun R) (E : Experiment N T) (weight : Assignment N T → ℝ)
    (hl : ∀ W n s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : ∀ W n s, Integrable (fun ω => M.positiveReward n (R.orderUpTo W n s ω) (R.demand n s ω)) R.P) :
    expectedIPW E R weight = (∑ n, ∑ t,
      (cell E weight n t (fun W => ∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) -
      if h : t.val+1 < T then M.orderCost n *
        (cell E weight n t (fun W => ∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)) -
         cell E weight n ⟨t.val+1,h⟩ (fun W => ∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)))
      else 0)) / ((N:ℝ)*T) := by
  have eq (w : Bool) (y : ℝ) : (if w then y / E.p else -y / (1-E.p)) = score E w * y := by
    cases w <;> simp [score] <;> ring
  unfold expectedIPW
  congr 1
  simp only [eq, weighted hRun E _ _ (hl _ _) (hr _ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold cell
  by_cases h : t.val+1 < T
  · simp only [dif_pos h, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun W _ => by ring
  · simp [h]

private noncomputable def mass {k : ℕ} (p : ℝ) (z : Fin k → Bool) :=
  ∏ i, bernoulliMass p (z i)

private lemma mass_total (k : ℕ) (p : ℝ) : (∑ z : Fin k → Bool, mass p z) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => bernoulliMass p b)]
  simp [Fintype.sum_bool, bernoulliMass]

private lemma resample {A : Type} [Fintype A] {k : ℕ} (p : A → ℝ)
    (hp : ∑ b, p b = 1) (i : Fin k) (f : (Fin k → A) → ℝ) :
    (∑ z, (∏ j, p (z j)) * f z) = ∑ z, (∏ j, p (z j)) * ∑ b, p b * f (Function.update z i b) := by
  let swap (v : (Fin k → A) × A) := (Function.update v.1 i v.2, v.1 i)
  have invol : Function.Involutive swap := by
    intro v
    simp [swap]
  let g (v : (Fin k → A) × A) := (∏ j, p (v.1 j)) * (p v.2 * f v.1)
  have he : (∑ v, g v) = ∑ v : (Fin k → A) × A,
      (∏ j, p (v.1 j)) * (p v.2 * f (Function.update v.1 i v.2)) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective swap invol.bijective) g]
    apply Finset.sum_congr rfl
    rintro ⟨z,b⟩ _
    change (∏ j, p (Function.update z i b j)) * (p (z i) * f (Function.update z i b)) =
      (∏ j, p (z j)) * (p b * f (Function.update z i b))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => p (z j)) (Finset.mem_univ i), Function.update_self]
    have hh : (∏ j ∈ Finset.univ.erase i, p (Function.update z i b j)) =
        ∏ j ∈ Finset.univ.erase i, p (z j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hh]
    ring
  simpa only [g, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul] using he

private lemma mass_cell {k : ℕ} (E : Experiment N T) (i : Fin k)
    (f : (Fin k → Bool) → ℝ) :
    (∑ z, mass E.p z * (score E (z i) * f z)) =
       ∑ z, mass E.p z * (f (Function.update z i true) - f (Function.update z i false)) := by
  have hp : ∑ b, bernoulliMass E.p b = 1 := by simp [Fintype.sum_bool,bernoulliMass]
  unfold mass
  rw [resample _ hp i (fun z => score E (z i) * f z)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [Fintype.sum_bool,Function.update_self]
  have h1 := E.p_pos.ne'
  have h2 := (sub_pos.mpr E.p_lt_one).ne'
  simp [score, bernoulliMass]
  field_simp
  <;> ring

private lemma mass_pos {k : ℕ} (E : Experiment N T) (z : Fin k → Bool) : 0 ≤ mass E.p z := by
  apply Finset.prod_nonneg
  intro i _
  unfold bernoulliMass
  split
  · exact E.p_pos.le
  · exact (sub_pos.mpr E.p_lt_one).le

private structure Design (E : Experiment N T) (weight : Assignment N T → ℝ) (k : ℝ) : Prop where
  stable : ∀ (n : Fin N) (t : Fin T) (f g : Assignment N T → ℝ) (a : ℝ),
    (∀ W, |f W - g W| ≤ a) → |cell E weight n t f - cell E weight n t g| ≤ 2 * a
  now : ∀ (n : Fin N) (t : Fin T) (F : Bool → ℝ),
    cell E weight n t (fun W => F (W n t)) = F true - F false
  later : ∀ (n : Fin N) (t s : Fin T), s ≠ t → ∀ F : Bool → ℝ,
    cell E weight n s (fun W => F (W n t)) = (1-k) * (F true - F false)

private lemma mass_bound {k : ℕ} (E : Experiment N T) (f g : (Fin k → Bool) → ℝ)
    (a : ℝ) (h : ∀ z, |f z - g z| ≤ a) :
    |(∑ z, mass E.p z * f z) - ∑ z, mass E.p z * g z| ≤ a := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z : Fin k → Bool, mass E.p z * a := by
      apply Finset.sum_le_sum
      intro z _
      rw [← mul_sub,abs_mul,abs_of_nonneg (mass_pos E z)]
      exact mul_le_mul_of_nonneg_left (h z) (mass_pos E z)
    _ = a := by rw [← Finset.sum_mul, mass_total, one_mul]

private lemma diff_bound {a b x y e : ℝ} (h : |a-x| ≤ e) (k : |b-y| ≤ e) :
    |a-b-(x-y)| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

private lemma sw_resample (E : Experiment N T) (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
    cell E (swWeight N T E.p) n t f = ∑ z : Fin T → Bool, mass E.p z *
      (f (fun _ s => Function.update z t true s) - f (fun _ s => Function.update z t false s)) := by
  rw [← mass_cell E t (fun z => f (fun _ s => z s))]
  simp only [cell,swWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [mass,mul_ite,ite_mul]

private lemma sw_design (E : Experiment N T) : Design E (swWeight N T E.p) 1 := by
  constructor
  · intro n t f g a h
    rw [sw_resample,sw_resample]
    apply mass_bound E
    intro z
    exact diff_bound (h _) (h _)
  · intro n t F
    rw [sw_resample]
    simp only [Function.update_self,← Finset.sum_mul,mass_total,one_mul]
  · intro n t s h F
    rw [sw_resample]
    simp [Function.update_of_ne (Ne.symm h)]

private lemma pr_resample (E : Experiment N T) (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
    cell E (prWeight N T E.p) n t f =
      ∑ y : Fin T → Fin N → Bool, (∏ s, mass E.p (y s)) *
        ∑ z : Fin N → Bool, mass E.p z * (score E (z n) * f (fun i s => Function.update y t z s i)) := by
  let flip : Assignment N T ≃ (Fin T → Fin N → Bool) :=
    ⟨fun W s i => W i s, fun y i s => y s i, fun _ => rfl, fun _ => rfl⟩
  unfold cell
  rw [← Equiv.sum_comp flip.symm]
  have he (y : Fin T → Fin N → Bool) : prWeight N T E.p (flip.symm y) = ∏ s, mass E.p (y s) := by
    unfold prWeight mass
    rw [Finset.prod_comm]
    rfl
  simp only [he]
  change (∑ y : Fin T → Fin N → Bool, (∏ s, mass E.p (y s)) *
    (score E (y t n) * f (fun i s => y s i))) = _
  rw [resample _ (mass_total N E.p) t (fun y => score E (y t n) * f (fun i s => y s i))]
  simp only [Function.update_self]

private lemma pr_design (E : Experiment N T) : Design E (prWeight N T E.p) 1 := by
  let Y := Fin T → Fin N → Bool
  let p (y : Y) := ∏ t, mass E.p (y t)
  have hp : ∑ y, p y = 1 := by
    dsimp only [p]
    rw [← Fintype.prod_sum (fun (_ : Fin T) (z : Fin N → Bool) => mass E.p z)]
    simp [mass_total]
  have hn (y : Y) : 0 ≤ p y := Finset.prod_nonneg fun t _ => mass_pos E _
  let R (n : Fin N) (t : Fin T) (y : Y) (z : Fin N → Bool) (b : Bool) : Assignment N T :=
    fun i s => Function.update y t (Function.update z n b) s i
  have eq (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
      cell E (prWeight N T E.p) n t f = ∑ y, p y * ∑ z, mass E.p z *
        (f (R n t y z true) - f (R n t y z false)) := by
    rw [pr_resample]
    apply Finset.sum_congr rfl
    intro y _
    rw [mass_cell E n (fun z => f (fun i s => Function.update y t z s i))]
  constructor
  · intro n t f g a h
    rw [eq,eq,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← one_mul (2*a), ← hp, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hn y)]
    apply mul_le_mul_of_nonneg_left _ (hn y)
    apply mass_bound E
    intro z
    exact diff_bound (h _) (h _)
  · intro n t F
    rw [eq]
    simp only [R,Function.update_self,← Finset.sum_mul,mass_total,hp,one_mul]
  · intro n t s h F
    rw [eq]
    simp [R, Function.update_of_ne (Ne.symm h)]

end

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

private lemma support_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m a : ℝ} (h : HasUniformLaw P X m a) : ∀ᵐ ω ∂P, m - a ≤ X ω := by
  apply ae_of_ae_map h.1.aemeasurable (p := fun x => m - a ≤ x)
  rw [h.2, uniformMeasure, ae_iff, Measure.smul_apply]
  have hs : ∀ᵐ x ∂volume.restrict (Set.Icc (m - a) (m + a)), m - a ≤ x :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
  rw [ae_iff] at hs
  rw [hs, smul_zero]

open ProbabilityTheory
open scoped NNReal

section
variable {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
  {D : MeanFieldPrimitives T Omega}

private lemma tail_bound {N : ℕ} {P : Measure Omega} [IsProbabilityMeasure P]
    {X : Fin N → Omega → ℝ} {η : ℝ} (hη : 0 < η)
    (hi : iIndepFun X P) (hm : ∀ n, Integrable (X n) P) (hc : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hb : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ η) {e : ℝ} (he : 0 < e) :
    P.real {ω | N * e ≤ ∑ n, X n ω} ≤ (Real.exp (-(e^2)/(2*η^2)))^N := by
  let c : ℝ≥0 := (‖η - -η‖₊ / 2)^2
  have hg (n : Fin N) : HasSubgaussianMGF (X n) c P :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm n).aemeasurable
      ((hb n).mono fun _ h => abs_le.mp h) (hc n)
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => c) (fun n _ => hg n) (ε := N * e) (by positivity)
  have heq : (c : ℝ) = η^2 := by
    simp [c,Real.norm_eq_abs,abs_of_pos (show 0 < η+η by linarith)]
  refine hh.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [heq]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp

private noncomputable def noise (S : ScenarioTwoData D) (t : Fin T) {N : ℕ}
    (W : Assignment N T) (ω : Omega) := ∑ n, S.error (W n t) n.val t ω

private lemma fixed_tail (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h4 : AssumptionFour S) {η : ℝ} (hη : 0 < η)
    (herr : ∀ w n t, ∀ᵐ ω ∂D.P, |S.error w n t ω| ≤ η) (t : Fin T)
    {N : ℕ} (W : Assignment N T) {e : ℝ} (he : 0 < e) :
    D.P.real {ω | N * e ≤ |noise S t W ω|} ≤ 2 * (Real.exp (-(e^2)/(2*η^2)))^N := by
  let X (i : Fin N) := S.error (W i t) i.val t
  have hi : iIndepFun X D.P := by
    let g (i : Fin N) (p : ℝ × ℝ) := if W i t then p.2 else p.1
    have hg (i : Fin N) : Measurable (g i) := by
      unfold g; split <;> fun_prop
    have hx := ((h4.1 t).precomp (Fin.val_injective (n := N))).comp g hg
    convert hx using 1
    funext i ω
    dsimp [X,g]
    cases W i t <;> rfl
  have hm (n : Fin N) : Integrable (X n) D.P := (hSc.1 _ _ _).1
  have hc (n : Fin N) : ∫ ω, X n ω ∂D.P = 0 := (hSc.1 _ _ _).2
  have hb (n : Fin N) : ∀ᵐ ω ∂D.P, |X n ω| ≤ η := herr _ _ _
  have hn : iIndepFun (fun i ω => -X i ω) D.P :=
    hi.comp (fun _ x => -x) (fun _ => measurable_neg)
  have h1 := tail_bound hη hi hm hc hb he
  have h2 := tail_bound hη hn (fun i => (hm i).neg) (fun i => by rw [integral_neg, hc, neg_zero])
    (fun i => by simpa only [abs_neg] using hb i) he
  have hs : {ω | N * e ≤ |noise S t W ω|} ⊆ {ω | N * e ≤ ∑ i, X i ω} ∪
      {ω | N * e ≤ ∑ i, -X i ω} := by
    intro ω h
    change N * e ≤ |∑ i, X i ω| at h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    rw [abs_eq_max_neg,le_max_iff] at h
    exact h
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (by rw [two_mul]; exact add_le_add h1 h2))

private lemma noise_tendsto (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h3 : AssumptionThree S) (h4 : AssumptionFour S) (t : Fin T)
    (A : (N : ℕ) → Omega → Assignment N T) (ha : ∀ N, Measurable (A N))
    (hind : ∀ N (W : Assignment N T), IndepFun (A N) (noise S t W) D.P) :
    ∀ᵐ ω ∂D.P, Tendsto (fun N => noise S t (A N ω) ω / (N:ℝ)) atTop (𝓝 0) := by
  obtain ⟨η,hη,herr,_⟩ := h3
  let bad (e : ℝ) (N : ℕ) := {ω | N * e ≤ |noise S t (A N ω) ω|}
  have ev (e : ℝ) (he : 0 < e) : ∀ᵐ ω ∂D.P, ∀ᶠ N in atTop, ω ∉ bad e N := by
    let r := Real.exp (-(e^2)/(2*η^2))
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (by positivity)) (by positivity))
    have hb (N : ℕ) : D.P.real (bad e N) ≤ 2*r^N := by
      let C (W : Assignment N T) := A N ⁻¹' {W}
      let B (W : Assignment N T) := noise S t W ⁻¹' {x : ℝ | N * e ≤ |x|}
      have hp : Pairwise (Function.onFun Disjoint C) := by
        intro W V hwv
        exact Set.disjoint_left.mpr fun ω hw hv => hwv ((show A N ω = W from hw).symm.trans hv)
      have hs : (∑ W, D.P.real (C W)) = 1 := by
        rw [← measureReal_iUnion_fintype hp (fun W => (ha N) (measurableSet_singleton W)),
          show (⋃ W, C W) = Set.univ by ext; simp [C]]
        simp
      have heq : bad e N = ⋃ W, C W ∩ B W := by
        ext ω; simp [bad,C,B]
      rw [heq]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ W, D.P.real (C W) * (2*r^N) := by
          apply Finset.sum_le_sum
          intro W _
          have h := (hind N W).measure_inter_preimage_eq_mul {W} {x : ℝ | N * e ≤ |x|}
            (measurableSet_singleton _) (measurableSet_le measurable_const measurable_id.abs)
          change D.P (C W ∩ B W) = D.P (C W) * D.P (B W) at h
          rw [measureReal_def,h,ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left (fixed_tail S hSc h4 hη herr t W he) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    have hsum := Summable.of_nonneg_of_le (fun N => measureReal_nonneg (μ := D.P) (s := bad e N)) hb
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left 2)
    apply ae_eventually_notMem
    have heq (N : ℕ) : D.P (bad e N) = ENNReal.ofReal (D.P.real (bad e N)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hs := ae_all_iff.mpr (fun k : ℕ => ev (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [hs] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k, eventually_gt_atTop (0:ℕ)] with N hn hN
  rw [Real.dist_eq,sub_zero,abs_div, abs_of_pos (show (0:ℝ) < N by positivity)]
  refine lt_trans ?_ hk
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact lt_of_not_ge hn

private noncomputable def forecast (S : ScenarioTwoData D) (N : ℕ) (W : Assignment N T)
    (n : Fin N) (t : Fin T) (ω : Omega) (l : ℝ) :=
  D.trueMean n.val t + S.error (W n t) n.val t ω + D.range n.val t *
    (2 * ((finiteSystem D N).criticalRatio n - (finiteSystem D N).inverseTotalMargin n * l) - 1)

private lemma finite_affine (S : ScenarioTwoData D) (h1 : MeanFieldAssumptionOne S)
    (h3 : AssumptionThree S) : ∀ᵐ ω ∂D.P, ∀ N, 0 < N → ∀ (W : Assignment N T) n t,
    S.predictiveStock N W n t ω = forecast S N W n t ω (S.predictiveMultiplier N W t ω) := by
  refine ae_all_iff.mpr fun N => ?_
  by_cases hN : 0 < N
  · have hl := h3.choose_spec.2.2 N hN
    have hm := ae_all_iff.mpr fun W => ae_all_iff.mpr fun t => hl W t
    have hd : ∀ᵐ ω ∂D.P, ∀ (n : Fin N) (t : Fin T),
        D.trueMean n.val t - D.range n.val t ≤ D.demand n.val t ω :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun t => support_ae (D.demandLaw n.val t)
    filter_upwards [hm,hd] with ω hω hdω _ W n t
    have hp (s : Fin T) : 0 ≤ forecast S N W n s ω (S.predictiveMultiplier N W s ω) := by
      let M := finiteSystem D N
      have hq : 0 < M.criticalRatio n - M.inverseTotalMargin n * S.predictiveMultiplier N W s ω := by
        unfold System.criticalRatio System.inverseTotalMargin
        rw [div_eq_mul_inv]
        linarith only [mul_lt_mul_of_pos_right ((hω W s).2 n) (inv_pos.mpr (total_pos M n))]
      dsimp only [M] at hq
      unfold forecast
      linarith only [mul_pos (D.range_pos n.val s) hq, h1.1 N W n s ω]
    obtain ⟨k,hk⟩ := t
    induction k with
    | zero =>
      rw [S.stock_policy,(S.run_valid N).initial_zero]
      exact max_eq_right (hp _)
    | succ k ih =>
      let s : Fin T := ⟨k,by omega⟩
      rw [S.stock_policy,max_eq_right]
      · rfl
      change (S.run N).inventory W n (s.val+1) ω ≤ forecast S N W n ⟨k+1,hk⟩ ω _
      rw [(S.run_valid N).lost_sales_transition, S.run_demand, ← S.stock_is_run,
        show S.predictiveStock N W n s ω = _ from ih s.isLt]
      apply max_le _ (hp _)
      unfold forecast
      linarith only [hdω n s, h1.2 N W n s hk ω]
  · exact Eventually.of_forall fun _ hn => (hN hn).elim

private lemma forecast_mono (S : ScenarioTwoData D) {N : ℕ} (W : Assignment N T)
    (n : Fin N) (t : Fin T) (ω : Omega) {a b : ℝ} (h : a < b) :
    forecast S N W n t ω b < forecast S N W n t ω a := by
  unfold forecast
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ (D.range_pos _ _)
  have hp : 0 < (finiteSystem D N).inverseTotalMargin n := inv_pos.mpr (total_pos _ _)
  linarith only [mul_lt_mul_of_pos_left h hp]

private noncomputable def excess (S : ScenarioTwoData D) (t : Fin T) {N : ℕ} (W : Assignment N T)
    (ω : Omega) (l : ℝ) := ((∑ n, forecast S N W n t ω l) - D.capacity N) / (N:ℝ)

private lemma price_limit (S : ScenarioTwoData D) (h1 : MeanFieldAssumptionOne S)
    (h3 : AssumptionThree S) (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (h8 : AssumptionEight A6 A7) (t : Fin T) (A : (N : ℕ) → Omega → Assignment N T)
    (hnoise : ∀ᵐ ω ∂D.P, Tendsto (fun N => noise S t (A N ω) ω / (N:ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂D.P, Tendsto (fun N => S.predictiveMultiplier N (A N ω) t ω)
      atTop (𝓝 (lambdaStar A6 A7 t)) := by
  filter_upwards [finite_affine S h1 h3,hnoise] with ω hs hn
  have ht (l : ℝ) (hl : 0 ≤ l) (hm : l < mStar D) :
      Tendsto (fun N => excess S t (A N ω) ω l) atTop (𝓝 (psi A6 A7 t l)) := by
    have hh := (((A6.mean_limit t).add hn).add (A7.response_limit t l hl hm)).sub A6.capacity_limit
    simpa only [excess,forecast,Finset.sum_add_distrib,sub_div,add_div,add_zero,noise,responseAverage,psi]
      using hh
  have anti (N : ℕ) (W : Assignment N T) : Antitone (excess S t W ω) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sub_le_sub ?_ le_rfl
    apply Finset.sum_le_sum
    intro n _
    rcases hab.eq_or_lt with h|h
    · rw [h]
    · exact (forecast_mono S W n t ω h).le
  have opt (N : ℕ) (hN : 0 < N) (W : Assignment N T) :
      excess S t W ω (S.predictiveMultiplier N W t ω) ≤ 0 ∧
      (0 < S.predictiveMultiplier N W t ω → excess S t W ω (S.predictiveMultiplier N W t ω) = 0) := by
    unfold excess
    simp_rw [← hs N hN W]
    refine ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (S.capacity _ _ _ _)) (by positivity), ?_⟩
    intro hp
    have he := (mul_eq_zero.mp (S.complementary_slackness N W t ω)).resolve_left hp.ne'
    rw [sub_eq_zero.mpr (sub_eq_zero.mp he).symm,zero_div]
  obtain ⟨hc,hm,hcross⟩ := h8 t
  have hz : 0 ≤ lambdaStar A6 A7 t := le_csInf hc (fun l hl => hl.1)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : a < 0
    · exact Eventually.of_forall fun N => h.trans_le (S.multiplier_nonneg _ _ _ _)
    have hpos : 0 < psi A6 A7 t a := by
      rcases hcross with hcross|hcross
      · exact hcross.2.1 a (not_lt.mp h) ha
      · exact (h (ha.trans_eq hcross.2.1)).elim
    filter_upwards [(ht a (not_lt.mp h) (ha.trans hm)).eventually (lt_mem_nhds hpos),
      eventually_gt_atTop (0:ℕ)] with N hh hN
    exact lt_of_not_ge fun hle => hh.not_ge ((anti N (A N ω) hle).trans (opt N hN (A N ω)).1)
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha hm)
    have hp := hz.trans_lt hb
    have hneg : psi A6 A7 t b < 0 := by
      rcases hcross with hcross|hcross
      · exact hcross.2.2 b hb (lt_min_iff.mp hb').2
      · exact hcross.2.2 b hp (lt_min_iff.mp hb').2
    filter_upwards [(ht b hp.le (lt_min_iff.mp hb').2).eventually (gt_mem_nhds hneg),
      eventually_gt_atTop (0:ℕ)] with N hh hN
    apply lt_trans _ (lt_min_iff.mp hb').1
    by_contra! hle
    exact hh.not_ge (((opt N hN (A N ω)).2 (hp.trans_le hle)).ge.trans (anti N (A N ω) hle))

private lemma multiplier_bound (S : ScenarioTwoData D) (h3 : AssumptionThree S)
    (N : ℕ) (hN : 0 < N) (t : Fin T) : ∀ᵐ ω ∂D.P, ∀ W,
    |S.predictiveMultiplier N W t ω| ≤ D.price 0 - D.orderCost 0 := by
  have hm := ae_all_iff.mpr fun W => h3.choose_spec.2.2 N hN W t
  filter_upwards [hm] with ω hω W
  rw [abs_of_nonneg (S.multiplier_nonneg _ _ _ _)]
  exact ((hω W).2 ⟨0,hN⟩).le

private lemma l1_limit (S : ScenarioTwoData D) (h3 : AssumptionThree S) (t : Fin T)
    (A : (N : ℕ) → Omega → Assignment N T) (ha : ∀ N, Measurable (A N)) (l : ℝ)
    (hp : ∀ᵐ ω ∂D.P, Tendsto (fun N => S.predictiveMultiplier N (A N ω) t ω) atTop (𝓝 l)) :
    Tendsto (fun N => ∫ ω, |S.predictiveMultiplier N (A N ω) t ω - l| ∂D.P) atTop (𝓝 0) := by
  let F (N : ℕ) (ω : Omega) := |S.predictiveMultiplier N (A N ω) t ω - l|
  have hm (N : ℕ) : AEStronglyMeasurable (F N) D.P := by
    have he : (fun ω => S.predictiveMultiplier N (A N ω) t ω) =
        fun ω => ∑ W, if A N ω = W then S.predictiveMultiplier N W t ω else 0 := by
      funext ω; simp
    have hm : Measurable (fun ω => S.predictiveMultiplier N (A N ω) t ω) := by
      rw [he]
      apply Finset.measurable_fun_sum
      intro W _
      exact Measurable.ite ((ha N) (measurableSet_singleton W)) (S.predictiveMultiplier_measurable _ _ _)
        measurable_const
    exact (hm.sub measurable_const).abs.aestronglyMeasurable
  let C := D.price 0 - D.orderCost 0 + |l|
  have hb : ∀ᶠ N in atTop, ∀ᵐ ω ∂D.P, ‖F N ω‖ ≤ C := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    filter_upwards [multiplier_bound S h3 N hN t] with ω hω
    rw [Real.norm_eq_abs,show F N ω = _ from rfl, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hω (A N ω)) le_rfl)
  have hh : ∀ᵐ ω ∂D.P, Tendsto (fun N => F N ω) atTop (𝓝 0) := by
    filter_upwards [hp] with ω hω
    simpa only [sub_self,abs_zero] using (hω.sub (tendsto_const_nhds (x := l))).abs
  simpa using (tendsto_integral_filter_of_dominated_convergence (μ := D.P) (F := F)
    (f := fun _ => (0:ℝ)) (fun _ => C) (Eventually.of_forall hm) hb (integrable_const C) hh)

private noncomputable def discrepancy (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) (t : Fin T) (N : ℕ) (W : Assignment N T) :=
  ∫ ω, |S.predictiveMultiplier N W t ω - lambdaStar A6 A7 t| ∂D.P

private lemma uniform_limit (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) (h4 : AssumptionFour S)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (h8 : AssumptionEight A6 A7) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ N, 0 ≤ e N) ∧
      ∀ N (W : Assignment N T) t, discrepancy S A6 A7 t N W ≤ e N := by
  have hsel (t : Fin T) (N : ℕ) : ∃ W : Assignment N T, ∀ V, discrepancy S A6 A7 t N V ≤
      discrepancy S A6 A7 t N W := by
    obtain ⟨W,_,hw⟩ := Finset.exists_max_image Finset.univ (discrepancy S A6 A7 t N)
      Finset.univ_nonempty
    exact ⟨W,fun V => hw V (Finset.mem_univ _)⟩
  choose B hb using hsel
  let g (t : Fin T) (N : ℕ) := discrepancy S A6 A7 t N (B t N)
  have hg (t : Fin T) : Tendsto (g t) atTop (𝓝 0) := by
    let A (N : ℕ) (_ : Omega) := B t N
    have ha (N : ℕ) : Measurable (A N) := measurable_const
    have hi (N : ℕ) (W : Assignment N T) : IndepFun (A N) (noise S t W) D.P :=
      indepFun_const_left _ _
    have hn := noise_tendsto S hSc h3 h4 t A ha hi
    exact l1_limit S h3 t A ha _ (price_limit S h1 h3 A6 A7 h8 t A hn)
  have hpos (t : Fin T) (N : ℕ) : 0 ≤ g t N := integral_nonneg (fun ω => abs_nonneg _)
  refine ⟨fun N => ∑ t, g t N, ?_, fun N => Finset.sum_nonneg fun t _ => hpos t N, ?_⟩
  · simpa using tendsto_finsetSum (f := g) (a := fun _ => (0:ℝ)) Finset.univ (fun t _ => hg t)
  · intro N W t
    exact (hb t N W).trans (Finset.single_le_sum (fun i _ => hpos i N) (Finset.mem_univ t))

private lemma mult_int (S : ScenarioTwoData D) (h3 : AssumptionThree S)
    {N : ℕ} (hN : 0 < N) (W : Assignment N T) (t : Fin T) :
    Integrable (S.predictiveMultiplier N W t) D.P := by
  exact (integrable_const (D.price 0 - D.orderCost 0)).mono'
    (S.predictiveMultiplier_measurable N W t).aestronglyMeasurable
    ((multiplier_bound S h3 N hN t).mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω W)

private lemma demand_int (S : ScenarioTwoData D) (n : ℕ) (t : Fin T) :
    Integrable (D.demand n t) D.P := by
  have h := (S.run_valid (n+1)).demand_integrable ⟨n,by omega⟩ t
  rwa [S.run_demand,S.run_measure] at h

private lemma stock_int (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) {N : ℕ} (hN : 0 < N)
    (W : Assignment N T) (n : Fin N) (t : Fin T) :
    Integrable (S.predictiveStock N W n t) D.P := by
  have hm := mult_int S h3 hN W t
  have hf : Integrable (fun ω => forecast S N W n t ω (S.predictiveMultiplier N W t ω)) D.P :=
    ((integrable_const _).add (hSc.1 (W n t) n.val t).1).add
      (((((integrable_const _).sub (hm.const_mul _)).const_mul _).sub (integrable_const _)).const_mul _)
  exact hf.congr ((finite_affine S h1 h3).mono fun ω hω => (hω N hN W n t).symm)

private lemma ideal_int (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (n : ℕ) (t : Fin T) (w : Bool) :
    Integrable (limitStock S A6 A7 n t w) D.P :=
  ((integrable_const _).add (hSc.1 w n t).1).add (integrable_const _)

private noncomputable def leftAt (S : ScenarioTwoData D) {N : ℕ} (W : Assignment N T) (n : Fin N)
    (t : Fin T) := ∫ ω, max (S.predictiveStock N W n t ω - D.demand n.val t ω) 0 ∂D.P

private noncomputable def leftIdeal (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) (n : ℕ) (t : Fin T) (w : Bool) :=
  ∫ ω, max (limitStock S A6 A7 n t w ω - D.demand n t ω) 0 ∂D.P

private noncomputable def valueAt (S : ScenarioTwoData D) {N : ℕ} (W : Assignment N T) (n : Fin N)
    (t : Fin T) := ∫ ω, (finiteSystem D N).positiveReward n
      (S.predictiveStock N W n t ω) (D.demand n.val t ω) ∂D.P

private noncomputable def valueIdeal (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) {N : ℕ} (n : Fin N) (t : Fin T) (w : Bool) :=
  ∫ ω, (finiteSystem D N).positiveReward n (limitStock S A6 A7 n.val t w ω) (D.demand n.val t ω) ∂D.P

private lemma left_int {P : Measure Omega} [IsProbabilityMeasure P] {X Y : Omega → ℝ}
    (hx : Integrable X P) (hy : Integrable Y P) :
    Integrable (fun ω => max (X ω - Y ω) 0) P := (hx.sub hy).sup (integrable_const 0)

private lemma value_int {N : ℕ} (M : System N T) (n : Fin N) {P : Measure Omega}
    [IsProbabilityMeasure P] {X Y : Omega → ℝ} (hx : Integrable X P) (hy : Integrable Y P) :
    Integrable (fun ω => M.positiveReward n (X ω) (Y ω)) P :=
  (hx.const_mul _).sub ((left_int hx hy).const_mul _)

private lemma integral_gap {P : Measure Omega} {X Y Z : Omega → ℝ} (hx : Integrable X P)
    (hy : Integrable Y P) (hz : Integrable Z P) (h : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ Z ω) :
    |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| ≤ ∫ ω, Z ω ∂P := by
  rw [← integral_sub hx hy]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hx.sub hy).abs hz h)

private lemma left_lip (a b d : ℝ) : |max (a-d) 0 - max (b-d) 0| ≤ |a-b| := by
  simpa using abs_max_sub_max_le_abs (a-d) (b-d) 0

private lemma value_lip {N : ℕ} (M : System N T) (n : Fin N) (a b d : ℝ) :
    |M.positiveReward n a d - M.positiveReward n b d| ≤ 2 * M.totalMargin n * |a-b| := by
  have hp := total_pos M n
  have hm : 0 < M.margin n := sub_pos.mpr (M.price_gt_cost n)
  have he : M.margin n ≤ M.totalMargin n := le_add_of_nonneg_right (M.holdingCost_nonneg n)
  unfold System.positiveReward
  rw [show M.margin n * a - M.totalMargin n * max (a-d) 0 -
      (M.margin n * b - M.totalMargin n * max (b-d) 0) =
      M.margin n * (a-b) - M.totalMargin n * (max (a-d) 0 - max (b-d) 0) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left (left_lip a b d) hp.le,
    mul_le_mul_of_nonneg_right he (abs_nonneg (a-b))]

private lemma uniform_approx (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) (h4 : AssumptionFour S)
    (h5 : AssumptionFive D) (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (h8 : AssumptionEight A6 A7) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ N, 0 ≤ e N) ∧
      ∀ N, 0 < N → ∀ (W : Assignment N T) (n : Fin N) (t : Fin T),
        |valueAt S W n t - valueIdeal S A6 A7 n t (W n t)| ≤ e N ∧
        |leftAt S W n t - leftIdeal S A6 A7 n.val t (W n t)| ≤ e N := by
  obtain ⟨δ,hδ,hpos,hbound⟩ := uniform_limit S hSc h1 h3 h4 A6 A7 h8
  obtain ⟨⟨K,hK⟩,_,m,hm,hmin⟩ := h5
  let C := 4 * |K| + 2 * |K| / m
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun N => C * δ N, by simpa using (tendsto_const_nhds (x := C)).mul hδ,
    fun N => mul_nonneg hC (hpos _), ?_⟩
  intro N hN W n t
  let M := finiteSystem D N
  let A := S.predictiveStock N W n t
  let B := limitStock S A6 A7 n.val t (W n t)
  let L (ω : Omega) := |S.predictiveMultiplier N W t ω - lambdaStar A6 A7 t|
  have hL : Integrable L D.P := ((mult_int S h3 hN W t).sub (integrable_const _)).abs
  have ha := stock_int S hSc h1 h3 hN W n t
  have hb := ideal_int S hSc A6 A7 n.val t (W n t)
  have hd := demand_int S n.val t
  have ht := total_pos M n
  have hr : D.range n.val t ≤ |K| :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      ((hK n.val t).trans (le_abs_self _)))
  have hct : 2 * D.range n.val t / M.totalMargin n ≤ C := by
    apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 4 * |K|))
    exact div_le_div₀ (by positivity) (by linarith only [hr]) hm
      ((hmin n.val).trans (le_add_of_nonneg_right (D.holdingCost_nonneg n.val)))
  have hv : 4 * D.range n.val t ≤ C := by
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right (by positivity))
  have eq : ∀ᵐ ω ∂D.P, |A ω - B ω| = 2 * D.range n.val t / M.totalMargin n * L ω := by
    filter_upwards [finite_affine S h1 h3] with ω hω
    have ed : A ω - B ω = -(2 * D.range n.val t / M.totalMargin n) *
        (S.predictiveMultiplier N W t ω - lambdaStar A6 A7 t) := by
      dsimp only [A,B]
      rw [hω N hN W n t]
      simp only [forecast,limitStock,M,finiteSystem,System.criticalRatio,System.margin,
        System.inverseTotalMargin,System.totalMargin,div_eq_mul_inv]
      ring
    rw [ed, abs_mul,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (D.range_pos n.val t).le) ht.le)]
  have hint : (∫ ω, C * L ω ∂D.P) ≤ C * δ N := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbound N W t) hC
  constructor
  · refine le_trans (integral_gap (value_int M n ha hd) (value_int M n hb hd) (hL.const_mul C) ?_) hint
    filter_upwards [eq] with ω hω
    apply (value_lip M n (A ω) (B ω) _).trans
    rw [hω, ← mul_assoc, show 2 * M.totalMargin n * (2 * D.range n.val t / M.totalMargin n) =
      4 * D.range n.val t by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  · refine le_trans (integral_gap (left_int ha hd) (left_int hb hd) (hL.const_mul C) ?_) hint
    filter_upwards [eq] with ω hω
    apply (left_lip (A ω) (B ω) _).trans
    rw [hω]
    exact mul_le_mul_of_nonneg_right hct (abs_nonneg _)

private lemma run_int (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) {N : ℕ} (hN : 0 < N)
    (W : Assignment N T) (n : Fin N) (t : Fin T) :
    Integrable (fun ω => max ((S.run N).orderUpTo W n t ω - (S.run N).demand n t ω) 0) (S.run N).P ∧
    Integrable (fun ω => (finiteSystem D N).positiveReward n ((S.run N).orderUpTo W n t ω)
      ((S.run N).demand n t ω)) (S.run N).P := by
  simp only [S.run_measure,S.run_demand,← S.stock_is_run]
  have hs := stock_int S hSc h1 h3 hN W n t
  have hd := demand_int S n.val t
  exact ⟨left_int hs hd,value_int _ _ hs hd⟩

private lemma global2 (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) {N : ℕ} (hN : 0 < N) :
    gte (S.run N) = (∑ n, ∑ t, (valueAt S (globalAssignment N T true) n t -
      valueAt S (globalAssignment N T false) n t)) / ((N:ℝ)*T) := by
  have he (W : Assignment N T) : expectedTotalReward (S.run N) W = ∑ n, ∑ t, valueAt S W n t := by
    have hi := fun n t => (run_int S hSc h1 h3 hN W n t).2
    simp only [expectedTotalReward,telescope (S.run_valid N)]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun t _ => hi n t))]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_finsetSum _ (fun t _ => hi n t)]
    simp only [valueAt,S.run_measure,S.run_demand,← S.stock_is_run]
  simp only [gte,he,Finset.sum_sub_distrib]

private lemma avg_le {N : ℕ} (hN : 0 < N) (hT : 0 < T) (f : Fin N → Fin T → ℝ)
    (c : ℝ) (h : ∀ n t, |f n t| ≤ c) : |(∑ n, ∑ t, f n t) / ((N:ℝ)*T)| ≤ c := by
  have hp : 0 < (N:ℝ)*T := by positivity
  rw [abs_div,abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ n, |∑ t, f n t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ∑ _ : Fin T, c := by
      apply Finset.sum_le_sum
      exact fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => h n t)
    _ = _ := by simp; ring

private noncomputable def penalty (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) (k : ℝ) (N : ℕ) (n : Fin N) (t : Fin T) :=
  if t.val + 1 < T then D.orderCost n.val *
    (k * (leftIdeal S A6 A7 n.val t false - leftIdeal S A6 A7 n.val t true)) else 0

private noncomputable def referenceBias (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) (k : ℝ) (N : ℕ) :=
  (∑ n : Fin N, ∑ t : Fin T, penalty S A6 A7 k N n t) / ((N:ℝ)*T)

private noncomputable def component (S : ScenarioTwoData D) {N : ℕ}
    (p : Assignment N T → ℝ) (n : Fin N) (t : Fin T) :=
  (cell (S.experiment N) p n t (fun W => valueAt S W n t) -
    if h : t.val + 1 < T then D.orderCost n.val *
      (cell (S.experiment N) p n t (fun W => leftAt S W n t) -
        cell (S.experiment N) p n ⟨t.val + 1,h⟩ (fun W => leftAt S W n t)) else 0) -
  (valueAt S (globalAssignment N T true) n t - valueAt S (globalAssignment N T false) n t)

private lemma component_eq (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) {N : ℕ} (hN : 0 < N)
    (p : Assignment N T → ℝ) :
    designBias (S.experiment N) (S.run N) p =
      (∑ n, ∑ t, component S p n t) / ((N:ℝ)*T) := by
  rw [designBias,global2 S hSc h1 h3 hN,ipw_eq (S.run_valid N) _ _
    (fun W n t => (run_int S hSc h1 h3 hN W n t).1)
    (fun W n t => (run_int S hSc h1 h3 hN W n t).2),← sub_div]
  simp only [component,valueAt,leftAt,S.run_measure,S.run_demand,← S.stock_is_run,
    Finset.sum_sub_distrib,finiteSystem]

private lemma component_bound (S : ScenarioTwoData D) (A6 : AssumptionSix D)
    (A7 : AssumptionSeven D) {N : ℕ} (p : Assignment N T → ℝ) (k : ℝ)
    (hd : Design (S.experiment N) p k) (n : Fin N) (t : Fin T) (e : ℝ) (he : 0 ≤ e)
    (K : ℝ) (hc : |D.orderCost n.val| ≤ K)
    (h : ∀ W, |valueAt S W n t - valueIdeal S A6 A7 n t (W n t)| ≤ e ∧
      |leftAt S W n t - leftIdeal S A6 A7 n.val t (W n t)| ≤ e) :
    |component S p n t - penalty S A6 A7 k N n t| ≤ 4*e + K*(4*e) := by
  let E := S.experiment N
  let v W := valueAt S W n t
  let l W := leftAt S W n t
  let V := valueIdeal S A6 A7 n t
  let L := leftIdeal S A6 A7 n.val t
  have hv := hd.stable n t v (fun W => V (W n t)) e (fun W => (h W).1)
  rw [hd.now n t V] at hv
  have hg : |v (globalAssignment N T true) - v (globalAssignment N T false) - (V true - V false)| ≤ 2*e :=
    diff_bound (h (globalAssignment N T true)).1 (h (globalAssignment N T false)).1
  have hv' : |cell E p n t v - (v (globalAssignment N T true) - v (globalAssignment N T false))| ≤ 4*e := by
    have h' := diff_bound hv hg
    rw [sub_self,sub_zero] at h'
    linarith only [h']
  unfold component penalty
  by_cases ht : t.val + 1 < T
  · rw [dif_pos ht,if_pos ht]
    let s : Fin T := ⟨t.val+1,ht⟩
    have hl := hd.stable n t l (fun W => L (W n t)) e (fun W => (h W).2)
    have hs := hd.stable n s l (fun W => L (W n t)) e (fun W => (h W).2)
    rw [hd.now n t L] at hl
    rw [hd.later n t s (by simp [s,Fin.ext_iff]) L] at hs
    have hl' := diff_bound hl hs
    rw [show L true - L false - (1-k) * (L true - L false) = -(k * (L false - L true)) by ring,
      show 2 * (2 * e) = 4 * e by ring] at hl'
    have hc' := mul_le_mul hc hl' (abs_nonneg _) ((abs_nonneg _).trans hc)
    rw [← abs_mul] at hc'
    change |cell E p n t v - D.orderCost n.val * (cell E p n t l - cell E p n s l) -
      (v (globalAssignment N T true) - v (globalAssignment N T false)) -
      D.orderCost n.val * (k * (L false - L true))| ≤ _
    rw [abs_le] at hv' hc' ⊢
    constructor <;> linarith only [hv'.1,hv'.2,hc'.1,hc'.2]
  · rw [dif_neg ht,if_neg ht,sub_zero,sub_zero]
    exact hv'.trans (le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hc) (by positivity)))

private lemma bias_near (hT : 0 < T) (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h1 : MeanFieldAssumptionOne S) (h3 : AssumptionThree S) (h4 : AssumptionFour S)
    (h5 : AssumptionFive D) (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (h8 : AssumptionEight A6 A7)
    (p : (N : ℕ) → Assignment N T → ℝ) (k : ℝ)
    (hd : ∀ N, Design (S.experiment N) (p N) k) :
    Tendsto (fun N => designBias (S.experiment N) (S.run N) (p N) - referenceBias S A6 A7 k N)
      atTop (𝓝 0) := by
  obtain ⟨e,he,hpos,hb⟩ := uniform_approx S hSc h1 h3 h4 h5 A6 A7 h8
  obtain ⟨K,hK⟩ := h5.2.1
  have hlim : Tendsto (fun N => 4*e N + K*(4*e N)) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (4:ℝ))).mul he
    simpa using hh.add ((tendsto_const_nhds (x := K)).mul hh)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [component_eq S hSc h1 h3 hN,referenceBias,Real.norm_eq_abs,← sub_div]
  simp only [← Finset.sum_sub_distrib]
  apply avg_le hN hT
  intro n t
  exact component_bound S A6 A7 (p N) k (hd N) n t (e N) (hpos N) K (hK n.val).2.1
    (fun W => hb N hN W n t)

private lemma independent_stop_loss {P : Measure Omega} [IsProbabilityMeasure P]
    {X Y Z : Omega → ℝ} (hz : Integrable Z P) (hx : IndepFun X Z P) (hy : IndepFun Y Z P)
    (hc : ConvexOrder P X Y) (a : ℝ) :
    (∫ ω, max (X ω + (a - Z ω)) 0 ∂P) ≤ ∫ ω, max (Y ω + (a - Z ω)) 0 ∂P := by
  let f (p : ℝ × ℝ) := max (p.2 + (a - p.1)) 0
  have hm : Measurable f := by unfold f; fun_prop
  have hf (V : Omega → ℝ) (hv : Integrable V P) (hi : IndepFun V Z P) :
      Integrable f ((P.map Z).prod (P.map V)) := by
    rw [← hi.symm.map_prod_eq_prod_map_map hz.aemeasurable hv.aemeasurable]
    apply (integrable_map_measure hm.aestronglyMeasurable
      (hz.aemeasurable.prodMk hv.aemeasurable)).mpr
    exact (hv.add ((integrable_const _).sub hz)).sup (integrable_const 0)
  have he (V : Omega → ℝ) (hv : Integrable V P) (hi : IndepFun V Z P) :
      (∫ ω, max (V ω + (a - Z ω)) 0 ∂P) =
      ∫ z, ∫ x, f (z,x) ∂(P.map V) ∂(P.map Z) := by
    rw [← integral_prod f (hf V hv hi), ← hi.symm.map_prod_eq_prod_map_map hz.aemeasurable
      hv.aemeasurable, integral_map (hz.aemeasurable.prodMk hv.aemeasurable) hm.aestronglyMeasurable]
  rw [he X hc.1 hx, he Y hc.2.1 hy]
  apply integral_mono (hf X hc.1 hx).integral_prod_left (hf Y hc.2.1 hy).integral_prod_left
  intro z
  have hmz : Measurable (fun x => f (z,x)) := by unfold f; fun_prop
  dsimp only
  rw [integral_map hc.1.aemeasurable hmz.aestronglyMeasurable,
    integral_map hc.2.1.aemeasurable hmz.aestronglyMeasurable]
  exact hc.2.2 (fun x => max (x + (a-z)) 0)
    (((convexOn_id convex_univ).add_const _).sup (convexOn_const _ convex_univ))
    ((hc.1.add (integrable_const _)).sup (integrable_const 0))
    ((hc.2.1.add (integrable_const _)).sup (integrable_const 0))

private lemma left_order (S : ScenarioTwoData D) (hSc : ScenarioTwo S) (h4 : AssumptionFour S)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (n : ℕ) (t : Fin T) :
    leftIdeal S A6 A7 n t true ≤ leftIdeal S A6 A7 n t false := by
  have hz : Integrable (D.centeredDemand n t) D.P := by
    rw [funext (D.centeredDemand_eq n t)]
    exact (demand_int S n t).sub (integrable_const _)
  let a := D.range n t * (2 * ((D.price n - D.orderCost n) /
    (D.price n - D.orderCost n + D.holdingCost n) -
    (D.price n - D.orderCost n + D.holdingCost n)⁻¹ * lambdaStar A6 A7 t) - 1)
  have eq (w : Bool) (ω : Omega) : limitStock S A6 A7 n t w ω - D.demand n t ω =
      S.error w n t ω + (a - D.centeredDemand n t ω) := by
    rw [D.centeredDemand_eq]
    dsimp only [limitStock,a]
    ring
  simp only [leftIdeal,eq]
  exact independent_stop_loss hz (h4.2.1 true n t) (h4.2.1 false n t) (hSc.2 n t) a

private lemma near_nonneg {f g : ℕ → ℝ} (h : Tendsto (fun N => f N - g N) atTop (𝓝 0))
    (hg : ∀ᶠ N in atTop, 0 ≤ g N) : 0 ≤ liminf f atTop := by
  let A := {x : ℝ | ∀ᶠ N in atTop, x ≤ f N}
  change 0 ≤ sSup A
  by_cases hb : BddAbove A
  · apply le_of_forall_lt_imp_le_of_dense
    intro y hy
    apply le_csSup hb
    filter_upwards [hg,h.eventually (lt_mem_nhds hy)] with N hN h'
    linarith
  · rw [Real.sSup_of_not_bddAbove hb]

private lemma reference_nonneg (S : ScenarioTwoData D) (hSc : ScenarioTwo S) (h4 : AssumptionFour S)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (N : ℕ) :
    0 ≤ referenceBias S A6 A7 1 N := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro n _
  apply Finset.sum_nonneg
  intro t _
  unfold penalty
  split
  · exact mul_nonneg (D.orderCost_nonneg _) (mul_nonneg zero_le_one
      (sub_nonneg.mpr (left_order S hSc h4 A6 A7 n.val t)))
  · exact le_rfl

private lemma common_liminf {f g v : ℕ → ℝ} (hv : ∀ N, 0 ≤ v N)
    (hf : Tendsto (fun N => f N - v N) atTop (𝓝 0))
    (hg : Tendsto (fun N => g N - v N) atTop (𝓝 0)) :
    liminf f atTop = liminf g atTop := by
  let B (u : ℕ → ℝ) := {b : ℝ | ∀ᶠ N in atTop, b ≤ u N}
  have ne (u : ℕ → ℝ) (hu : Tendsto (fun N => u N - v N) atTop (𝓝 0)) : (B u).Nonempty := by
    refine ⟨-1,?_⟩
    filter_upwards [hu.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with N h
    linarith only [h,hv N]
  have bound (x y : ℕ → ℝ) (h : Tendsto (fun N => x N - y N) atTop (𝓝 0)) :
      upperBounds (B y) ⊆ upperBounds (B x) := by
    intro a ha b hb
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    apply ha
    have hb' : ∀ᶠ N in atTop, b ≤ x N := hb
    filter_upwards [hb',h.eventually (gt_mem_nhds (sub_pos.mpr hc))] with N hN hh
    linarith only [hN,hh]
  have hfg : Tendsto (fun N => f N - g N) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_self] using hf.sub hg
  have hgf : Tendsto (fun N => g N - f N) atTop (𝓝 0) := by
    simpa only [neg_sub,neg_zero] using hfg.neg
  have eq := Set.Subset.antisymm (bound g f hgf) (bound f g hfg)
  change sSup (B f) = sSup (B g)
  by_cases h : BddAbove (B f)
  · have h' : BddAbove (B g) := by unfold BddAbove at *; rwa [← eq]
    exact le_antisymm (csSup_le (ne f hf) ((bound f g hfg) (isLUB_csSup (ne g hg) h').1))
      (csSup_le (ne g hg) ((bound g f hgf) (isLUB_csSup (ne f hf) h).1))
  · have h' : ¬ BddAbove (B g) := by unfold BddAbove at *; rwa [← eq]
    rw [Real.sSup_of_not_bddAbove h, Real.sSup_of_not_bddAbove h']

end

theorem solution {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    Tendsto (fun N => scenarioTwoPRBias S N - scenarioTwoSWBias S N) atTop (𝓝 0) ∧
      Filter.liminf (scenarioTwoPRBias S) atTop =
        Filter.liminf (scenarioTwoSWBias S) atTop ∧
      0 ≤ Filter.liminf (scenarioTwoSWBias S) atTop := by
  have hs : Tendsto (fun N => scenarioTwoSWBias S N - referenceBias S A6 A7 1 N) atTop (𝓝 0) :=
    bias_near hT S hScenario hA1 hA3 hA4 hA5 A6 A7 hA8
      (fun N => swWeight N T S.p) 1 (fun N => sw_design (S.experiment N))
  have hp : Tendsto (fun N => scenarioTwoPRBias S N - referenceBias S A6 A7 1 N) atTop (𝓝 0) :=
    bias_near hT S hScenario hA1 hA3 hA4 hA5 A6 A7 hA8
      (fun N => prWeight N T S.p) 1 (fun N => pr_design (S.experiment N))
  have hn := reference_nonneg S hScenario hA4 A6 A7
  refine ⟨?_,common_liminf hn hp hs,near_nonneg hs (Eventually.of_forall hn)⟩
  simpa only [sub_sub_sub_cancel_right,sub_self] using hp.sub hs
