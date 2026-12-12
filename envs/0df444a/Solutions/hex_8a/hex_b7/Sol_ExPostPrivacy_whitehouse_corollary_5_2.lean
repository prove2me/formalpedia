-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_corollary_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:31:58.839838+00:00
-- url     : https://prove2.me/submissions/a66dd3a2-7ff3-435c-b545-4f47ea23e992
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_3e.hex_fe.Thm_ExPostPrivacy_whitehouse_theorem_5_1
import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.2.1.comp (((T.meas n).comp ih).prodMk measurable_id))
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

private theorem first_meas {X Y : Type} [MeasurableSpace Y] (G : Trials X Y)
    (x : X) (n : ℕ) : MeasurableSet (G.first x n) := by
  have hhit (i : ℕ) : MeasurableSet {z | G.hit x z i} := by
    have hs : Measurable (fun z : RandomTrial Y => G.scale i z.1) :=
      (G.meas i).comp measurable_fst
    exact measurableSet_le (measurable_const.add
      ((jumps_meas G.η G.U).comp (hs.prodMk measurable_snd.fst)))
      (((G.score_meas i x).comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_const.mul hs.coe_nnreal_real).mul
          ((measurable_pi_apply i).comp measurable_snd.snd)))
  refine (hhit n).inter (show MeasurableSet {z | ∀ i < n, ¬ G.hit x z i} from ?_)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hhit i).compl

private theorem release_apply {X Y : Type} [MeasurableSpace Y] (G : Trials X Y)
    (M : X → Measure (ℕ → Y)) (ν : Measure (ℕ → ℝ)) (x : X)
    {A : Set (ℕ × (ℕ → Y))} (hA : MeasurableSet A) :
    G.release M ν x A = G.experiment M ν x
      (⋃ n, {z : RandomTrial Y | (n, clip n z.1) ∈ A} ∩ G.first x n) := by
  have hm (n : ℕ) : Measurable (fun z : RandomTrial Y => (n,clip n z.1)) :=
    measurable_const.prodMk (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply (min i n)).comp measurable_fst)
  have hd : Pairwise (Function.onFun Disjoint
      (fun n => {z : RandomTrial Y | (n,clip n z.1) ∈ A} ∩ G.first x n)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases lt_or_gt_of_ne hij with h|h
    · exact hz'.2.2 i h hz.2.1
    · exact hz.2.2 j h hz'.2.1
  rw [Trials.release, Measure.sum_apply _ hA,
    measure_iUnion hd (fun n => (hm n hA).inter (first_meas G x n))]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (hm n) hA, Measure.restrict_apply (hm n hA)]
  rfl


theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    {X : Type} (adj : X → X → Prop) (f : X → Vec d)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hp : ∀ t, 0 < t → 0 ≤ ψ t)
    (β : ℝ) (hb : 0 ≤ β)
    (h : ∀ x x', adj x x' →
      Boundary T (sequenceLaw T B μ (f x)) (sequenceLaw T B μ (f x')) ψ β)
    (G : Trials X (Vec d)) (hs : G.sensitive adj) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν)
    (matchPrice : ∀ n y, G.price n y = ψ (T.time n y)) :
    let M := fun x => sequenceLaw T B μ (f x)
    let L := G.release M ν
    let e := fun y : Report d => 2 * ψ (whenSeen T y)
    (∀ x x', adj x x' → L x {y | fails (L x) (L x') e y} ≤ ENNReal.ofReal β) ∧
    ((∀ x, ∀ᵐ z ∂(G.experiment M ν x), ∃ n, G.hit x z n) → Certified adj L e β) := by

  have : IsProbabilityMeasure μ := hB.1
  let M := fun x => sequenceLaw T B μ (f x)
  have hm (x : X) : IsProbabilityMeasure (M x) :=
    Measure.isProbabilityMeasure_map (sample_meas hB T _).aemeasurable
  have hu : G.η ≤ G.U := (G.bounds 0 0).1.trans (G.bounds 0 0).2
  have hj := (whitehouse_theorem_D_1 G.η G.U G.floor_pos hu).1
  have hv := hn.1
  let L := G.release M ν
  let e := fun y : Report d => 2 * ψ (whenSeen T y)
  have he : Measurable e := measurable_const.mul <| hψ.comp <| Measurable.coe_nnreal_real
    (measurable_from_prod_countable_right (fun i => T.meas i))
  have hfail (x x' : X) (hx : adj x x') :
      L x {y | fails (L x) (L x') e y} ≤ ENNReal.ofReal β := by
    let A := {y : Report d | (prefixLaw M y.1 x').rnDeriv (prefixLaw M y.1 x) y.2 ≤
      ENNReal.ofReal (Real.exp (-ψ (whenSeen T y)))}
    have hA : MeasurableSet A := by
      apply measurableSet_le
      · exact measurable_from_prod_countable_right fun i => Measure.measurable_rnDeriv (prefixLaw M i x') (prefixLaw M i x)
      · exact (hψ.comp (Measurable.coe_nnreal_real
          (measurable_from_prod_countable_right (fun i => T.meas i)))).neg.exp.ennreal_ofReal
    have hlik := (whitehouse_theorem_5_1 adj M hm G hs ν hn).2 x x' hx
    apply le_trans (b := L x A)
    · apply measure_mono_ae
      filter_upwards [hlik] with y hy hf
      change (L x').rnDeriv (L x) y < ENNReal.ofReal (Real.exp (-(2*ψ (whenSeen T y)))) at hf
      have hprice : G.price y.1 y.2 = ψ (whenSeen T y) := matchPrice _ _
      rw [hprice] at hy
      rw [two_mul, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le] at hf
      exact (lt_of_mul_lt_mul_left (hy.trans_lt hf) (by positivity)).le
    · rw [show L x = G.release M ν x from rfl, release_apply G M ν x hA]
      let C := {w : Trace d | ∃ n, (prefixLaw M n x').rnDeriv (prefixLaw M n x) (clip n w) ≤
        ENNReal.ofReal (Real.exp (-ψ (T.time n w)))}
      have hf : (G.experiment M ν x).map Prod.fst = M x := by
        unfold Trials.experiment
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hc : M x C ≤ ENNReal.ofReal β := h x x' hx
      apply le_trans _ hc
      rw [← hf]
      apply le_trans _ (Measure.le_map_apply measurable_fst.aemeasurable C)
      apply measure_mono
      intro z hz
      obtain ⟨n,hz,_⟩ := Set.mem_iUnion.mp hz
      refine ⟨n,?_⟩
      have ht : T.time n (clip n z.1) = T.time n z.1 :=
        T.past n _ _ fun i hi => by simp [clip, min_eq_left hi.le]
      simpa only [Set.mem_ofPred_eq,A,whenSeen,ht] using hz
  refine ⟨hfail,fun hterm => ⟨?_,he,fun y =>
    mul_nonneg (by norm_num) (hp _ (NNReal.coe_pos.mpr (T.pos _ _))),hb,hfail⟩⟩
  intro x
  have hmexp : IsProbabilityMeasure (G.experiment M ν x) := by
    unfold Trials.experiment
    infer_instance
  constructor
  rw [release_apply G M ν x MeasurableSet.univ]
  apply le_antisymm (measure_mono (Set.subset_univ _) |>.trans (measure_univ.le))
  rw [← measure_univ (μ := G.experiment M ν x)]
  apply measure_mono_ae
  classical
  filter_upwards [hterm x] with z hz _
  exact Set.mem_iUnion.mpr ⟨Nat.find hz,Set.mem_univ _,Nat.find_spec hz,
    fun i hi => Nat.find_min hz hi⟩
