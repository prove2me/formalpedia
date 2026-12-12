-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_proposition_C_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:37:45.956018+00:00
-- url     : https://prove2.me/submissions/7f0600cc-2920-4fda-af68-2c95724896d0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Theorems.hex_82.hex_a1.Thm_ExPostPrivacy_laplace_difference_tail
import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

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


theorem solution {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (G : Trials X Y) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν)
    (ε p : ℕ → ℝ) (he : ∀ n, 0 < ε n) (hfix : ∀ n y, G.price n y = ε n)
    (hp : ∀ n, 0 ≤ p n) (hsum : HasSum p 1)
    (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1) (x : X) :
    G.release M ν x {y | 0 < p y.1 ∧
      G.score y.1 (y.2 y.1) x < G.threshold y.1 -
        4 * G.Δ / ε y.1 * Real.log (2 / (γ * p y.1))} ≤ ENNReal.ofReal γ := by

  have hu : G.η ≤ G.U := by
    have : Nonempty (ℕ → Y) := nonempty_of_isProbabilityMeasure (M x)
    obtain ⟨y⟩ := this
    exact (G.bounds 0 y).1.trans (G.bounds 0 y).2
  have hj := whitehouse_theorem_D_1 G.η G.U G.floor_pos hu
  have hJ := hj.1
  have hν := hn.1
  let A := {y : ℕ × (ℕ → Y) | 0 < p y.1 ∧
    G.score y.1 (y.2 y.1) x < G.threshold y.1 -
      4 * G.Δ / ε y.1 * Real.log (2 / (γ * p y.1))}
  have hA : MeasurableSet A := by
    apply measurableSet_setOfPred.mpr
    apply measurable_from_prod_countable_right
    intro i
    have hs : Measurable (fun y : ℕ → Y => G.score i (y i) x) :=
      (G.score_meas i x).comp (measurable_pi_apply i)
    change Measurable (fun y : ℕ → Y => 0 < p i ∧ G.score i (y i) x < G.threshold i - 4 * G.Δ / ε i * Real.log (2 / (γ * p i)))
    apply measurableSet_setOfPred.mp
    exact (show MeasurableSet {y : ℕ → Y | 0 < p i} from measurableSet_lt measurable_const
      measurable_const).inter (measurableSet_lt hs measurable_const)
  rw [Trials.release, Measure.sum_apply _ hA]
  have hsum' : (∑' i, ENNReal.ofReal (γ * p i)) = ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hg.le (hp i))
      (hsum.mul_left γ).summable, (hsum.mul_left γ).tsum_eq, mul_one]
  apply le_trans _ hsum'.le
  apply ENNReal.tsum_le_tsum
  intro n
  let S := G.experiment M ν x
  let R := fun z : RandomTrial Y => (n,clip n z.1)
  have hR : Measurable R := measurable_const.prodMk (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (min i n)).comp measurable_fst)
  rw [Measure.map_apply hR hA, Measure.restrict_apply (hR hA)]
  by_cases hw : 0 < p n
  · let r := γ*p n/2
    have hpn : p n ≤ 1 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum n (fun i _ => hp i)
    have hr : 0 < r := div_pos (mul_pos hg hw) (by norm_num)
    have hr' : r ≤ 1 := by unfold r; nlinarith
    obtain ⟨y⟩ : Nonempty (ℕ → Y) := nonempty_of_isProbabilityMeasure (M x)
    let t := G.scale n y
    have ht : 0 < (t : ℝ) := G.floor_pos.trans_le (G.bounds n y).1
    have hscale (w : ℕ → Y) : (G.scale n w : ℝ) = 2*G.Δ/ε n := by
      have he' := hfix n w
      have hpos := G.floor_pos.trans_le (G.bounds n w).1
      unfold Trials.price at he'
      apply (eq_div_iff (he n).ne').mpr
      exact (mul_comm _ _).trans ((div_eq_iff hpos.ne').mp he').symm
    have hsc (w : ℕ → Y) : G.scale n w = t :=
      NNReal.coe_injective ((hscale w).trans (hscale y).symm)
    have hconst : 4*G.Δ/ε n = 2*(t : ℝ) := by
      unfold t
      rw [hscale]
      ring
    let P := fun z : RandomTrial Y => (jumps G.η G.U t z.2.1,z.2.2 n)
    have hjm : Measurable (jumps G.η G.U t) :=
      (jumps_meas G.η G.U).comp (measurable_const.prodMk measurable_id)
    have hP : Measurable P := (hjm.comp measurable_snd.fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd.snd)
    have hlaw : S.map P =
        (PrivLearn.Generic.laplace t).prod (PrivLearn.Generic.laplace 1) := by
      rw [← hj.2.1 t (G.bounds n y).1 (G.bounds n y).2, ← hn.2.2 n,
        Measure.map_prod_map _ _ hjm (measurable_pi_apply n)]
      have hright : S.map Prod.snd = (jumpLaw G.η G.U).prod ν := by
        unfold S Trials.experiment
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [← hright, Measure.map_map (hjm.prodMap (measurable_pi_apply n)) measurable_snd]
      rfl
    have htail := laplace_difference_tail t r ht hr hr'
    rw [← hlaw] at htail
    apply le_trans _ (htail.trans (ENNReal.ofReal_le_ofReal (by unfold r; nlinarith)))
    apply le_trans _ (Measure.le_map_apply hP.aemeasurable _)
    apply measure_mono
    intro z hz
    have hbad := hz.1.2
    have hhit := hz.2.1
    change G.score n (clip n z.1 n) x < G.threshold n -
        4*G.Δ/ε n * Real.log (2/(γ*p n)) at hbad
    simp only [clip,min_self,hconst] at hbad
    unfold Trials.hit at hhit
    rw [hsc] at hhit
    change 2*(t : ℝ)*Real.log (1/r) < 2*(t : ℝ)*z.2.2 n - jumps G.η G.U t z.2.1
    rw [show 1/r = 2/(γ*p n) by unfold r; field_simp]
    linarith
  · have he : R ⁻¹' A ∩ G.first x n = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ hz => hw hz.1.1)
    rw [he,measure_empty]
    exact bot_le
