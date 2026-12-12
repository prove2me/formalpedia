-- Prove2me | solution 1 for ExPostPrivacy.concentrated
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:32:03.731973+00:00
-- url     : https://prove2.me/submissions/9e0d23dd-20f2-45da-a4f1-11e2486cfcc5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fb.hex_70.Thm_ExPostPrivacy_compensated_filter
import Theorems.hex_13.hex_b3.Thm_ExPostPrivacy_moment
import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal
open ExPostPrivacy

private theorem swap_bnr {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    (c : Y → ℝ) (u : ℝ) (h : BNR P Q c u) : BNR Q P c u := by
  obtain ⟨m,t,μ,s,k,a,b,f,j,hm,hk,hu,hd,hf,hj,hi,hp,hq,hc⟩ := h
  refine ⟨m,t,μ,s,k,b,a,f,j,hm,hk,hu,?_,hf,hj,hi,hq,hp,hc⟩
  rwa [← neg_sub a b, show square (-(a-b)) = square (a-b) by simp only [square, Pi.neg_apply, neg_sq]]


private theorem brown_step {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {P Q : Measure Y} {c : Y → ℝ} {u a ρ : ℝ} (hc : Measurable c)
    (h : BNR P Q c u) (hpay : a + u ≤ ρ) :
    ∀ U V : Measure Y, ((U = P ∧ V = Q) ∨ (U = Q ∧ V = P)) →
      U ≪ V ∧ (∀ᵐ y ∂U, a + c y ≤ ρ) ∧
      ∀ r : ℝ, 0 < r → (∫⁻ y, (U.rnDeriv V y)^r *
        ENNReal.ofReal (Real.exp (-(r*(r+1)*c y))) ∂U) ≤ 1 := by
  intro U V hp
  have hv : BNR U V c u := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact swap_bnr _ _ _ _ h
  have hm := moment _ _ _ hc _ hv 1 zero_lt_one
  refine ⟨hm.1, ?_, fun r hr => (moment _ _ _ hc _ hv r hr).2.2.2⟩
  filter_upwards [hm.2.2.1] with y hy
  exact (add_le_add le_rfl hy.2).trans hpay

private theorem history {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    (c : Charge R Y) (d : Rate R Y) (n : ℕ) (w v : Path R Y)
    (h : context n w = context n v) :
    paid c n w = paid c n v ∧ quote d n w = quote d n v := by
  have he (i : ℕ) (hi : i < n) : w i = v i :=
    congrFun (congrArg Prod.fst h) ⟨i,hi⟩
  have hc (i : ℕ) (hi : i ≤ n) : context i w = context i v := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact h
    · apply Prod.ext
      · funext j
        exact he _ (j.isLt.trans hlt)
      · exact congrArg Prod.fst (he i hlt)
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    rw [hc i hl.le, he i hl]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (u d : Rate R Y) (ρ δ : ℝ) (hr : 0 < ρ) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (hs : ∀ x x', adj x x' → Joint P x x' c u d ρ δ) :
    let M := output P A (shared c u d ρ δ)
    (∀ x, IsProbabilityMeasure (M x)) ∧ ∀ x x', adj x x' → Approx (M x) (M x') ρ δ := by
  have hctx (n : ℕ) : Measurable (context (R := R) (Y := Y) n) := by
    unfold context
    fun_prop
  have hpaid (n : ℕ) : Measurable (paid c n) := by
    unfold paid
    exact Finset.measurable_fun_sum _ (fun i _ =>
      (c.meas i).comp ((hctx i).prodMk (measurable_pi_apply i).snd))
  have hdq (n : ℕ) : Measurable (quote d n) := by
    unfold quote
    exact Finset.measurable_fun_sum _ (fun i _ => (d.meas i).comp (hctx i))
  suffices H : (∀ x, IsProbabilityMeasure (output P A (shared c u d ρ δ) x)) ∧
      (δ ≤ 1 → ∀ x x', adj x x' → Approx (output P A (shared c u d ρ δ) x)
        (output P A (shared c u d ρ δ) x') ρ δ) from ⟨H.1,H.2 hd'⟩
  apply compensated_filter adj P A c d _ ρ δ hr.le hd
  · intro n
    exact (measurableSet_lt (hpaid n) measurable_const).inter
      ((measurableSet_le ((hpaid n).add ((u.meas n).comp (hctx n))) measurable_const).inter
        (measurableSet_le (hdq n) measurable_const))
  · intro n w v hw
    obtain ⟨h1,h2⟩ := history c d n w v hw
    unfold shared
    rw [h1,h2,hw]
  · exact fun n w h => (h n le_rfl).2.2
  · intro x x' ha
    obtain ⟨H,hH⟩ := hs x x' ha
    refine ⟨H, ?_⟩
    intro n w hw
    have hpay := (hw n le_rfl).2.1
    rcases hH n w hw with ⟨hg,hc⟩ | ⟨hz,_,_,hb⟩
    · exact Or.inl ⟨_,hg,hc,hpay⟩
    · exact Or.inr ⟨hz, brown_step ((c.meas n).comp
        (measurable_const.prodMk measurable_id)) hb hpay⟩
