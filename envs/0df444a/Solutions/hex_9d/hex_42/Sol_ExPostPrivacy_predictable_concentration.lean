-- Prove2me | solution 1 for ExPostPrivacy.predictable_concentration
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:38:21.048238+00:00
-- url     : https://prove2.me/submissions/fcea2dd2-aed7-4939-a4de-b546e845048a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fb.hex_70.Thm_ExPostPrivacy_compensated_filter
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ExPostPrivacy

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
    (P : Process X R Y) (A : RequestStrategy R Y) (r d : Rate R Y)
    (ρ δ : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    let g : Gate R Y := fun n w => quote r n w ≤ ρ ∧ quote d n w ≤ δ
    (∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w,
      allowed g n w →
        let h := context n w
        let M := (P.rule n h).law
        let L := (H.rule n h).law
        Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h)) →
    let M := output P A g
    (∀ x, IsProbabilityMeasure (M x)) ∧ ∀ x x', adj x x' → Approx (M x) (M x') ρ δ := by
  intro g hs
  let c : Charge R Y := ⟨fun n h _ => r.val n h,
    fun n => (r.meas n).comp measurable_fst, fun n h _ => r.pos n h⟩
  have hquote (a : Rate R Y) (n : ℕ) : Measurable (quote a n) := by
    have hctx (i : ℕ) : Measurable (context (R := R) (Y := Y) i) := by
      unfold context
      fun_prop
    exact Finset.measurable_fun_sum _ (fun i _ => (a.meas i).comp (hctx i))
  suffices H : (∀ x, IsProbabilityMeasure (output P A g x)) ∧
      (δ ≤ 1 → ∀ x x', adj x x' → Approx (output P A g x) (output P A g x') ρ δ)
      from ⟨H.1,H.2 hd'⟩
  apply compensated_filter adj P A c d g ρ δ hr hd
  · intro n
    exact (measurableSet_le (hquote r n) measurable_const).inter
      (measurableSet_le (hquote d n) measurable_const)
  · intro n w v hw
    unfold g
    rw [(history c r n w v hw).2, (history c d n w v hw).2]
  · exact fun n w h => (h n le_rfl).2
  · intro x x' ha
    obtain ⟨H,hh⟩ := hs x x' ha
    refine ⟨H,?_⟩
    intro n w hw
    refine Or.inl ⟨_,hh n w hw,fun _ => rfl,?_⟩
    have hi := (hw n le_rfl).1
    unfold quote at hi
    rw [Finset.sum_range_succ] at hi
    exact hi
