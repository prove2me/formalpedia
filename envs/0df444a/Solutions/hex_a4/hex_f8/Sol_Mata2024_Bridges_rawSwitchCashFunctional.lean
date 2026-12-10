-- Prove2me | solution 1 for Mata2024.Bridges.rawSwitchCashFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:43:57.151512+00:00
-- url     : https://prove2.me/submissions/f2343c5d-7fc4-4783-a0c4-90a1c09339fd

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {E : Type} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (hE : ∀ A : Set E, MeasurableSet A) (q : E→ℝ) (i : E)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hB : ∀ j, Measurable (B j)) (hL : ∀ j, Measurable (L j)) (hR : ∀ j, Measurable (R j)) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
    let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,q (state p k)*(hold p k:ℝ))))
    (Measurable (fun p : ℝ×U => ∑' n,d p.2 n * L (state p.2 n) (hold p.2 n,z p.1 p.2 n,drv p.2 n))) ∧
    (Measurable (fun p : ℝ×U => ∑' n,d p.2 n * R (state p.2 n) (hold p.2 n,z p.1 p.2 n,drv p.2 n))) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
  let mark (p : U) (n : ℕ) :=
    if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
  let z (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state p n) (hold p n,y,drv p n)+mark p n)
  let d (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,q (state p k)*(hold p k:ℝ))))
  haveI : MeasurableSingletonClass E := ⟨fun a => hE {a}⟩
  have hmS (n : ℕ) : Measurable (fun p : U => state p n) := by
    cases n with
    | zero =>
      change Measurable (fun _ : U => i)
      exact measurable_const
    | succ n =>
      change Measurable (fun p : U => (p.1 n).1)
      have hm : Measurable (fun p : U => p.1 n) := (measurable_pi_apply n).comp measurable_fst
      exact measurable_fst.comp hm
  have hmH (n : ℕ) : Measurable (fun p : U => hold p n) :=
    measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst)
  have hmD (n : ℕ) : Measurable (fun p : U => drv p n) := by
    let g (z : E×U) := z.2.2.1 (n,z.1)
    have hm : Measurable g := measurable_from_prod_countable_right
      (fun e => (measurable_pi_apply (n,e)).comp (measurable_fst.comp measurable_snd))
    exact hm.comp ((hmS n).prodMk measurable_id)
  have hmM (n : ℕ) : Measurable (fun p : U => mark p n) := by
    let g (z : (E×E)×U) :=
      if h : z.1.1 ≠ z.1.2 then z.2.2.2 ⟨(n,z.1.1,z.1.2),h⟩ else 0
    have hm : Measurable g := by
      apply measurable_from_prod_countable_right
      intro e
      by_cases h : e.1 ≠ e.2
      · simpa only [g,dif_pos h,Function.comp_def] using ((measurable_pi_apply (⟨(n,e.1,e.2),h⟩ : A)).comp
          (measurable_snd.comp measurable_snd : Measurable (fun p : U => p.2.2)))
      · simpa only [g,dif_neg h] using (measurable_const (a:=(0:ℝ)))
    exact hm.comp (((hmS n).prodMk (hmS (n+1))).prodMk measurable_id)
  have hmSelect {V : Type} [MeasurableSpace V]
      (f : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → V) (hf : ∀ j, Measurable (f j))
      (n : ℕ) (y : ℝ×U → ℝ) (hy : Measurable y) :
      Measurable (fun p : ℝ×U => f (state p.2 n) (hold p.2 n,y p,drv p.2 n)) := by
    have hm : Measurable (fun z : E×(ℝ≥0×(ℝ×(ℝ≥0→ℝ))) => f z.1 z.2) :=
      measurable_from_prod_countable_right hf
    exact hm.comp (((hmS n).comp measurable_snd).prodMk
      (((hmH n).comp measurable_snd).prodMk (hy.prodMk ((hmD n).comp measurable_snd))))
  have hmZ (n : ℕ) : Measurable (fun p : ℝ×U => z p.1 p.2 n) := by
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      change Measurable (fun p : ℝ×U => B (state p.2 n) (hold p.2 n,z p.1 p.2 n,drv p.2 n)+mark p.2 n)
      exact (hmSelect B hB n _ ih).add ((hmM n).comp measurable_snd)
  have hmQ : Measurable q := measurable_of_countable q
  have hmDisc (n : ℕ) : Measurable (fun p : U => d p n) := by
    apply ENNReal.measurable_ofReal.comp
    exact Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum _ (fun k _ => (hmQ.comp (hmS k)).mul
        (measurable_coe_nnreal_real.comp (hmH k)))).neg)
  exact ⟨Measurable.tsum (fun n => ((hmDisc n).comp measurable_snd).mul (hmSelect L hL n _ (hmZ n))),
    Measurable.tsum (fun n => ((hmDisc n).comp measurable_snd).mul (hmSelect R hR n _ (hmZ n)))⟩
