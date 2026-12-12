-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_laplace_grid
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:35:43.881421+00:00
-- url     : https://prove2.me/submissions/d63f4ec3-902d-40b4-9254-e1ae04c2b94c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Theorems.hex_ec.hex_65.Thm_ExPostPrivacy_laplace_prefix_unique
import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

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

theorem solution {d : ℕ} (g : Schedule) (ν : Measure (Trace d))
    (hν : LaplaceMarginals g ν) (n : ℕ) (a : Vec d) :
    let η := g.t n
    let U := g.t 0
    (shifted ν a).map (clip n) =
      (sequenceLaw (fixedClock g d) (jumpVector η U) (jumpProduct d η U) a).map (clip n) := by
  let u : Schedule := ⟨fun i => g.t (min i n),fun i => g.pos _,
    fun _ _ h => g.dec (min_le_min_right _ h)⟩
  have hu (i : ℕ) : g.t n ≤ u.t i ∧ u.t i ≤ g.t 0 :=
    ⟨g.dec (min_le_right _ _),g.dec (Nat.zero_le _)⟩
  have hh (i : ℕ) (hi : i ≤ n) : u.t i = g.t i := by
    simp [u,min_eq_left hi]
  have hstep := (whitehouse_theorem_D_1 (g.t n) (g.t 0) (g.pos n)
    (g.dec (Nat.zero_le n))).2.2 d u hu
  let J := jumpProduct d (g.t n) (g.t 0)
  let Z := jumpVector (d := d) (g.t n) (g.t 0)
  let seq : (Fin d → JumpSeed) → Trace d := fun w i => Z (u.t i).toNNReal w
  have hm : LaplaceMarginals u (J.map seq) := by
    refine ⟨hstep.1, fun k => ⟨(hstep.2 k).1, ?_⟩⟩
    have he : parts (d := d) k (Fin.last k) = (fun w => w k) := by funext w; simp [parts]
    simpa [he] using (hstep.2 k).2 (Fin.last k)
  have heq := laplace_prefix_unique g u ν (J.map seq) hν hm n (fun i hi => (hh i hi).symm)
  have hshift : Measurable (fun w : Trace d => fun i => a + w i) :=
    measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)
  have hc : Measurable (clip (Y := Vec d) n) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hz (i : ℕ) (v : Schedule) : Measurable (fun w => Z (v.t i).toNNReal w) :=
    measurable_pi_lambda _ fun j => (jumps_meas _ _).comp
      (measurable_const.prodMk (measurable_pi_apply j))
  have hseq : Measurable seq := measurable_pi_lambda _ fun i => hz i u
  have hs : Measurable (sample (fixedClock g d) Z a) := by
    apply measurable_pi_lambda
    intro i
    simp only [sample,collected,Function.update_self,fixedClock]
    exact measurable_const.add (hz i g)
  have aux := congrArg (fun m : Measure (Trace d) => shifted m a) heq
  unfold shifted at aux ⊢
  rw [Measure.map_map hshift hc, Measure.map_map hshift hc] at aux
  change _ = (J.map (sample (fixedClock g d) Z a)).map (clip n)
  rw [Measure.map_map hc hshift]
  refine Eq.trans aux ?_
  rw [Measure.map_map (hshift.comp hc) hseq,
    Measure.map_map hc hs]
  congr 1
  funext w i
  simp [Function.comp,clip,sample,collected,fixedClock,seq,hh _ (min_le_right _ _)]
