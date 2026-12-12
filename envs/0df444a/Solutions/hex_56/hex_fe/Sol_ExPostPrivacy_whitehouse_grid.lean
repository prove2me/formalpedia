-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_grid
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:33:24.973522+00:00
-- url     : https://prove2.me/submissions/de45deb9-2742-437a-b22a-3e03daf1b727
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_29.hex_e4.Thm_ExPostPrivacy_vector_brownian_grid
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem grid_unique {d : ℕ} {g : Schedule} {P Q : Measure (Trace d)}
    (hp : BrownianPath g P) (hq : BrownianPath g Q) : P = Q := by
  have : IsProbabilityMeasure P := hp.1
  have : IsProbabilityMeasure Q := hq.1
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => Vec d))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ (by simp)
  intro S hS
  rw [measurableCylinders_nat] at hS
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hS
  obtain ⟨n,U,hU,rfl⟩ := hS
  let F := fun (w : Trace d) (i : Fin (n+1)) => parts n i w
  have hm (i : Fin (n+1)) : Measurable (parts (d := d) n i) := by
    unfold parts
    split_ifs with h
    · exact measurable_pi_apply n
    · exact (measurable_pi_apply i.val).sub (measurable_pi_apply (i.val+1))
  have hf : Measurable F := measurable_pi_lambda _ hm
  have hl : P.map F = Q.map F := by
    exact ((hp.2 n).1.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).trans
      ((congrArg Measure.pi (funext fun i => ((hp.2 n).2 i).trans ((hq.2 n).2 i).symm)).trans
        ((hq.2 n).1.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).symm)
  have recover (i : ℕ) (hi : i ≤ n) :
      ∃ f : (Fin (n+1) → Vec d) → Vec d, Measurable f ∧ ∀ w, f (F w) = w i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      refine ⟨fun z => z (Fin.last n), measurable_pi_apply _, ?_⟩
      intro w
      simp [F, parts]
    | of_succ i hi ih =>
      obtain ⟨f,hmf,he⟩ := ih
      let j : Fin (n+1) := ⟨i, by omega⟩
      refine ⟨fun z => z j + f z, (measurable_pi_apply j).add hmf, ?_⟩
      intro w
      change F w j + f (F w) = _
      rw [he]
      simp [F, j, parts, hi.ne]
  choose f mf ef using recover
  let R := fun z (i : Finset.Iic n) => f i.val (Finset.mem_Iic.mp i.property) z
  have hr : Measurable R := measurable_pi_lambda _ (fun i => mf _ _)
  have he : cylinder (Finset.Iic n) U = F ⁻¹' (R ⁻¹' U) := by
    ext w
    have hR : R (F w) = (Finset.Iic n).restrict w :=
      funext fun i => ef _ _ _
    simp [cylinder, hR]
  rw [he, ← Measure.map_apply hf (hr hU), ← Measure.map_apply hf (hr hU), hl]

theorem solution {d : ℕ} (g : Schedule) (ν : Measure (Trace d))
    (hν : BrownianPath g ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : ℝ≥0 → Ω → Vec d),
      VectorBM B μ ∧ (∀ a, sequenceLaw (fixedClock g d) B μ a = shifted ν a) ∧
      ∀ s a, stopped (fixedClock g d) B μ s a = s.law ν a := by
  obtain ⟨Ω,inst,μ,B,hB,hg⟩ := vector_brownian_grid d
  have hseq (a : Vec d) : sequenceLaw (fixedClock g d) B μ a = shifted ν a := by
    let W := fun (w : Ω) n => B (g.t n).toNNReal w
    have hm : Measurable W := measurable_pi_lambda _ (fun n =>
      hB.2.1.comp (measurable_const.prodMk measurable_id))
    have hh : Measurable (fun (w : Trace d) i => a + w i) :=
      measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))
    have he : μ.map W = ν := grid_unique (hg g) hν
    unfold shifted sequenceLaw
    rw [← he, Measure.map_map hh hm]
    apply congrArg (fun f => μ.map f)
    funext w n
    simp only [sample, collected, Function.update_self]
    rfl
  refine ⟨Ω,inst,μ,B,hB,hseq,?_⟩
  intro s a
  unfold stopped Stop.law
  rw [hseq]
