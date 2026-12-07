-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.progeny_discount_truncation_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:16:07.55758+00:00
-- url     : https://prove2.me/submissions/55754d7d-356f-4554-9ca9-b13fcb06be41

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q : Time) :
    Tendsto (fun n : ℕ => ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
      ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), Y.process s.toNNReal w ∂volume) ∂Y.law x)
      atTop (nhds (∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        Progeny.total Y.process w) ∂Y.law x)) := by
  let g := Immigration.expNegExtended
  have he : g = expNegMass 1 := by
    funext z
    by_cases hz : z = ⊤ <;> simp [g,Immigration.expNegExtended,expNegMass,hz]
  have hg : Continuous g := he ▸ (positive_laplace_kernel_continuous 1 zero_lt_one).1
  have hb (z : Mass) : g z ≤ 1 := by
    by_cases hz : z = ⊤
    · simp [g,Immigration.expNegExtended,hz]
    · simp only [g,Immigration.expNegExtended,if_neg hz]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  obtain ⟨U,hU,hEq⟩ := joint_population_version Y hY
  let A := fun (n : ℕ) (w : Ω) => ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), Y.process s.toNNReal w ∂volume
  let B := fun (p : ℝ × Ω) => U (p.1.toNNReal,p.2)
  have hB : Measurable B := hU.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let F := fun (n : ℕ) (w : Ω) => g ((q : Mass) * A n w)
  have hF (n : ℕ) : AEMeasurable (F n) (Y.law x) := by
    have hI : Measurable (fun w => ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), B (s,w) ∂volume) :=
      hB.lintegral_prod_left'
    refine ⟨fun w => g ((q : Mass) * ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), B (s,w) ∂volume),
      hg.measurable.comp (measurable_const.mul hI),?_⟩
    filter_upwards [hEq x] with w hw
    unfold F A
    congr 2
    exact lintegral_congr fun s => (hw s.toNNReal).symm
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (1 : Mass)) hF
    (fun n => Eventually.of_forall fun w => hb _) (by simp) (?_ : ∀ᵐ w ∂Y.law x, _)
  apply Eventually.of_forall
  intro w
  have hMono : Monotone (fun n => A n w) := by
    intro a b h
    apply lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right (by exact_mod_cast h)) le_rfl) le_rfl
  have hUnion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi (0 : ℝ) := by
    ext t
    constructor
    · exact fun ht => ((mem_iUnion.mp ht).choose_spec).1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
  have hAll : (⨆ n, A n w) = Progeny.total Y.process w := by
    rw [← setLIntegral_iUnion_of_directed (fun s : ℝ => Y.process s.toNNReal w)
      (monotone_nat_of_le_succ fun n => Ioc_subset_Ioc_right (by push_cast; linarith)).directed_le,
      hUnion, restrict_Ioi_eq_restrict_Ici]
    rfl
  have ht := tendsto_atTop_iSup hMono
  rw [hAll] at ht
  exact hg.continuousAt.tendsto.comp
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp ht)
