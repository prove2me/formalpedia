-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.progeny_zero_rate_from_positive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:43:24.082532+00:00
-- url     : https://prove2.me/submissions/93f99796-15e3-4643-bd22-969370c4c1aa

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z) (T : Mechanism.Parameters)
    (hkill : T.killing = 0) (hg : MechanismGrows T) (x : Time)
    (h : ∀ q : Time, 0 < q →
      (∫⁻ w, extendedProgenyLaplace q (Z w) ∂P) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))) :
    (∫⁻ w, extendedProgenyLaplace 0 (Z w) ∂P) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) 0) * (x : Mass)) := by
  let ψ := Mechanism.psi T
  let Φ := Progeny.rightInverse ψ
  let l := nhdsWithin (0 : Time) (Ioi 0)
  obtain ⟨r,hr,hroot,hpos⟩ := Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive T hkill hg
  have h0 : ψ 0 = 0 := by simp [ψ,Mechanism.psi,Mechanism.jumpIntegrand,hkill]
  have hconv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hbelow (θ : Time) (hθr : θ ≤ r) : ψ θ ≤ 0 := by
    rcases eq_or_lt_of_le hθr with he | hlt
    · simpa [ψ,he] using hr.le
    by_cases he : θ = 0
    · simp [he,h0]
    have hθ0 : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr he
    have hltR : (θ : ℝ) < (r : ℝ) := by exact_mod_cast hlt
    have H := hconv.secant_mono_aux1 (x := (0 : ℝ)) (y := (θ : ℝ)) (z := (r : ℝ))
      (by simp) r.coe_nonneg hθ0 hltR
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,show Mechanism.psi T 0 = 0 from h0,
      hr,sub_zero,mul_zero,zero_add] at H
    exact nonpos_of_mul_nonpos_right H (hθ0.trans hltR)
  have hΦ : Tendsto Φ l (nhds (r : Mass)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with q (hq : (0 : Time) < q)
      apply ha.trans_le
      rw [show Φ q = _ from Progeny.rightInverse_positive ψ q hq.ne']
      apply le_sInf
      rintro _ ⟨θ,hθ,rfl⟩
      apply ENNReal.coe_le_coe.mpr
      by_contra! ht
      exact (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq).not_ge (hθ.trans (hbelow θ ht.le))
    · intro a ha
      obtain ⟨b,hrb,hba⟩ := exists_between ha
      let θ := b.toNNReal
      have hθ : (θ : Mass) = b := ENNReal.coe_toNNReal hba.ne_top
      have ht : r < θ := by rw [← ENNReal.coe_lt_coe,hθ]; exact hrb
      let c := Real.toNNReal (ψ θ)
      have hc : 0 < c := Real.toNNReal_pos.mpr (hpos θ ht)
      filter_upwards [(eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with q hqc (hq : (0 : Time) < q)
      apply lt_of_le_of_lt _ hba
      rw [← hθ,show Φ q = _ from Progeny.rightInverse_positive ψ q hq.ne']
      apply sInf_le
      refine ⟨θ, ?_, rfl⟩
      have H : (q : ℝ) ≤ (c : ℝ) := by exact_mod_cast hqc.le
      rw [show (c : ℝ) = ψ θ from Real.coe_toNNReal _ (hpos θ ht).le] at H
      exact H
  have hker (q : Time) (z : Mass) : extendedProgenyLaplace q z = expNegMass q z := by
    by_cases hz : z = ⊤
    · subst z
      by_cases hq : q = 0 <;> simp [extendedProgenyLaplace,expNegMass,Immigration.expNegExtended,hq]
    · by_cases hq : q = 0
      · simp [extendedProgenyLaplace,expNegMass,hz,hq]
      · simp [extendedProgenyLaplace,expNegMass,Immigration.expNegExtended,hq,hz,
          ENNReal.mul_ne_top ENNReal.coe_ne_top hz,ENNReal.toReal_mul]
  have hm (q : Time) : Measurable (fun w => expNegMass q (Z w)) := by
    unfold expNegMass
    have hh : Measurable (fun z : Mass => ENNReal.ofReal (Real.exp (-((q : ℝ) * z.toReal)))) := by
      fun_prop
    exact Measurable.ite (hZ (measurableSet_singleton (⊤ : Mass))) measurable_const (hh.comp hZ)
  have hb (q : Time) (w : Ω) : expNegMass q (Z w) ≤ 1 := by
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)))
  have hL : Tendsto (fun q : Time => ∫⁻ w, extendedProgenyLaplace q (Z w) ∂P) l
      (nhds (∫⁻ w, extendedProgenyLaplace 0 (Z w) ∂P)) := by
    simp only [hker]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
      (Eventually.of_forall hm) (Eventually.of_forall fun q => Eventually.of_forall (hb q))
      (by simp) (Eventually.of_forall fun w => ?_)
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    by_cases hw : Z w = ⊤
    · simp [expNegMass,hw]
    · simp only [expNegMass,if_neg hw]
      exact (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt
  have hfinite : (r : Mass) * (x : Mass) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  have hR0 : Tendsto (fun q : Time => Φ q * (x : Mass)) l (nhds ((r : Mass) * (x : Mass))) :=
    ENNReal.Tendsto.mul_const hΦ (Or.inr ENNReal.coe_ne_top)
  have hR : Tendsto (fun q : Time => Immigration.expNegExtended (Φ q * (x : Mass))) l
      (nhds (Immigration.expNegExtended ((r : Mass) * (x : Mass)))) := by
    have H := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_exp.continuousAt.tendsto.comp
        (((ENNReal.continuousAt_toReal hfinite).tendsto.comp hR0).neg))))
    simp only [Function.comp_def] at H
    rw [show Immigration.expNegExtended ((r : Mass) * (x : Mass)) = _ from if_neg hfinite]
    refine H.congr' ?_
    filter_upwards [hR0.eventually (eventually_lt_nhds hfinite.lt_top)] with q hq
    exact (if_neg hq.ne).symm
  rw [Progeny.rightInverse_zero,hroot]
  exact tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [self_mem_nhdsWithin] with q (hq : (0 : Time) < q)
    exact (h q hq).symm))
