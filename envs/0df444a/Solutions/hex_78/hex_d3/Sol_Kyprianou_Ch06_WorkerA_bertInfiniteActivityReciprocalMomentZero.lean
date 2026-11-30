-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertInfiniteActivityReciprocalMomentZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:33:41.174282+00:00
-- url     : https://prove2.me/submissions/cd0c2523-034b-41d0-b144-0e5546addc00

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Infinite positive activity forces the reciprocal normalised capped moment to vanish. -/
theorem solution (mu : Measure Real) (hinf : mu (Ioi (0 : Real)) = ⊤) :
    Tendsto (fun x : Real => ENNReal.ofReal x /
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu))
      (𝓝[>] 0) (𝓝 0) := by
  let A (x : Real) := ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu
  let B (n : Nat) := Ioi (1 / ((n : Real)+1))
  have hB : Monotone B := by
    intro n m hnm u hu
    change 1 / ((n : Real)+1) < u at hu
    change 1 / ((m : Real)+1) < u
    apply lt_of_le_of_lt _ hu
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hnm : (n : Real) ≤ (m : Real)) 1
  have hunion : (⋃ n : Nat, B n) = Ioi (0 : Real) := by
    ext u
    simp only [mem_iUnion,mem_Ioi,B]
    constructor
    · rintro ⟨n,hn⟩
      exact (show (0 : Real) < 1 / ((n : Real)+1) by positivity).trans hn
    · exact exists_nat_one_div_lt
  have hs : (⨆ n, mu (B n)) = ⊤ := by rw [← hB.measure_iUnion,hunion,hinf]
  have htop : Tendsto (fun x : Real => A x / ENNReal.ofReal x) (𝓝[>] 0) (𝓝 ⊤) := by
    apply ENNReal.tendsto_nhds_top
    intro n
    have hn : (n : ENNReal) < ⨆ j, mu (B j) := by rw [hs]; exact ENNReal.natCast_lt_top n
    obtain ⟨j,hj⟩ := lt_iSup_iff.mp hn
    let d : Real := 1 / ((j : Real)+1)
    have hd : 0 < d := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd)] with x hx hx'
    change 0 < x at hx
    change x < d at hx'
    have hsubset : B j ⊆ Ioi (0 : Real) := fun u hu => hd.trans (show d < u from hu)
    have hA : ENNReal.ofReal x * mu (B j) ≤ A x := by
      have he : (∫⁻ u in B j, ENNReal.ofReal (min x u) ∂mu) =
          ENNReal.ofReal x * mu (B j) := by
        rw [show (∫⁻ u in B j, ENNReal.ofReal (min x u) ∂mu) =
            ∫⁻ _ in B j, ENNReal.ofReal x ∂mu from by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro u hu
          dsimp only
          rw [min_eq_left (hx'.le.trans (show d ≤ u from le_of_lt hu))],
          lintegral_const,Measure.restrict_apply_univ]
      rw [← he]
      exact lintegral_mono_set hsubset
    have hx0 := ne_of_gt (ENNReal.ofReal_pos.mpr hx)
    have hq : mu (B j) ≤ A x / ENNReal.ofReal x := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hx0) (Or.inl ENNReal.ofReal_ne_top)).mpr
      simpa only [mul_comm] using hA
    exact hj.trans_le hq
  have hi : Tendsto (fun x : Real => (A x / ENNReal.ofReal x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.inv_top] using (continuous_inv.continuousAt.tendsto.comp htop)
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hx)))
