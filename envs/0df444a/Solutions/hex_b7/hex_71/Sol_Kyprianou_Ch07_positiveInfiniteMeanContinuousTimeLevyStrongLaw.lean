-- Prove2me | solution 1 for Kyprianou.Ch07.positiveInfiniteMeanContinuousTimeLevyStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:07:11.994864+00:00
-- url     : https://prove2.me/submissions/b693471b-b805-494f-b014-dcb51c4a0586

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch04_ito43_levy_nat_grid_independent
import Theorems.hex_a3.hex_eb.Thm_Kyprianou_Ch07_Bridges_positiveInfiniteMeanIIDStrongLaw
import Theorems.hex_e9.hex_b3.Thm_Kyprianou_Ch07_Bridges_integrableTransformedUnitMaxima
import Theorems.hex_76.hex_cb.Thm_Kyprianou_Ch07_Bridges_stationaryIntegrableSequenceSublinear
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hMean : Kyprianou.Ch07.positiveMeanPart P X = ⊤ ∧
      Kyprianou.Ch07.negativeMeanPart P X < ⊤) :
    ∀ᵐ omega ∂P,
      Tendsto (fun t : NNReal => X t omega / (t : Real))
        atTop atTop := by
  let Z : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  let D : ℕ → Omega → ℝ := fun n w => Z ((n+1:ℕ):NNReal) w - Z (n:NNReal) w
  have hZ := Bridges.realLevySourceToPublished P X hX
  have hi : iIndepFun D P := Kyprianou.Ch04.ito43_levy_nat_grid_independent P Z hZ
    (fun n : ℕ => (n:NNReal)) (fun a b h => by change (a:NNReal) ≤ (b:NNReal); exact_mod_cast h)
  have hAE : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t=0
    · simp [Z,ht,hw]
    · simp [Z,ht]
  have hD (n : ℕ) : IdentDistrib (D n) (X 1) P P := by
    have hm : Measurable (D n) := by
      have hZm (t : NNReal) : Measurable (Z t) := by
        by_cases ht : t = 0
        · simp [Z,ht]
        · simpa [Z,ht] using hX.1 t
      exact (hZm _).sub (hZm _)
    refine ⟨hm.aemeasurable,(hX.1 1).aemeasurable,?_⟩
    have he : D n =ᵐ[P] fun w => X ((n:NNReal)+1) w-X (n:NNReal) w := by
      filter_upwards [hAE] with w hw
      simp [D,hw,Nat.cast_add]
    rw [Measure.map_congr he]
    exact hX.2.2.1 (n:NNReal) 1
  have hmD (n : Nat) : Measurable (D n) := by
    have hZm (t : NNReal) : Measurable (Z t) := by
      by_cases ht : t = 0
      · simp [Z,ht]
      · simpa [Z,ht] using hX.1 t
    exact (hZm _).sub (hZm _)
  have hpD : (∫⁻ w, ENNReal.ofReal (D 0 w) ∂P) = ⊤ := by
    have he : (∫⁻ w, ENNReal.ofReal (D 0 w) ∂P) =
        (∫⁻ w, ENNReal.ofReal (X 1 w) ∂P) :=
      (hD 0).comp ENNReal.measurable_ofReal |>.lintegral_eq
    exact he.trans hMean.1
  have hnD : (∫⁻ w, ENNReal.ofReal (-D 0 w) ∂P) < ⊤ := by
    have he : (∫⁻ w, ENNReal.ofReal (-D 0 w) ∂P) =
        (∫⁻ w, ENNReal.ofReal (-X 1 w) ∂P) :=
      (hD 0).comp (ENNReal.measurable_ofReal.comp measurable_neg) |>.lintegral_eq
    exact he.trans_lt hMean.2
  have hident (n : Nat) : IdentDistrib (D n) (D 0) P P := (hD n).trans (hD 0).symm
  have hs := Kyprianou.Ch07.Bridges.positiveInfiniteMeanIIDStrongLaw P D hmD hi hident hpD hnD
  have hskeleton : ∀ᵐ w ∂P, Tendsto (fun n : Nat => X n w / (n : Real)) atTop atTop := by
    filter_upwards [hs,hAE] with w hw hz
    apply hw.congr
    intro n
    have hsum : ∑ i ∈ Finset.range n, D i w = Z (n:NNReal) w := by
      induction n with
      | zero => simp [Z]
      | succ m ih =>
        rw [Finset.sum_range_succ,ih]
        change Z (m:NNReal) w + (Z ((m+1:Nat):NNReal) w - Z (m:NNReal) w) = _
        ring
    rw [hsum,hz]
    simp only [div_eq_mul_inv,mul_comm]
  let g : Real → Real := fun x => max (-x) 0
  have hg : Continuous g := continuous_id.neg.max continuous_const
  have hgn (x : Real) : 0 ≤ g x := le_max_right _ _
  have hLip (x y : Real) : g x ≤ g y + |y-x| := by
    apply max_le
    · have h1 := le_max_left (-y) 0
      have h2 := le_abs_self (y-x)
      dsimp [g]
      linarith
    · exact add_nonneg (hgn _) (abs_nonneg _)
  have hgint : Integrable (fun w => g (X 1 w)) P := by
    refine ⟨(hg.measurable.comp (hX.1 1)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => hgn _)]
    have he : (fun w => ENNReal.ofReal (g (X 1 w))) =
        fun w => ENNReal.ofReal (-X 1 w) := by
      funext w
      dsimp [g]
      by_cases h : 0 ≤ -X 1 w
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
    rw [he]
    exact hMean.2
  obtain ⟨M,hm,hl,hint,hpath⟩ :=
    Kyprianou.Ch07.Bridges.integrableTransformedUnitMaxima P X hX g hg (by simp [g])
      hgn hLip hgint
  have hsub := Kyprianou.Ch07.Bridges.stationaryIntegrableSequenceSublinear P M hm hl hint
  filter_upwards [hskeleton,hsub,hpath] with w hS hM hB
  let n : NNReal → Nat := fun t => Nat.floor (t : Real)
  have hN : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k : NNReal)] with t ht
    exact Nat.le_floor (by exact_mod_cast ht)
  have hfloor (t : NNReal) : (n t : Real) ≤ (t : Real) := Nat.floor_le t.2
  have hceil (t : NNReal) : (t : Real) < (n t : Real) + 1 :=
    Nat.lt_floor_add_one (t : Real)
  apply tendsto_atTop.2
  intro B
  have hbt := tendsto_atTop.1 (hS.comp hN) (2*(max B 0+1)+1)
  have hmt := (tendsto_order.1 (hM.comp hN)).2 1 (by norm_num)
  have hnt := tendsto_atTop.1 hN 1
  filter_upwards [hbt,hmt,hnt] with t hbt hmt hnt
  change 2*(max B 0+1)+1 ≤ X (n t) w / (n t : Real) at hbt
  change M (n t) w / (n t : Real) < 1 at hmt
  have hnpos : 0 < (n t : Real) := by exact_mod_cast ((show 0 < n t from hnt))
  have hn1 : (1 : Real) ≤ (n t : Real) := by exact_mod_cast hnt
  have htpos : 0 < (t : Real) := hnpos.trans_le (hfloor t)
  have hratio : (1/2 : Real) ≤ (n t : Real)/(t : Real) := by
    apply (le_div_iff₀ htpos).2
    linarith [hceil t]
  have hbound := hB (n t) t (by exact_mod_cast hfloor t)
    (by exact_mod_cast (hceil t).le)
  have hneg : X (n t) w-X t w ≤ M (n t) w := by
    have h := le_max_left (-(X t w-X (n t) w)) 0
    change max (-(X t w-X (n t) w)) 0 ≤ M (n t) w at hbound
    linarith
  have hlow : (X (n t) w - M (n t) w)/(t : Real) ≤ X t w/(t : Real) :=
    div_le_div_of_nonneg_right (by linarith) htpos.le
  have heq : (X (n t) w - M (n t) w)/(t : Real) =
      (X (n t) w/(n t : Real)-M (n t) w/(n t : Real))*((n t : Real)/(t : Real)) := by
    field_simp
  rw [heq] at hlow
  have hnonneg : 0 ≤ X (n t) w/(n t : Real)-M (n t) w/(n t : Real) := by
    linarith [le_max_right B 0]
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hratio),le_max_left B 0,le_max_right B 0]
