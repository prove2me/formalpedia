-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actual_barrier_of_cash_and_profile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:00:33.785063+00:00
-- url     : https://prove2.me/submissions/c492b662-a297-4670-aeca-c4de792f3d35

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_cc.hex_ec.Thm_Noba2018_Periodic_Bridges_arrival_bellman_uniqueness
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
open MeasureTheory Set
open scoped ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r b : ℝ) (hb : 0 ≤ b) (W V : ℝ → ℝ)
    (T : ℕ → Ω → ℝ≥0)
    (K : ℝ → Measure ℝ) (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C ≠ ⊤)
    (hMass : ∀ x ≥ 0, (K x) univ ≤ ρ)
    (hSupp : ∀ x ≥ 0, ∀ᵐ y ∂K x, 0 ≤ y)
    (hProfile : ∀ x ≥ 0, ENNReal.ofReal (profile L q r W V b x) =
      ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) ∂K x)
    (hCap : ∀ x ∈ Icc (0:ℝ) b, ENNReal.ofReal (profile L q r W V b x) ≤ C)
    (hmE : ∀ x n, Measurable (fun w => pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n))
    (hCash : let E := fun n x => ∫⁻ w, pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n ∂P
      (∀ n, Measurable (E n)) ∧
      (∀ x ≥ 0, E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K x) ∧
      (∀ n x, 0 ≤ x → E (n+1) x = ∫⁻ y, E n (min b y) ∂K x)) :
    ∀ x ≥ 0, actualBarrier L q x b T = ENNReal.ofReal (profile L q r W V b x) := by
  have hMatches (x : ℝ) (n : ℕ) (w : Ω) :
      (if (T n w : ℝ≥0∞) ≤ ruin L x T (barrierPayments L x b T) w then
        ENNReal.ofReal (Real.exp (-q*(T n w : ℝ))*barrierPayments L x b T n w) else 0) =
        pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n := by
    let X (t : ℝ≥0) := L.X t w
    let T' (n : ℕ) := T n w
    have hRecord (j : ℕ) : barrierRecord L x b T w j = pathBarrierRecord X T' x b j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change max (barrierRecord L x b T w j) _ = max (pathBarrierRecord X T' x b j) _
        rw [ih]
    have hPay (j : ℕ) : barrierPayments L x b T j w = pathBarrierPayment X T' x b j := by
      unfold barrierPayments pathBarrierPayment
      rw [hRecord,hRecord]
    have hRes (u : ℝ≥0) : reserve L x T (barrierPayments L x b T) u w =
        pathBarrierSurplus X T' x b u := by
      unfold reserve riskProcess paid pathBarrierSurplus
      simp only [hPay,X,T']
    have H : ((T n w : ℝ≥0∞) ≤ ruin L x T (barrierPayments L x b T) w) ↔
        ∀ t < T' n, 0 ≤ pathBarrierSurplus X T' x b t := by
      change ((T n w : ℝ≥0∞) ≤
        ⨅ t : ℝ≥0, ⨅ (_ : reserve L x T (barrierPayments L x b T) t w < 0), (t : ℝ≥0∞)) ↔ _
      simp only [le_iInf_iff, ENNReal.coe_le_coe,hRes,T']
      constructor
      · intro h t ht
        exact le_of_not_gt (fun h' => (not_le_of_gt ht) (h t h'))
      · intro h t ht
        exact le_of_not_gt (fun h' => (not_lt_of_ge (h t h')) ht)
    simpa only [H,hPay,pathBarrierEarned,X,T']
  let S := Set.Ici (0:ℝ)
  have hSum
      (K : S → Measure ℝ) (cash : ℝ → ℝ≥0∞) (reset : ℝ → S)
      (F : ℕ → S → ℝ≥0∞)
      (hF : ∀ n, Measurable (fun y => F n (reset y)))
      (h₀ : ∀ x, F 0 x = ∫⁻ y, cash y ∂K x)
      (hS : ∀ n x, F (n+1) x = ∫⁻ y, F n (reset y) ∂K x) :
      let v := fun n x => ∑ j ∈ Finset.range n, F j x
      (∀ x, v 0 x = 0) ∧
      (∀ n x, v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x) ∧
      (∀ x, (∑' j, F j x) = ⨆ n, v n x) := by
    let v (n : ℕ) (x : S) := ∑ j ∈ Finset.range n, F j x
    refine ⟨fun x => by simp [v],?_,fun x => ENNReal.tsum_eq_iSup_nat⟩
    intro n x
    change v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x
    have hm : Measurable (fun y => v n (reset y)) :=
      Finset.measurable_sum _ fun i _ => hF i
    rw [lintegral_add_right _ hm]
    unfold v
    rw [Finset.sum_range_succ',h₀,lintegral_finsetSum _ (fun i _ => hF i)]
    simp_rw [hS]
    ac_rfl
  let G (x : S) := ENNReal.ofReal (profile L q r W V b x)
  let U (x : S) := K x
  let c (y : ℝ) := ENNReal.ofReal (max 0 (y-b))
  let reset (y : ℝ) : S := ⟨max 0 (min b y), show 0 ≤ max 0 (min b y) from le_max_left _ _⟩
  let E (n : ℕ) (x : S) :=
    ∫⁻ w, pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n ∂P
  have hreset (y : ℝ) (hy : 0 ≤ y) : (reset y).val = min b y :=
    max_eq_right (le_min hb hy)
  have he (n : ℕ) (x : S) :
      E (n+1) x = ∫⁻ y, E n (reset y) ∂U x := by
    refine (hCash.2.2 n x x.property).trans ?_
    apply lintegral_congr_ae
    filter_upwards [hSupp x x.property] with y hy
    simp only [E,hreset y hy]
  have hme (n : ℕ) : Measurable (fun y => E n (reset y)) :=
    (hCash.1 n).comp (measurable_const.max (measurable_const.min measurable_id))
  have hs := hSum U c reset E hme
    (fun x => hCash.2.1 x x.property) he
  let v (n : ℕ) (x : S) := ∑ j ∈ Finset.range n, E j x
  have hm (x : S) : U x univ ≤ ρ := hMass x x.property
  have hb' (y : ℝ) : G (reset y) ≤ C :=
    hCap _ ⟨le_max_left _ _,max_le hb (min_le_left _ _)⟩
  have hg (x : S) : G x = ∫⁻ y, c y + G (reset y) ∂U x := by
    refine (hProfile x x.property).trans ?_
    apply lintegral_congr_ae
    filter_upwards [hSupp x x.property] with y hy
    simp only [c,G,hreset y hy]
  have hUniq := Noba2018.Periodic.Bridges.arrival_bellman_uniqueness U c reset ρ C hρ hC hm
    G hg hb' v hs.1 hs.2.1
  intro x hx
  let x' : S := ⟨x,hx⟩
  change actualBarrier L q x b T = G x'
  rw [hUniq x',← hs.2.2 x']
  unfold actualBarrier policyValue
  simp_rw [hMatches]
  exact lintegral_tsum (fun n => (hmE x n).aemeasurable)
