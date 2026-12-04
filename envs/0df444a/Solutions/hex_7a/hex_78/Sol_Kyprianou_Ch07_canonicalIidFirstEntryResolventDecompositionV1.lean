-- Prove2me | solution 1 for Kyprianou.Ch07.canonicalIidFirstEntryResolventDecompositionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:27:19.143576+00:00
-- url     : https://prove2.me/submissions/1901844b-eec6-4292-ae7e-16fe9284a6fe

import Theorems.hex_7b.hex_cc.Thm_Kyprianou_Ch07_iidLagExpectationOnPrefixRestrictionV1
import Theorems.hex_28.hex_71.Thm_Kyprianou_Ch07_discountedRewardsSplitAtFirstEntryV1
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (B : Set ℝ) (hB : MeasurableSet B)
    (y : ℝ) (r : ℝ≥0∞) (hr : r ≤ 1) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let X (n : ℕ) (w : ℕ → ℝ) := y + ∑ i ∈ Finset.range n, w i
    let T (n : ℕ) := {w | ∀ j ≤ n, X j w ∉ B}
    let G (f : ℝ → ℝ≥0∞) (z : ℝ) :=
      ∑' m : ℕ, r^m * ∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    ∃ κ : Measure ℝ, κ univ ≤ 1 ∧ κ Bᶜ=0 ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        G f y = (∑' n : ℕ, r^n * ∫⁻ w in T n, f (X n w) ∂P) + ∫⁻ z, G f z ∂κ := by
  have disjointDiscountedStoppedPositionsSubprobabilityV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Function.onFun Disjoint E))
      (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
      (B : Set ℝ) (hB : MeasurableSet B) (hXB : ∀ n ω, ω ∈ E n → X n ω ∈ B)
      (r : ℝ≥0∞) (hr : r ≤ 1) :
      let κ := Measure.sum (fun n => r^n • (P.restrict (E n)).map (X n))
      κ univ ≤ 1 ∧ κ Bᶜ = 0 ∧
        ∀ G : ℝ → ℝ≥0∞, Measurable G → (∫⁻ z, G z ∂κ) =
          ∑' n, r^n*(∫⁻ ω in E n, G (X n ω) ∂P) := by
    let κ := Measure.sum (fun n => r^n • (P.restrict (E n)).map (X n))
    refine ⟨?_,?_,?_⟩
    · change κ univ ≤ _
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have hp (n : ℕ) : (r^n • (P.restrict (E n)).map (X n)) univ = r^n * P (E n) := by
        rw [Measure.smul_apply,Measure.map_apply (hX n) MeasurableSet.univ,
          Set.preimage_univ,Measure.restrict_apply_univ,smul_eq_mul]
      simp only [hp]
      calc
        _ ≤ ∑' n, P (E n) := ENNReal.tsum_le_tsum (fun n => by
          have hh := pow_le_one₀ (show (0:ℝ≥0∞) ≤ r from bot_le) hr (n := n)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (show 0 ≤ P (E n) from bot_le))
        _ = P (⋃ n, E n) := (measure_iUnion hd hE).symm
        _ ≤ _ := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    · change κ Bᶜ = _
      rw [Measure.sum_apply _ hB.compl]
      have hz (n : ℕ) : ((X n) ⁻¹' Bᶜ) ∩ E n = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨hω,hω'⟩
        exact hω (hXB n ω hω')
      simp only [Measure.smul_apply,Measure.map_apply (hX _) hB.compl,
        Measure.restrict_apply (hB.compl.preimage (hX _)),hz,measure_empty,smul_zero,tsum_zero]
    · intro G hG
      change (∫⁻ z, G z ∂κ) = _
      rw [lintegral_sum_measure]
      apply tsum_congr
      intro n
      rw [lintegral_smul_measure,lintegral_map hG (hX n),smul_eq_mul]

  classical
  let P := Measure.infinitePi (fun _ : ℕ => M)
  let X (n : ℕ) (w : ℕ → ℝ) := y + ∑ i ∈ Finset.range n, w i
  let A (n : ℕ) := X n ⁻¹' B
  let E (k : ℕ) := A k \ ⋃ j : Fin k, A j
  let T (n : ℕ) := {w | ∀ j ≤ n, X j w ∉ B}
  let Gm (f : ℝ → ℝ≥0∞) (m : ℕ) (z : ℝ) :=
    ∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
  let G (f : ℝ → ℝ≥0∞) (z : ℝ) := ∑' m : ℕ, r^m * Gm f m z
  let κ := Measure.sum (fun n => r^n • (P.restrict (E n)).map (X n))
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hA (n : ℕ) : MeasurableSet (A n) := hB.preimage (hX n)
  have hE (k : ℕ) : MeasurableSet (E k) := (hA k).diff (MeasurableSet.iUnion fun j => hA j)
  have hED : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro w hwj hwk
    rcases lt_or_gt_of_ne hjk with hlt|hlt
    · exact hwk.2 (Set.mem_iUnion.mpr ⟨⟨j,hlt⟩,hwj.1⟩)
    · exact hwj.2 (Set.mem_iUnion.mpr ⟨⟨k,hlt⟩,hwk.1⟩)
  have hQ := disjointDiscountedStoppedPositionsSubprobabilityV1 P E hE hED X hX B hB
    (fun n w hw => hw.1) r hr
  refine ⟨κ,hQ.1,hQ.2.1,?_⟩
  intro f hf
  have hGm (m : ℕ) : Measurable (Gm f m) := by
    have hh : Measurable (fun p : ℝ × (Fin m → ℝ) => f (p.1+∑ i, p.2 i)) :=
      hf.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))
    exact hh.lintegral_prod_right'
  have hG : Measurable (G f) :=
    Measurable.tsum fun m => (measurable_const.mul (hGm m))
  have hMarg (n : ℕ) : (∫⁻ w, f (X n w) ∂P) = Gm f n y := by
    let I (w : ℕ → ℝ) (i : Fin n) := w i
    let U (z : Fin n → ℝ) := y+∑ i,z i
    have hI : Measurable I := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
    have hU : Measurable U := measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    have him : P.map I = Measure.pi (fun _ : Fin n => M) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i:ℕ)) Fin.val_injective,
        Measure.infinitePi_eq_pi]
    have he (w : ℕ → ℝ) : X n w = U (I w) := by simp [X,U,I,Fin.sum_univ_eq_sum_range]
    simp only [he]
    change (∫⁻ w, (f ∘ U) (I w) ∂P) = _
    rw [← lintegral_map (hf.comp hU) hI,him]
    rfl
  have hLag (k m : ℕ) : (∫⁻ w in E k, f (X (k+m) w) ∂P) =
      ∫⁻ z, Gm f m z ∂(Measure.map (X k) (P.restrict (E k))) := by
    let I (w : ℕ → ℝ) (i : Fin k) := w i
    let U (n : ℕ) (z : Fin k → ℝ) := y+∑ i ∈ Finset.range n, if hi : i < k then z ⟨i,hi⟩ else 0
    have hU (n : ℕ) : Measurable (U n) := by
      apply measurable_const.add
      apply Finset.measurable_sum
      intro i hi
      by_cases h : i < k
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
    have he (n : ℕ) (hn : n ≤ k) (w : ℕ → ℝ) : U n (I w) = X n w := by
      dsimp only [U,X]
      congr 1; apply Finset.sum_congr rfl; intro i hi
      exact dif_pos ((Finset.mem_range.mp hi).trans_le hn)
    let C (n : ℕ) := U n ⁻¹' B
    let D := C k \ ⋃ j : Fin k, C j
    have hD : MeasurableSet D := (hB.preimage (hU k)).diff (MeasurableSet.iUnion fun j => hB.preimage (hU j))
    have hPre : E k = I ⁻¹' D := by
      ext w
      simp only [E,A,Set.mem_sdiff,Set.mem_iUnion,Set.mem_preimage,D,C]
      rw [he k le_rfl]
      have hpre (j : Fin k) : U j (I w)=X j w := he j (Nat.le_of_lt j.isLt) w
      simp only [hpre]
    rw [hPre]
    exact Kyprianou.Ch07.iidLagExpectationOnPrefixRestrictionV1 M k m D hD y f hf
  have hAfter (k : ℕ) : (∫⁻ z, G f z ∂(Measure.map (X k) (P.restrict (E k)))) =
      ∑' m : ℕ, r^m * ∫⁻ w in E k, f (X (k+m) w) ∂P := by
    change (∫⁻ z, ∑' m : ℕ, r^m * Gm f m z ∂(Measure.map (X k) (P.restrict (E k)))) = _
    have hMeas (m : ℕ) : Measurable (fun z : ℝ => r^m * Gm f m z) :=
      measurable_const.mul (hGm m)
    rw [lintegral_tsum (f := fun m z => r^m * Gm f m z) (fun m => (hMeas m).aemeasurable)]
    apply tsum_congr
    intro m
    rw [lintegral_const_mul _ (hGm m),← hLag k m]
  have hsplit := Kyprianou.Ch07.discountedRewardsSplitAtFirstEntryV1 P A hA (fun n w => f (X n w))
    (fun n => hf.comp (hX n)) r
  change G f y = (∑' n, r^n * ∫⁻ w in T n, f (X n w) ∂P) + _
  rw [hQ.2.2 (G f) hG]
  have hsplit' : G f y = (∑' n, r^n * ∫⁻ w in T n, f (X n w) ∂P) +
      ∑' k : ℕ, r^k * ∑' m : ℕ, r^m * ∫⁻ w in E k, f (X (k+m) w) ∂P := by
    dsimp only at hsplit
    change (∑' n, r^n * ∫⁻ w, f (X n w) ∂P) =
      (∑' n, r^n * ∫⁻ w in T n, f (X n w) ∂P) +
        ∑' k : ℕ, r^k * ∑' m : ℕ, r^m * ∫⁻ w in E k, f (X (k+m) w) ∂P at hsplit
    simp_rw [hMarg] at hsplit
    exact hsplit
  have hIntegrals (k : ℕ) : (∫⁻ w in E k, G f (X k w) ∂P) =
      ∑' m : ℕ, r^m * ∫⁻ w in E k, f (X (k+m) w) ∂P := by
    rw [← lintegral_map hG (hX k)]
    exact hAfter k
  simp_rw [hIntegrals]
  exact hsplit'
