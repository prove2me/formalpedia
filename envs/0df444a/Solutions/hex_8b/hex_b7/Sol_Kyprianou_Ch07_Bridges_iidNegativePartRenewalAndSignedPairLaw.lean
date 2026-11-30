-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidNegativePartRenewalAndSignedPairLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:05:39.54446+00:00
-- url     : https://prove2.me/submissions/219ee6bb-ef02-40f6-908b-7949c5e02006

import Theorems.hex_36.hex_a1.Thm_Kyprianou_Ch07_Bridges_nonnegativeWalkWithPositiveStepDrifts
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0}) :
    let Z (n : Nat) (w : Omega) := max 0 (-X n w)
    let F := P.map (X 0)
    let G := P.map (Z 0)
    IsRenewalEpochProcess P Z G ∧
    (∀ᵐ w ∂P, Tendsto (fun n : Nat => renewalEpoch Z n w) atTop atTop) ∧
    (∀ n, P.map (fun w => (renewalEpoch Z n w,X n w)) =
      (P.map (renewalEpoch Z n)).prod F) := by
  classical
  dsimp only
  let g (x : Real) := max 0 (-x)
  let Z (n : Nat) (w : Omega) := g (X n w)
  let S := renewalEpoch Z
  let F := P.map (X 0)
  let G := P.map (Z 0)
  have hg : Measurable g := measurable_const.max measurable_id.neg
  have hz (n : Nat) : Measurable (Z n) := hg.comp (hm n)
  have hZid (n : Nat) : P.map (Z n)=G := by
    change P.map (g ∘ X n)=P.map (g ∘ X 0)
    rw [← Measure.map_map hg (hm n),← Measure.map_map hg (hm 0),hId n]
  have hS (n : Nat) : Measurable (S n) :=
    Finset.measurable_fun_sum _ fun i _ => hz i
  have hIn (n : Nat) : IndepFun (S n) (X n) P := by
    let m (i : Nat) := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace Real)
    have hle (i : Nat) : m i ≤ m0 := (hm i).comap_le
    have hSm : Measurable[⨆ i ∈ Iio n,m i] (S n) := by
      apply Finset.measurable_fun_sum
      intro k hk
      have hX : Measurable[⨆ i ∈ Iio n,m i] (X k) :=
        Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le (Finset.mem_range.mp hk) le_rfl))
      exact hg.comp hX
    have hInd : Indep (⨆ i ∈ Iio n,m i) (m n) P := by
      have h := indep_iSup_of_disjoint hle hi.iIndep
        (show Disjoint (Iio n) ({n}:Set Nat) by simp)
      simpa using h
    apply indepFun_iff_measure_inter_preimage_eq_mul.2
    intro A B hA hB
    exact (hInd.indepSet_of_measurableSet (hSm hA)
      (Measurable.of_comap_le (le_rfl : m n ≤ m n) hB)).measure_inter_eq_mul
  have hG0 : G (Iio (0:Real))=0 := by
    rw [Measure.map_apply (hz 0) measurableSet_Iio]
    have he : Z 0 ⁻¹' Iio (0:Real)=∅ := by ext w; simp [Z,g,not_lt_of_ge]
    rw [he,measure_empty]
  have hG1 : G {0}≠1 := by
    intro h
    have he : P (Z 0 ⁻¹' {0})=1 := by
      rwa [← Measure.map_apply (hz 0) (measurableSet_singleton _)]
    have hc : P (Z 0 ⁻¹' {0})ᶜ=0 := by
      rw [measure_compl ((hz 0) (measurableSet_singleton _)) (measure_ne_top _ _),
        measure_univ,he,tsub_self]
    have hs : {w | X 0 w<0}⊆(Z 0 ⁻¹' {0})ᶜ := by
      intro w hw
      change X 0 w<0 at hw
      change ¬ Z 0 w=0
      dsimp [Z,g]
      exact ne_of_gt ((neg_pos.mpr hw).trans_le (le_max_right _ _))
    exact hNeg.not_ge ((measure_mono hs).trans_eq hc)
  have hR : IsRenewalEpochProcess P Z G := by
    refine ⟨hz,hZid,hG0,hG1,?_⟩
    intro n A B hA hB
    have h := (hIn n).measure_inter_preimage_eq_mul A (g ⁻¹' B) hA (hg hB)
    change P (S n ⁻¹' A ∩ Z n ⁻¹' B)=P (S n ⁻¹' A)*G B
    rw [← hZid n,Measure.map_apply (hz n) hB]
    exact h
  have hStep (n : Nat) : (fun w => S (n+1) w-S n w)=Z n := by
    funext w
    change (∑ k ∈ Finset.range (n+1),Z k w)-(∑ k ∈ Finset.range n,Z k w)=Z n w
    rw [Finset.sum_range_succ]
    ring
  have hI : iIndepFun (fun n w => S (n+1) w-S n w) P := by
    have he : (fun n w => S (n+1) w-S n w)=Z := funext hStep
    rw [he]
    exact hi.comp (fun _ => g) (fun _ => hg)
  have hD := Kyprianou.Ch07.Bridges.nonnegativeWalkWithPositiveStepDrifts P S hS hI
    (fun n => by rw [hStep n,hStep 0,hZid n])
    (by change P ((fun w => S (0+1) w-S 0 w) ⁻¹' Iio (0:Real))=0; rw [hStep 0,← Measure.map_apply (hz 0) measurableSet_Iio]; exact hG0)
    (by change 0<P ((fun w => S (0+1) w-S 0 w) ⁻¹' Ioi (0:Real)); rw [hStep 0]; apply hNeg.trans_le; apply measure_mono; intro w hw
        change X 0 w < 0 at hw; exact (neg_pos.mpr hw).trans_le (le_max_right _ _))
  refine ⟨hR,hD,?_⟩
  intro n
  rw [(hIn n).map_prod_eq_prod_map_map (hS n).aemeasurable (hm n).aemeasurable,hId n]
