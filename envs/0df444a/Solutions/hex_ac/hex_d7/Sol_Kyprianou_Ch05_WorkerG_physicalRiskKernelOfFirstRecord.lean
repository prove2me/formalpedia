-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.physicalRiskKernelOfFirstRecord
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:46.715494+00:00
-- url     : https://prove2.me/submissions/dc058f12-b3cf-4a23-a1ae-798e8ec5afd5

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_e5.hex_a3.Thm_Kyprianou_Ch05_WorkerG_defectiveRiskLawFromRecordRegeneration
import Theorems.hex_5a.hex_54.Thm_Kyprianou_Ch05_WorkerG_universalFirstRecordMaps
import Theorems.hex_a7.hex_f2.Thm_Kyprianou_Ch05_WorkerG_universalFirstRecordProduct
import Theorems.hex_69.hex_21.Thm_Kyprianou_Ch05_WorkerG_defectivePathStateLaws
import Theorems.hex_51.hex_d4.Thm_Kyprianou_Ch05_WorkerG_iteratedRecordPathGeometry

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05
open MeasureTheory Set Filter ProbabilityTheory Function
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ w, IsCadlag (fun t => X t w))
    (F : Measure ℝ) [IsProbabilityMeasure F] (hFpos : F (Iic 0) = 0)
    (r : ENNReal) (hr : r < 1)
    (hFirst : let τ : Ω → WithTop NNReal := fun w =>
                sInf {v : WithTop NNReal | ∃ t : NNReal, v = ↑t ∧ 0 < t ∧ X t w < 0}
              (P.restrict {w | τ w ≠ ⊤}).map
                (fun w => -X ((τ w).untopD 0) w) = r • F)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let Y : NNReal → Ω → ℝ := fun t w => -X t w
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by
  classical
  obtain ⟨c,j,R,hcm,hjm,hRm,hMaps⟩ := Kyprianou.Ch05.WorkerG.universalFirstRecordMaps
  let V : Ω → (NNReal → ℝ) := fun w t => X t w
  let μ := P.map V
  have hv : Measurable V := measurable_pi_iff.mpr hm
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hv.aemeasurable
  let C : Set (NNReal → ℝ) := {z | c z ≠ ⊤}
  have hC : MeasurableSet C := (hcm (measurableSet_singleton ⊤)).compl
  have hFresh := Kyprianou.Ch05.WorkerG.universalFirstRecordProduct P X hX hm hc F r c j R hcm hjm hRm hMaps hFirst
  let Z : ℕ → Ω → (NNReal → ℝ) := Nat.rec V (fun _ z => R ∘ z)
  let J : ℕ → Ω → ℝ := fun n w => j (Z n w)
  let S : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun n s w => s w + J n w)
  let T : ℕ → Ω → NNReal := Nat.rec (fun _ => 0)
    (fun n t w => t w + (c (Z n w)).untopD 0)
  let D : ℕ → Set Ω := Nat.rec univ (fun n d => d ∩ (Z n) ⁻¹' C)
  have hmZ (n : ℕ) : Measurable (Z n) := by
    induction n with
    | zero => exact hv
    | succ n ih => exact hRm.comp ih
  have hmJ (n : ℕ) : Measurable (J n) := hjm.comp (hmZ n)
  have hmS (n : ℕ) : Measurable (S n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact ih.add (hmJ n)
  have hmD (n : ℕ) : MeasurableSet (D n) := by
    induction n with
    | zero => exact MeasurableSet.univ
    | succ n ih => exact ih.inter (hmZ n hC)
  have hAnti : Antitone D := antitone_nat_of_succ_le fun n => inter_subset_left
  obtain ⟨hState,hPair⟩ := Kyprianou.Ch05.WorkerG.defectivePathStateLaws P μ F r hr C hC j R hjm hRm
    hFresh S Z D hmS hmZ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hMarginal (n : ℕ) : (P.restrict (D n)).map (S n) =
      r^n • renewalConvolutionPower F n := by
    have hh := congrArg (fun M : Measure (ℝ × (NNReal → ℝ)) => M.map Prod.fst) (hState n)
    rw [Measure.map_map measurable_fst ((hmS n).prodMk (hmZ n)),
      Measure.map_fst_prod,measure_univ,one_smul] at hh
    exact hh
  have hStep (n : ℕ) :
      (P.restrict (D (n+1))).map (fun w => (S n w,J n w)) =
        (r • (P.restrict (D n)).map (S n)).prod F := by
    rw [hMarginal n,smul_smul,← pow_succ']
    exact hPair n
  have hpos (n : ℕ) : ∀ᵐ w ∂P, w ∈ D (n+1) → 0 < J n w := by
    have h := congrArg (fun M : Measure (ℝ × ℝ) => M (univ ×ˢ Iic 0)) (hPair n)
    rw [Measure.map_apply ((hmS n).prodMk (hmJ n)) (MeasurableSet.univ.prod measurableSet_Iic),
      Measure.restrict_apply (((hmS n).prodMk (hmJ n)) (MeasurableSet.univ.prod measurableSet_Iic)),
      Measure.prod_prod,hFpos,mul_zero] at h
    rw [ae_iff]
    have he : {w | ¬ (w ∈ D (n+1) → 0 < J n w)} =
        (fun w => (S n w,J n w)) ⁻¹' (univ ×ˢ Iic 0) ∩ D (n+1) := by
      ext w
      simp [not_lt,and_comm]
    rw [he]
    exact h
  have hposAll : ∀ᵐ w ∂P, ∀ n, w ∈ D (n+1) → 0 < J n w := ae_all_iff.mpr hpos
  have hgeom (w : Ω) := Kyprianou.Ch05.WorkerG.iteratedRecordPathGeometry (fun t => X t w)
    (congrFun hX.start_zero w) (fun t => (hc w t).1) c j R hMaps
    (fun n => T n w) (fun n => S n w) (fun n => Z n w)
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hMono : ∀ᵐ w ∂P, Monotone (fun n => S n w) :=
    Eventually.of_forall (fun w => (hgeom w).2.2.1)
  let Y : NNReal → Ω → ℝ := fun t w => -X t w
  have hGeom : ∀ᵐ w ∂P,
      (∀ n, Y (T n w) w = S n w) ∧
      (∀ n, w ∈ D (n+1) → T n w < T (n+1) w ∧
        ∀ t, t < T (n+1) w → Y t w ≤ S n w) ∧
      (∀ n, w ∈ D n → w ∉ D (n+1) → ∀ t, Y t w ≤ S n w) := by
    filter_upwards [hposAll] with w hw
    obtain ⟨_,hheight,_,hbefore,hdead,hstrict⟩ := hgeom w
    refine ⟨fun n => (hheight n).symm,fun n hn => ⟨hstrict n (hw n hn),hbefore n⟩,?_⟩
    intro n hn hnot
    have htop : c (Z n w) = ⊤ := by
      by_contra hh
      exact hnot ⟨hn,hh⟩
    exact hdead n htop
  exact Kyprianou.Ch05.WorkerG.defectiveRiskLawFromRecordRegeneration P Y F r hr T S J D
    hmS hmJ hmD rfl hAnti (Eventually.of_forall (fun _ => rfl))
    (fun _ => Eventually.of_forall (fun _ => rfl))
    hStep hMono hGeom x hx A B hA hB
