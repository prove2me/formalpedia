-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.filteredIncrementVectorProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:22:45.442695+00:00
-- url     : https://prove2.me/submissions/34f6b7d4-ced8-4116-815e-cf2afeea2368

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem gridRect {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → E) (hY : ∀ i, Measurable[F (i+1)] (Y i))
    (hInd : ∀ i, Indep (MeasurableSpace.comap (Y i) mE) (F i) P)
    (A : Set Ω) (hA : MeasurableSet[F 0] A)
    (B : ℕ → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    ∀ n, P (A ∩ (⋂ i ∈ Finset.range n, Y i ⁻¹' B i)) =
        P A * ∏ i ∈ Finset.range n, P (Y i ⁻¹' B i) := by
  let C (n : ℕ) := A ∩ (⋂ i ∈ Finset.range n, Y i ⁻¹' B i)
  have hc n : MeasurableSet[F n] (C n) := by
    refine ((F.mono (Nat.zero_le n)) _ hA).inter ?_
    apply (Finset.range n).measurableSet_biInter
    intro i hi
    have H : i+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (F.mono H) _ (hY i (hB i))
  have hs n : C (n+1) = Y n ⁻¹' B n ∩ C n := by
    simp only [C,Finset.range_add_one,Finset.set_biInter_insert]
    exact (inter_left_comm A (Y n ⁻¹' B n) _)
  have hStep n : P (C (n+1)) = P (Y n ⁻¹' B n) * P (C n) := by
    rw [hs]
    exact (Indep_iff _ _ P).mp (hInd n) _ _ ⟨B n,hB n,rfl⟩ (hc n)
  intro n
  change P (C n) = _
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [hStep,ih,Finset.prod_range_succ]
    ac_rfl

theorem solution {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → E) (hY : ∀ i, Measurable[F (i+1)] (Y i))
    (hInd : ∀ i, Indep (MeasurableSpace.comap (Y i) mE) (F i) P)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) (n : ℕ) :
    (P.restrict A).map (fun ω (i : Fin n) => Y i ω) =
      P A • Measure.pi (fun i : Fin n => P.map (Y i)) := by
  let Z (w : Ω) (i : Fin n) := Y i w
  have hm (i : ℕ) : Measurable (Y i) := (hY i).mono (F.le _) le_rfl
  have hZ : Measurable Z := measurable_pi_lambda _ (fun i => hm i)
  have hAm : MeasurableSet A := F.le _ _ hA
  change (P.restrict A).map Z = _
  by_cases h0 : P A = 0
  · rw [Measure.restrict_eq_zero.mpr h0,Measure.map_zero,h0,zero_smul]
  · have hTop : P A ≠ ⊤ := measure_ne_top _ _
    let m i : Measure E := P.map (Y (i : Fin n))
    letI (i : Fin n) : IsProbabilityMeasure (m i) :=
      Measure.isProbabilityMeasure_map ((hm i).aemeasurable)
    let Q := (P A)⁻¹ • (P.restrict A).map Z
    have H : Measure.pi m = Q := by
      apply Measure.pi_eq
      intro G hG
      let B (i : ℕ) : Set E := if hi : i < n then G ⟨i,hi⟩ else univ
      have hB (i : ℕ) : MeasurableSet (B i) := by
        dsimp only [B]
        split
        · exact hG _
        · exact MeasurableSet.univ
      have hPre : Z ⁻¹' (univ.pi G) = ⋂ i ∈ Finset.range n, Y i ⁻¹' B i := by
        ext w
        simp only [mem_preimage,mem_univ_pi,mem_iInter,Finset.mem_range]
        constructor
        · intro H i hi
          simpa only [B,dif_pos hi] using H ⟨i,hi⟩
        · intro H i
          simpa only [B,dif_pos i.isLt] using H i i.isLt
      have hC := gridRect F Y hY hInd A hA B hB n
      simp only [Q,Measure.smul_apply,smul_eq_mul]
      rw [Measure.map_apply hZ (MeasurableSet.univ_pi hG),
        Measure.restrict_apply (hZ (MeasurableSet.univ_pi hG)),hPre,inter_comm _ A,
        hC,← mul_assoc,ENNReal.inv_mul_cancel h0 hTop,one_mul]
      simp_rw [m,Measure.map_apply (hm _) (hG _)]
      calc
        _ = ∏ i : Fin n, P (Y i ⁻¹' B i) := (Fin.prod_univ_eq_prod_range _ _).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [B,dif_pos i.isLt]
    rw [H,← smul_assoc,smul_eq_mul,ENNReal.mul_inv_cancel h0 hTop,one_smul]

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false
