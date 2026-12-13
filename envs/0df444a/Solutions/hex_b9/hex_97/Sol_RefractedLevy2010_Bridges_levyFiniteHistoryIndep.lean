-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyFiniteHistoryIndep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:21:19.60861+00:00
-- url     : https://prove2.me/submissions/2e70fdaa-d9a5-4345-a59b-3ca9b5664f03

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ a,Measurable (X a))
    (n : ℕ) (e : Fin (n+1) → ℝ≥0) (he : Monotone e) (h0 : e 0=0)
    (t : ℝ≥0) (ht : e (Fin.last n) ≤ t) :
    Indep (⨆ i, MeasurableSpace.comap (X (e i)) inferInstance)
      (MeasurableSpace.comap (increment X (e (Fin.last n)) t) inferInstance) P := by
  classical
  let f : Fin ((n+1)+1) → ℝ≥0 := Fin.snoc e t
  have hf : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hh : (Fin.last n).succ = Fin.last (n+1) := rfl
      simpa only [f,Fin.snoc_castSucc,hh,Fin.snoc_last] using ht
    · have hh : j.castSucc.succ = j.succ.castSucc := rfl
      simpa only [f,hh,Fin.snoc_castSucc] using he (Fin.castSucc_le_succ j)
  have hStart (ω : Ω) : X 0 ω=0 := congrFun hX.start_zero ω
  let D (i : Fin (n+1)) := increment X (f i.castSucc) (f i.succ)
  let mD (i : Fin (n+1)) := MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace ℝ)
  let L : Set (Fin (n+1)) := {Fin.last n}ᶜ
  let R : Set (Fin (n+1)) := {Fin.last n}
  have hDm (i : Fin (n+1)) : mD i ≤ ‹MeasurableSpace Ω› :=
    ((hm _).sub (hm _)).comap_le
  have hInd : iIndep mD P := hX.indep_increments (n+1) f hf
  have hDis : Disjoint L R := disjoint_compl_left
  have H := indep_iSup_of_disjoint hDm hInd hDis
  have hr : (⨆ i ∈ R, mD i) =
      MeasurableSpace.comap (increment X (e (Fin.last n)) t) inferInstance := by
    have hh : (Fin.last n).succ = Fin.last (n+1) := rfl
    simp [R,mD,D,f,hh]
  rw [hr] at H
  let m := ⨆ i ∈ L, mD i
  apply indep_of_indep_of_le_left H
  refine iSup_le fun i => ?_
  have hmeas (j : Fin n) :
      Measurable[m] (increment X (e j.castSucc) (e j.succ)) := by
    have hPT : j.castSucc ∈ L := by simp [L,Fin.castSucc_ne_last]
    have H' : Measurable[m] (D j.castSucc) :=
      measurable_iff_comap_le.mpr (le_iSup₂ (f := fun i (_ : i ∈ L) => mD i) _ hPT)
    have he₁ : (Fin.castSucc j).succ = j.succ.castSucc := rfl
    simpa only [D,f,he₁,Fin.snoc_castSucc] using H'
  have hteles (j : ℕ) (hj : j ≤ n) (ω : Ω) :
      (∑ k ∈ Finset.range j,if h : k<n then
        increment X (e (Fin.castSucc ⟨k,h⟩)) (e (Fin.succ ⟨k,h⟩)) ω else 0)
        = X (e ⟨j,Nat.lt_succ_of_le hj⟩) ω := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      rw [show (⟨0,Nat.lt_succ_of_le hj⟩ : Fin (n+1)) = 0 from Fin.ext rfl,h0,hStart]
    | succ j ih =>
      have hj' : j<n := Nat.lt_of_succ_le hj
      rw [Finset.sum_range_succ,dif_pos hj',ih hj'.le]
      simp only [increment]
      change X (e ⟨j,_⟩) ω+(X (e ⟨j+1,_⟩) ω-X (e ⟨j,_⟩) ω)=X (e ⟨j+1,_⟩) ω
      ring
  apply measurable_iff_comap_le.mp
  have E : X (e i) = fun ω =>
      ∑ k ∈ Finset.range i.val,if h : k<n then
        increment X (e (Fin.castSucc ⟨k,h⟩)) (e (Fin.succ ⟨k,h⟩)) ω else 0 :=
    funext fun ω => (hteles _ (Nat.le_of_lt_succ i.isLt) ω).symm
  rw [E]
  apply Finset.measurable_sum
  intro k hk
  by_cases H' : k<n
  · simpa only [dif_pos H'] using hmeas ⟨k,H'⟩
  · simpa only [dif_neg H'] using (measurable_const : Measurable[m] (fun _ : Ω => (0:ℝ)))
