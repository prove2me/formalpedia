-- Prove2me | solution 1 for Kyprianou.Ch06.firstLadderSurvivalMaximumZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:05:45.371136+00:00
-- url     : https://prove2.me/submissions/cd423af2-e9f0-4dc4-8262-7d266c5a8b31

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- No first strict ladder epoch by the geometric time is equivalent to
the first maximum being at zero, with a.s. zero initial position. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (N : Omega → WithTop Nat) (hN : Measurable N)
    (hdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (K : Omega → Nat) (hK : ∀ w, K w = sInf {j : Nat | j ≤ Gamma w ∧
      S j w = sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})})
    (hHit : 0 < P {w | N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w})
    (hG0 : 0 < P {w | Gamma w=0}) :
    let rho := P {w | (Gamma w : WithTop Nat) < N w}
    rho = P {w | K w=0} ∧ 0 < rho ∧ rho < 1 ∧
      P {w | N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w} = 1-rho := by
  dsimp only
  let A : Set Omega := {w | (Gamma w : WithTop Nat) < N w}
  let B : Set Omega := {w | N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w}
  have hA : MeasurableSet A :=
    measurableSet_lt ((measurable_of_countable (fun n : Nat => (n : WithTop Nat))).comp hGamma) hN
  have hAB : B=Aᶜ := by
    ext w
    change (N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w) ↔ ¬ (Gamma w : WithTop Nat) < N w
    cases h : N w with
    | top => simp [h]
    | coe n =>
      change ((n : WithTop Nat) ≠ ⊤ ∧ n ≤ Gamma w) ↔ ¬ (Gamma w : WithTop Nat) < (n : WithTop Nat)
      rw [show (Gamma w : WithTop Nat) < (n : WithTop Nat) ↔ Gamma w < n from WithTop.coe_lt_coe]
      rw [not_lt]; exact ⟨And.right,fun h => ⟨WithTop.coe_ne_top,h⟩⟩
  have hcrit (w : Omega) (k : Nat) :
      (k : WithTop Nat) < N w ↔ ∀ j : Nat, 0<j → j≤k → S j w≤0 := by
    rw [hdef w]
    exact (Kyprianou.Ch06.firstStrictLadderEpochCriterion (fun n => S n w)).2 k
  have he : A =ᵐ[P] ({w | K w=0} : Set Omega) := by
    filter_upwards [hZero] with w hw
    apply propext
    change (Gamma w : WithTop Nat) < N w ↔ K w=0
    rw [hcrit,hK]
    let R : Set Nat := {j | j≤Gamma w}
    let H := sSup ((fun i => S i w) '' R)
    let I : Set Nat := {j | j≤Gamma w ∧ S j w=H}
    have hR : R.Finite := Set.finite_le_nat _
    have hRne : R.Nonempty := ⟨0,Nat.zero_le _⟩
    have hf := hR.image (fun j => S j w)
    have hH := (hRne.image (fun j => S j w)).csSup_mem hf
    have hI : I.Nonempty := by obtain ⟨j,hj,hj'⟩ := hH; exact ⟨j,hj,hj'⟩
    have hmax (j : Nat) (hj : j≤Gamma w) : S j w≤H := le_csSup hf.bddAbove ⟨j,hj,rfl⟩
    change (∀ j : Nat, 0<j → j≤Gamma w → S j w≤0) ↔ sInf I=0
    constructor
    · intro h
      have hH0 : H=0 := by
        apply le_antisymm
        · apply csSup_le (hRne.image _)
          rintro _ ⟨j,hj,rfl⟩
          by_cases hz : j=0
          · simp [hz,hw]
          · exact h j (Nat.pos_of_ne_zero hz) hj
        · simpa [hw] using hmax 0 (Nat.zero_le _)
      have h0 : 0∈I := ⟨Nat.zero_le _,hw.trans hH0.symm⟩
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
    · intro hk j hj hjg
      have hm := Nat.sInf_mem hI
      rw [hk] at hm
      have hH0 : H=0 := hm.2.symm.trans hw
      simpa [hH0] using hmax j hjg
  have hpos : 0<P A := hG0.trans_le (measure_mono fun w hw => by
    change (Gamma w : WithTop Nat) < N w
    apply (hcrit w _).mpr
    intro j hj hjg
    have hg : Gamma w=0 := hw
    omega)
  have hmass : P B=1-P A := by rw [hAB,measure_compl hA (measure_ne_top _ _)]; simp
  have hlt : P A<1 := by
    by_contra! h
    have he' : P B=0 := by rw [hmass,tsub_eq_zero_of_le h]
    exact (ne_of_gt hHit) he'
  exact ⟨measure_congr he,hpos,hlt,hmass⟩
