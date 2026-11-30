-- Prove2me | solution 1 for Kyprianou.Ch06.openRegularAlmostSure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:19.496192+00:00
-- url     : https://prove2.me/submissions/ae7ec380-cad9-405c-b252-ffdf4487f44e

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_01.hex_64.Thm_Kyprianou_Ch03_supInfDyadicRightApproximantsV1
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Open regularity yields almost-sure arbitrarily early positive values.
The event is measurable modulo the conull right-continuity gate. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hZero : ∀ᵐ w ∂P, X 0 w=0)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hReg : IsRegularFor P X 0 (Ioi 0)) :
    ∀ᵐ w ∂P, ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ 0<X t w := by
  let d (n : Nat) : NNReal := 1/((n:NNReal)+1)
  let t (n m : Nat) (i : Fin (2^m+1)) : NNReal := (i.val:NNReal)*(d n/((2^m:Nat):NNReal))
  let A : Set Omega := ⋂ n : Nat, ⋃ m : Nat, ⋃ i : Fin (2^m+1), {w | 0<X (t n m i) w}
  have hA : MeasurableSet A := MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hX _)
  let R : Set Omega := {w | firstEntranceTime X 0 (Ioi 0) w=0}
  have hEq : R =ᵐ[P] A := by
    filter_upwards [hZero,hRC] with w hw0 hw
    apply propext
    change firstEntranceTime X 0 (Ioi 0) w=0 ↔ w∈A
    rw [(entranceZeroAndPositivePersistence P X (Ioi 0)).1 w]
    simp only [A,mem_iInter,mem_iUnion,mem_setOf_eq,mem_Ioi]
    constructor
    · intro h n
      obtain ⟨s,hs,hsd,hpos⟩ := h (d n) (by dsimp [d]; positivity)
      obtain ⟨u,hu,hlim⟩ := Kyprianou.Ch03.supInfDyadicRightApproximantsV1 s (d n) (by dsimp [d]; positivity) hsd.le
      have hlim' : Tendsto u atTop (𝓝[Ici s] s) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun m => (hu m).1⟩
      have hev : ∀ᶠ m in atTop, 0<X (u m) w := (hw s).tendsto.comp hlim' (Ioi_mem_nhds hpos)
      obtain ⟨m,hm⟩ := hev.exists
      obtain ⟨i,hi⟩ := (hu m).2
      exact ⟨m,i,by simpa only [t,← hi] using hm⟩
    · intro h e he
      obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
      have hd : d n<e := by
        dsimp [d]
        apply (div_lt_iff₀ (by positivity)).mpr
        have hn' := (div_lt_iff₀ he).mp hn
        nlinarith
      obtain ⟨m,i,hi⟩ := h n
      have ht : t n m i≤d n := by
        dsimp [t]
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        rw [mul_comm (d n)]
        apply mul_le_mul_of_nonneg_right _ (zero_le)
        exact_mod_cast (show i.val≤2^m by omega)
      have ht0 : 0<t n m i := by
        by_contra! hn
        have heq : t n m i=0 := le_antisymm hn (zero_le)
        rw [heq,hw0] at hi
        exact (lt_irrefl _ hi)
      exact ⟨t n m i,ht0,ht.trans_lt hd,hi⟩
  have hMass : P A=1 := (measure_congr hEq).symm.trans hReg
  have hAE : ∀ᵐ w ∂P, w∈A := by
    apply (ae_iff_measure_eq (p := fun w => w∈A) hA.nullMeasurableSet).mpr
    change P A=P univ
    rw [hMass,measure_univ]
  filter_upwards [hAE,hEq] with w hw he
  exact ((entranceZeroAndPositivePersistence P X (Ioi 0)).1 w).mp (show firstEntranceTime X 0 (Ioi 0) w=0 from he.mpr hw)
