-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_le_of_forall_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:30.869265+00:00
-- url     : https://prove2.me/submissions/6adfa204-61f6-412d-b69a-060f9e4b7ae7

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R : Type*} [CommRing R]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal R) (n : ℕ)
    (h : ∀ p : Ideal R, p.IsPrime → J ≤ p → ringKrullDim (R ⧸ p) ≤ n) :
    ringKrullDim (R ⧸ J) ≤ n := by
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  set p : Ideal R := l.head.1.asIdeal with hp
  have hJp : J ≤ p := (PrimeSpectrum.mem_zeroLocus _ _).mp l.head.2
  have hl : ∀ i, (l i).1 ∈ PrimeSpectrum.zeroLocus (R := R) p := fun i ↦
    (PrimeSpectrum.mem_zeroLocus _ _).mpr
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr (Subtype.coe_le_coe.mpr (l.head_le i)))
  let l' : LTSeries (PrimeSpectrum.zeroLocus (R := R) p) :=
    { length := l.length
      toFun := fun i ↦ ⟨(l i).1, hl i⟩
      step := fun i ↦ show (l i.castSucc).1 < (l i.succ).1 from l.step i }
  calc ((l.length : ℕ∞) : WithBot ℕ∞) = l'.length := rfl
    _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (R := R) p) :=
        Order.LTSeries.length_le_krullDim l'
    _ = ringKrullDim (R ⧸ p) := (ringKrullDim_quotient p).symm
    _ ≤ n := h p l.head.1.2 hJp
end Nikodym.LowerBound
