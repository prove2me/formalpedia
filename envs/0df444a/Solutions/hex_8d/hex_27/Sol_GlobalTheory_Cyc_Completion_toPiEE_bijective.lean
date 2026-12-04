-- Prove2me | solution 1 for GlobalTheory.Cyc.Completion.toPiEE_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:54.910464+00:00
-- url     : https://prove2.me/submissions/8041cbf3-787c-4d98-8b47-4ee32dcebea7

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
open GlobalTheory.Cyc.Completion
open Series
variable (n : ℕ)
variable {l O n}
variable (l O n)
omit [Algebra ℤ_[l] O]
namespace GlobalTheory.Cyc.Completion
theorem _root_.solution [NeZero n] : Function.Bijective (toPiEE l O n) := by
  have e : ∀ a, toPiEE l O n (toEE l O n a) = algebraMap (LetA O n) (Fon.EE l O n) a := liftEE_toEE _ _
  have hu : ∀ m : ℕ, IsUnit (toEE l O n (letπ ^ m)) := fun m => by
    rw [map_pow]; exact (isUnit_toEE_π l O n).pow m
  have hI : (Ideal.span {(l : EE l O n)}).map (toPiEE l O n) = Ideal.span {(l : Fon.EE l O n)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine Fon.eq_zero_of_l_pow_dvd (l := l) _ fun k => ?_
    obtain ⟨a, m, z, hz⟩ := EE_dense x k
    have h1 := congrArg (toPiEE l O n) hz
    rw [map_sub, map_mul, hx, zero_mul, e, map_mul, map_pow, map_natCast] at h1
    obtain ⟨b, rfl⟩ := Fon.EE_sat l O n a k
      (Ideal.mem_span_singleton.2 ⟨-toPiEE l O n z, by linear_combination -h1⟩)
    rw [← (hu m).dvd_mul_right]
    rw [map_mul, map_pow (toEE l O n) (l : LetA O n), map_natCast] at hz
    exact ⟨z + toEE l O n b, by linear_combination hz⟩
  · haveI : IsHausdorff ((Ideal.span {(l : EE l O n)}).map (toPiEE l O n)) (Fon.EE l O n) := by
      rw [hI]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span {(l : EE l O n)}) _ fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, m, h⟩ := Fon.EE_dense l O n y 1
    obtain ⟨w, hw⟩ := (hu m).exists_right_inv
    have hw' := congrArg (toPiEE l O n) hw
    rw [map_mul, e, map_one] at hw'
    refine ⟨toEE l O n a * w, ?_⟩
    rw [RingHom.comp_apply, eq_comm, Ideal.Quotient.eq, hI, map_mul, e]
    rw [pow_one] at h
    convert Ideal.mul_mem_right (toPiEE l O n w) _ h using 1
    linear_combination (-y) * hw'
end GlobalTheory.Cyc.Completion
