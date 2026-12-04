-- Prove2me | solution 1 for GlobalTheory.Prism.isUnit_inclW_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:02.289728+00:00
-- url     : https://prove2.me/submissions/bbe9532a-fe68-4036-98e3-6c4a98a0cc8d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.Prism
theorem _root_.solution {d : Ainf l} (hd : Ideal.span {d} = RingHom.ker (Per.θ l)) :
    IsUnit (inclW l d) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun h => ?_
  have h0 : d ∈ RingHom.ker (WittVector.constantCoeff (p := l) (R := OCb l)) :=
    IsFractionRing.injective (OCb l) (Cb l) (h.trans (map_zero _).symm)
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at h0
  obtain ⟨a, ha⟩ := h0
  have h1 : Per.θ l d = 0 := by
    rw [← RingHom.mem_ker, ← hd]; exact Ideal.mem_span_singleton_self d
  have h2 : a ∈ Ideal.span {d} := by
    rw [ha, map_mul, map_natCast] at h1
    rw [hd]
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hl.out.ne_zero)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h2
  have h3 : (1 - (l : Ainf l) * b) * d = 0 := by linear_combination ha - (l : Ainf l) * hb
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have := congrArg (WittVector.constantCoeff (p := l) (R := OCb l)) h4
    rw [map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_zero, map_one, map_zero] at this
    exact one_ne_zero this
  · obtain ⟨ξ, h5, h6, -⟩ := exists_generator l
    apply h6
    have h7 := Ideal.mem_span_singleton_self ξ
    rwa [← h5, ← hd, h4, Ideal.span_singleton_zero, Ideal.mem_bot] at h7
end GlobalTheory.Prism
