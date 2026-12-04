-- Prove2me | solution 1 for GlobalTheory.InvRatFun.natDegree_eq_zero_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:05:12.850754+00:00
-- url     : https://prove2.me/submissions/bb57414f-efee-4f76-a71a-ab218a1961ec

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_37.hex_8b.Thm_GlobalTheory_InvRatFun_shift_apply
import Theorems.hex_76.hex_4e.Thm_GlobalTheory_InvRatFun_leadingCoeff_shift
import Theorems.hex_f5.hex_e4.Thm_P2M_GlobalTheory_InvRatFun_coeff_comp_X_add_C_sub__f8eb273a3f3a
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InvRatFun
variable {F : Type} [Field F]
variable [CharZero F]
namespace GlobalTheory.InvRatFun
theorem _root_.solution {ι : Type} (s : ι → F ≃+* F) (t : ι → F)
    (h : ¬ ∃ f : F, ∀ g, s g f - f = t g) (r : F[X]) (hr : r ≠ 0)
    (hfix : ∀ g, shift (s g) (t g) r = r) : r.natDegree = 0 := by
  by_contra hn
  obtain ⟨e, he⟩ : ∃ e, r.natDegree = e + 1 := ⟨r.natDegree - 1, by omega⟩
  set c := r.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hsc : ∀ g, s g c = c := fun g => by
    rw [hc, ← leadingCoeff_shift (s g) (t g), hfix g]
  apply h
  refine ⟨-r.coeff e / ((e + 1 : F) * c), fun g => ?_⟩
  have key : (shift (s g) (t g) r).coeff e = r.coeff e := by rw [hfix g]
  have hdeg : (r.map (s g : F →+* F)).degree ≤ (e + 1 : ℕ) := by
    rw [degree_map]; exact (degree_le_natDegree).trans (by rw [he])
  have hsub := coeff_comp_X_add_C_sub' (r.map (s g : F →+* F)) (t g) e hdeg
  rw [coeff_sub, ← shift_apply, key, coeff_map, coeff_map] at hsub
  have hlc : r.coeff (e + 1) = c := by rw [hc, leadingCoeff, he]
  rw [hlc] at hsub
  change _ - s g (r.coeff e) = t g * (e + 1) * s g c at hsub
  rw [hsc g] at hsub
  have he1 : (e + 1 : F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  rw [map_div₀, map_neg, map_mul, hsc g, map_add, map_natCast, map_one]
  field_simp
  linear_combination hsub
end GlobalTheory.InvRatFun
