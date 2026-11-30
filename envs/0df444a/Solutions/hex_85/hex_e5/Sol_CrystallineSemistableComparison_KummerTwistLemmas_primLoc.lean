-- Prove2me | solution 1 for CrystallineSemistableComparison.KummerTwistLemmas.primLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:19:00.277135+00:00
-- url     : https://prove2.me/submissions/83806e0e-e886-4dc2-96c7-93fc6930e26f

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d7.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ComapSurjOfLift
import Theorems.hex_b1.hex_84.Thm_CrystallineSemistableComparison_KummerTwistLemmas_comap_surj_of_lift
import Theorems.hex_0f.hex_4e.Thm_CrystallineSemistableComparison_KummerTwistLemmas_loc_of_etale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.KummerTwistLemmas
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.KummerTwistLemmas
theorem _root_.solution (U : Scheme.{0}) (m : ℕ) [NeZero m] (hm : IsUnit (m : Γ(U, ⊤))) :
    Loc U fun V _ => Nonempty (Prim m Γ(V, ⊤)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let c : Γ(U, ⊤) := (hm.unit⁻¹ : (Γ(U, ⊤))ˣ)
  have hc : c * (m : Γ(U, ⊤)) = 1 := hm.val_inv_mul
  obtain ⟨h, hh⟩ := cyclotomic.dvd_X_pow_sub_one m Γ(U, ⊤)
  let Pp : StandardEtalePair Γ(U, ⊤) :=
    { f := cyclotomic m Γ(U, ⊤)
      monic_f := cyclotomic.monic m Γ(U, ⊤)
      g := X
      cond := ⟨C c * X * h, C c * X * derivative h, m, by
        have hd := congrArg derivative hh
        rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul] at hd
        have hX : (X : (Γ(U, ⊤))[X]) * X ^ (m - 1) = X ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm0]
        have hC : C c * C (m : Γ(U, ⊤)) = 1 := by rw [← C_mul, hc, C_1]
        linear_combination (C c * X) * hd.symm + (X * X ^ (m - 1)) * hC + hX⟩ }
  refine loc_of_etale U Pp.Ring (comap_surj_of_lift fun K _ _ ψ => ?_) _ fun V g χ hχ => ?_
  · let _ := ψ.toAlgebra
    have hdeg : (cyclotomic m K).degree ≠ 0 := by
      rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hm0).ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    have hx1 : x ^ m = 1 := by
      obtain ⟨k, hk⟩ := cyclotomic.dvd_X_pow_sub_one m K
      have := congrArg (eval x) hk
      rw [eval_sub, eval_pow, eval_X, eval_one, eval_mul, hx.eq_zero, zero_mul, sub_eq_zero] at this
      exact this
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hm0.ne'] at hx1
      exact zero_ne_one hx1
    have hmap : Pp.HasMap x := ⟨by
        change aeval x (cyclotomic m Γ(U, ⊤)) = 0
        rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        exact hx.eq_zero, by simpa [Pp] using hx0⟩
    exact ⟨(Pp.lift x hmap).toRingHom, (Pp.lift x hmap).comp_algebraMap⟩
  · refine ⟨⟨χ Pp.X, ?_, ?_⟩⟩
    · have : IsUnit ((m : ℕ) : Γ(V, ⊤)) := by simpa using hm.map g.appTop.hom
      exact this
    · have h0 : aeval Pp.X (cyclotomic m Γ(U, ⊤)) = 0 := (StandardEtalePair.hasMap_X (P := Pp)).1
      have h2 : aeval Pp.X (cyclotomic m ℤ) = 0 := by
        rw [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap] at h0
        exact h0
      have h3 := Polynomial.aeval_algHom_apply χ.toIntAlgHom Pp.X (cyclotomic m ℤ)
      rw [h2, map_zero] at h3
      exact h3
end CrystallineSemistableComparison.KummerTwistLemmas
