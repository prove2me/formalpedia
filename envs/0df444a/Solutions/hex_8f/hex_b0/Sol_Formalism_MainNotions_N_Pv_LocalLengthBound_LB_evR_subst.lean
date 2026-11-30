-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:45:04.322934+00:00
-- url     : https://prove2.me/submissions/aaed45f3-0e7a-4c88-a2b8-698c68c407fc

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_XAddOneMonic
import Theorems.hex_f6.hex_e9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_coe
import Theorems.hex_a6.hex_6a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_X
import Theorems.hex_45.hex_c0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_Zs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open PowerSeries
section EvF
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ)
private theorem algHom_coe_polynomial_eq_of_X_eq {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (φ ψ : PowerSeries A →ₐ[A] B) (h : φ PowerSeries.X = ψ PowerSeries.X) (r : Polynomial A) :
    φ (r : PowerSeries A) = ψ (r : PowerSeries A) := by
  first
  | (have e := Polynomial.algHom_ext (f := φ.comp (Polynomial.coeToPowerSeries.algHom A))
        (g := ψ.comp (Polynomial.coeToPowerSeries.algHom A)) (by simpa using h)
     simpa using AlgHom.congr_fun e r)
  | (have hC : ∀ a : A, φ ((Polynomial.C a : Polynomial A) : PowerSeries A) =
          ψ ((Polynomial.C a : Polynomial A) : PowerSeries A) := by
        intro a
        have e : ((Polynomial.C a : Polynomial A) : PowerSeries A) = algebraMap A (PowerSeries A) a := by
          first
          | rw [Polynomial.coe_C, PowerSeries.algebraMap_eq]
          | simp [PowerSeries.algebraMap_eq]
        rw [e, AlgHom.commutes, AlgHom.commutes]
     refine Polynomial.induction_on r (fun a => hC a) (fun p q hp hq => ?_) (fun n a _ => ?_)
     · rw [Polynomial.coe_add, map_add, map_add, hp, hq]
     · rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_mul, map_pow,
         map_pow, h, hC])
variable (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
include hlm
variable {F : Type} [CommRing F] [Algebra O F]
end EvF
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ)
variable (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
include hlm
variable {F : Type} [CommRing F] [Algebra O F]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
theorem _root_.solution {x y : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0)
    (hy : Polynomial.aeval y (Zp (O := O) p m) = 0) (u : PowerSeries O)
    (hu : PowerSeries.constantCoeff u = 0) (huy : evR p m hlm hx u = y) (f : PowerSeries O) :
    evR p m hlm hx (PowerSeries.subst u f) = evR p m hlm hy f := by
  have hu' : PowerSeries.HasSubst u := by
    first
    | exact PowerSeries.HasSubst.of_constantCoeff_zero' hu
    | exact PowerSeries.HasSubst.of_constantCoeff_zero hu
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PowerSeries O →ₐ[O] F,
      ∀ g, evR p m hlm hx (PowerSeries.subst u g) = ψ g :=
    ⟨(evR p m hlm hx).comp (PowerSeries.substAlgHom hu'), fun g => by
      first
      | rfl
      | rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom]
      | simp [PowerSeries.coe_substAlgHom]⟩
  have hX : ψ PowerSeries.X = evR p m hlm hy PowerSeries.X := by
    rw [← hψ, PowerSeries.subst_X hu', huy, evR_X]
  have hpoly := algHom_coe_polynomial_eq_of_X_eq ψ (evR p m hlm hy) hX
  have hS : ψ (Zs p m) = 0 := by
    rw [← Zs_coe, hpoly, evR_coe, hy]
  obtain ⟨q, r, hf⟩ : ∃ (q : PowerSeries O) (r : Polynomial O),
      f = Zs p m * q + (r : PowerSeries O) :=
    ⟨_, _, (f.isWeierstrassDivision_weierstrassDiv_weierstrassMod
      (Zs_res_ne p m hlm)).eq_mul_add⟩
  rw [hψ, hf, map_add, map_add, map_mul, map_mul, hS, evR_Zs p m hlm hy, hpoly]
  simp
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
