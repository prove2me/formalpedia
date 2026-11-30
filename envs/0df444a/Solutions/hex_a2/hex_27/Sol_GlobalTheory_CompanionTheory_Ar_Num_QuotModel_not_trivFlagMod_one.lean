-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.not_trivFlagMod_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:19.450025+00:00
-- url     : https://prove2.me/submissions/31f9b4ea-b834-43b7-a486-664ad75e7bb7

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mseg_pt
import Theorems.hex_b9.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chartMon_pt
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_exists_poly_zero
import Theorems.hex_ba.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_exists_poly_one
import Theorems.hex_ed.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_dvd_of_overlap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {ϖ : o} (hϖ : ¬ IsUnit ϖ) {t : Ω} (ht0 : t ≠ 0)
    (ht : Function.Injective (aeval (R := o) t)) (ht' : Function.Injective (aeval (R := o) t⁻¹))
    {N : ℕ} (b : Fin (N + 1) → Unit → ℤ) (hb : b 0 () = 1) :
    ¬ TrivFlagMod o ϖ (pt t) (N + 1) b := by
  rintro ⟨g, h1, h2⟩
  have n0 : mseg (pt t) (fun _ => 0) ≠ 0 := by simp [mseg_pt]
  have n1 : mseg (pt t) (fun _ => 1) ≠ 0 := by simp [mseg_pt, ht0]
  obtain ⟨m, U, Z, -, hZ, hU, hd, -, he⟩ := h2 _ _ n1 n0
  obtain ⟨hg1, h, hh, r, hr, hdet⟩ := h1 _ n1
  have col : ∀ i, ∃ W : o[X], g (fun _ => 1) i 0 = algebraMap o Ω ϖ * aeval t⁻¹ W := by
    intro i
    obtain ⟨G, hG⟩ := exists_poly_one ht0 (hg1 i 0)
    obtain ⟨D, hD⟩ := exists_poly_zero ((h1 _ n0).1 i 0)
    obtain ⟨Z', hZ'⟩ := exists_poly_zero (hZ i 0)
    have e := congrFun (congrFun he i) 0
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
      Finset.sum_eq_single 0 (fun j _ hj => by rw [hU j 0 (Fin.pos_iff_ne_zero.2 hj), mul_zero])
        (by simp), hd 0, ← hG, ← hD, ← hZ'] at e
    obtain ⟨W, hW⟩ := dvd_of_overlap ht0 ht ϖ G D Z' m
      (by simpa [mseg_pt, chartMon_pt, hb] using e)
    exact ⟨W, by rw [← hG, hW]; simp⟩
  choose W hW using col
  choose P hP using fun i j => exists_poly_one ht0 (hg1 i j)
  obtain ⟨H, hH⟩ := exists_poly_one ht0 hh
  obtain ⟨R, hR⟩ := exists_poly_one ht0 hr
  have hPW : ∀ i, P i 0 = C ϖ * W i := fun i => ht' (by rw [hP, hW]; simp)
  have hdP : (Matrix.of P).det * H = 1 + C ϖ * R := by
    apply ht'
    have : g (fun _ => 1) = (aeval t⁻¹).mapMatrix (Matrix.of P) := by
      ext i j; simp [hP]
    rw [map_mul, AlgHom.map_det, ← this, hH, hdet]
    simp [hR]
  have hdiv : C ϖ ∣ (Matrix.of P).det := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.dvd_sum fun i _ => ?_
    rw [Matrix.of_apply, hPW]
    exact ((dvd_mul_right _ _).mul_left _).mul_right _
  have h1' : C ϖ ∣ (1 : o[X]) := by
    have := hdiv.mul_right H
    rw [hdP] at this
    exact (dvd_add_left (dvd_mul_right _ _)).1 this
  exact hϖ (isUnit_C.1 (isUnit_of_dvd_one h1'))
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
