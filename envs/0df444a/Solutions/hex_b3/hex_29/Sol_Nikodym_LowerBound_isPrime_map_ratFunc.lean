-- Prove2me | solution 1 for Nikodym.LowerBound.isPrime_map_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:21.672297+00:00
-- url     : https://prove2.me/submissions/fb3ee59a-0dcc-412f-85b8-7de9146eb51a

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
open Polynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) [hI : I.IsPrime] :
    (I.map (MvPolynomial.map (algebraMap K (RatFunc K)))).IsPrime := by
  -- the identification `MvPolynomial (Fin d) K[X] ≃ (MvPolynomial (Fin d) K)[X]`
  let e : MvPolynomial (Fin d) K[X] ≃+* Polynomial (MvPolynomial (Fin d) K) :=
    ((MvPolynomial.optionEquivRight K (Fin d)).symm.trans
      (MvPolynomial.optionEquivLeft K (Fin d))).toRingEquiv
  have he : ∀ f : MvPolynomial (Fin d) K,
      e (MvPolynomial.map (Polynomial.C : K →+* K[X]) f) = Polynomial.C f := by
    intro f
    have h : (e : MvPolynomial (Fin d) K[X] →+* Polynomial (MvPolynomial (Fin d) K)).comp
        (MvPolynomial.map (Polynomial.C : K →+* K[X])) =
          (Polynomial.C : MvPolynomial (Fin d) K →+* Polynomial (MvPolynomial (Fin d) K)) := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
      · simp only [RingHom.comp_apply, MvPolynomial.map_C, RingEquiv.coe_toRingHom, e,
          AlgEquiv.coe_ringEquiv, AlgEquiv.trans_apply,
          ← MvPolynomial.optionEquivRight_C, AlgEquiv.symm_apply_apply,
          MvPolynomial.optionEquivLeft_C]
      · simp only [RingHom.comp_apply, MvPolynomial.map_X, RingEquiv.coe_toRingHom, e,
          AlgEquiv.coe_ringEquiv, AlgEquiv.trans_apply,
          ← MvPolynomial.optionEquivRight_X_some, AlgEquiv.symm_apply_apply,
          MvPolynomial.optionEquivLeft_X_some]
    exact congrArg (fun φ ↦ φ f) h
  have heC : ∀ c : K[X], e (MvPolynomial.C c) = c.map MvPolynomial.C := by
    intro c
    have h : (e : MvPolynomial (Fin d) K[X] →+* Polynomial (MvPolynomial (Fin d) K)).comp
        (MvPolynomial.C : K[X] →+* MvPolynomial (Fin d) K[X]) =
          Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial (Fin d) K) := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          RingEquiv.coe_toRingHom, e, AlgEquiv.coe_ringEquiv,
          AlgEquiv.trans_apply, ← MvPolynomial.optionEquivRight_C, AlgEquiv.symm_apply_apply,
          MvPolynomial.optionEquivLeft_C]
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
          RingEquiv.coe_toRingHom, e, AlgEquiv.coe_ringEquiv,
          AlgEquiv.trans_apply, ← MvPolynomial.optionEquivRight_X_none, AlgEquiv.symm_apply_apply,
          MvPolynomial.optionEquivLeft_X_none]
    exact congrArg (fun φ ↦ φ c) h
  -- the extension of `I` to `K[X]` is prime
  set J : Ideal (MvPolynomial (Fin d) K[X]) :=
    I.map (MvPolynomial.map (Polynomial.C : K →+* K[X])) with hJdef
  have hJ : J = (I.map (Polynomial.C : MvPolynomial (Fin d) K →+* _)).comap e := by
    rw [← Ideal.map_symm, ← Ideal.map_coe e.symm, Ideal.map_map, hJdef]
    congr 1
    refine RingHom.ext fun f ↦ ?_
    rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, eq_comm, RingEquiv.symm_apply_eq, he]
  haveI : (I.map (Polynomial.C : MvPolynomial (Fin d) K →+* _)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have hJprime : J.IsPrime := hJ ▸ Ideal.comap_isPrime e _
  -- nonzero constants of `K[X]` avoid `J`
  have hdisj : Disjoint ((((nonZeroDivisors K[X]).map
      (MvPolynomial.C : K[X] →+* MvPolynomial (Fin d) K[X])) : Submonoid _) : Set _)
      (J : Set (MvPolynomial (Fin d) K[X])) := by
    rw [Set.disjoint_left]
    rintro x ⟨c, hc, rfl⟩ hx
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    rw [SetLike.mem_coe, hJ, Ideal.mem_comap, heC, Ideal.mem_map_C_iff] at hx
    have hlc := hx c.natDegree
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hlc
    apply hI.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial (Fin d) K) =
        MvPolynomial.C (c.leadingCoeff⁻¹) * MvPolynomial.C c.leadingCoeff := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hc0),
        MvPolynomial.C_1]
    rw [h1]
    exact I.mul_mem_left _ hlc
  -- localize
  have h := IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors K[X]).map (MvPolynomial.C : K[X] →+* MvPolynomial (Fin d) K[X]))
    (MvPolynomial (Fin d) (RatFunc K)) J hJprime hdisj
  have hcomp : (MvPolynomial.map (algebraMap K[X] (RatFunc K))).comp
      (MvPolynomial.map (Polynomial.C : K →+* K[X])) =
        (MvPolynomial.map (algebraMap K (RatFunc K)) :
          MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K)) := by
    refine RingHom.ext fun f ↦ ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, IsScalarTower.algebraMap_eq K K[X] (RatFunc K),
      Polynomial.algebraMap_eq]
  rwa [MvPolynomial.algebraMap_def, hJdef, Ideal.map_map, hcomp] at h
end Nikodym.LowerBound
