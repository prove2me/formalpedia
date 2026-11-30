-- Prove2me | solution 1 for Nikodym.LowerBound.scaleQuotEquiv_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:33:09.235371+00:00
-- url     : https://prove2.me/submissions/c5d9c5c8-6757-4a0a-9fed-003404760483

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Theorems.hex_a4.hex_e9.Thm_Nikodym_LowerBound_scaleQuotEquiv_mk
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
namespace Nikodym.LowerBound
theorem _root_.solution (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) (u : Kˣ)
    (a : MvPolynomial (Fin s) K) :
    scaleQuotEquiv hJh u (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) a) =
      algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (scaleEquiv u a) := by
  rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have key : (scaleQuotEquiv hJh u).toAlgHom.comp
        (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).comp (scaleEquiv u).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, aeval_X, scaleEquiv_X, map_mul,
      scaleQuotEquiv_mk, scaleEquiv_apply_isHomogeneous u (hy i), pow_one, aeval_C,
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  exact AlgHom.congr_fun key a
end Nikodym.LowerBound
