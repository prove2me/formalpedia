-- Prove2me | solution 1 for GlobalTheory.GenericEq.exists_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:19.998723+00:00
-- url     : https://prove2.me/submissions/63ff40ad-9d04-454e-92a1-18956d767119

import Mathlib
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenDisjointImageOfIsConstructible
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Theorems.hex_35.hex_62.Thm_GlobalTheory_GenericIso_bijective_residueField
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_exists_pow_smul_ker_eq_zero_of_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericEq
open GenericIso
namespace GlobalTheory.GenericEq
theorem _root_.solution {R A : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (y : A) (H : ∀ x ∈ D, ∃ (K : Type) (_ : Field K) (_ : Algebra R K),
      x.asIdeal = RingHom.ker (algebraMap R K) ∧ (1 : K) ⊗ₜ[R] y = 0) :
    ∃ a : R, a ≠ 0 ∧ algebraMap R A a * y = 0 := by
  let F := Ideal.Quotient.mkₐ R (Ideal.span {y})
  have hF : Function.Surjective F := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨a, ha0, ha⟩ := exists_pow_smul_ker_eq_zero_of_dense F hD fun x hx => by
    obtain ⟨K, _, _, hK, hy⟩ := H x hx
    refine (bijective_residueField F K x hK ⟨?_,
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hF⟩).1
    rw [RingHom.injective_iff_ker_eq_bot, Algebra.TensorProduct.lTensor_ker F hF,
      show RingHom.ker F = Ideal.span {y} from Ideal.mk_ker,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot]
    exact hy
  obtain ⟨n, hn⟩ := ha y (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self y))
  exact ⟨a ^ n, pow_ne_zero _ ha0, by rw [← Algebra.smul_def]; exact hn⟩
end GlobalTheory.GenericEq
