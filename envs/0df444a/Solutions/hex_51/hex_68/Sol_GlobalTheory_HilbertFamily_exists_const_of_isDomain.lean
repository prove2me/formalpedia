-- Prove2me | solution 1 for GlobalTheory.HilbertFamily.exists_const_of_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:36:16.086992+00:00
-- url     : https://prove2.me/submissions/59036ed0-266e-430a-9e22-0dbb49985609

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
import Theorems.hex_e5.hex_24.Thm_GlobalTheory_HilbertFamily_finrank_tensor_eq_of_retract
import Theorems.hex_fb.hex_97.Thm_GlobalTheory_HilbertFamily_exists_retract
import Theorems.hex_eb.hex_7f.Thm_GlobalTheory_HilbertFamily_dimDeg_add_finrank
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial
namespace GlobalTheory.HilbertFamily
theorem _root_.solution {A σ : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Finite σ] (I : Ideal (MvPolynomial σ A))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) :
    ∃ a : A, a ≠ 0 ∧ ∃ φ : ℕ → ℕ, ∀ (K : Type) [Field K] (x : A →+* K), x a ≠ 0 →
      ZM.dimDeg (I.map (map x)) = φ := by
  obtain ⟨a, ha0, ha⟩ := _root_.P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555.{0} A (MvPolynomial σ A)
    (MvPolynomial σ A ⧸ I)
  refine ⟨a, ha0, ZM.dimDeg (I.map (map (algebraMap A (FractionRing A)))), fun K _ x hx => ?_⟩
  letI : Algebra A K := x.toAlgebra
  funext e
  obtain ⟨r, hr⟩ := exists_retract I hI e
  have h1 := finrank_tensor_eq_of_retract _ r hr a ha K hx
  have h2 := dimDeg_add_finrank I hI e K
  have h3 := dimDeg_add_finrank I hI e (FractionRing A)
  change ZM.dimDeg (I.map (map (algebraMap A K))) e = _
  omega
end GlobalTheory.HilbertFamily
