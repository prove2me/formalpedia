-- Prove2me | solution 1 for UpperTheory.totalHomComplex_isKInjective_of_bounded_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:31.41654+00:00
-- url     : https://prove2.me/submissions/e4b1c702-a9f6-423f-b92d-1129343d6ab8

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_9b.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomComplexIsKInjectiveOfBoundedInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
namespace UpperTheory
theorem _root_.solution :
    ∀ (q : ℕ) {B : Scheme.{0}} (C : B.Etale ⥤ Cx (ZMod q)) (I : Cx (ZMod q)) (h : ∀ n, Presheaf.IsSheaf (EtTop B) (TP C I n)), (∀ n, Injective (⟨TP C I n, h n⟩ : SShv B q)) → (∀ (U : B.Etale) (n : ℤ), 0 < n → IsZero ((C.obj U).X n)) → (∀ n : ℤ, n < 0 → IsZero (I.X n)) → (TC C I h).IsKInjective := by
  intro q B C I h hinj hC hI
  have hcoch : ∀ (U : B.Etale) (n : ℤ), n < 0 → ∀ α : Cochain (C.obj U) I n, α = 0 := by
    intro U n hn α
    refine Cochain.ext _ _ fun p r hpr => ?_
    rcases lt_or_ge 0 p with hp | hp
    · exact (hC U p hp).eq_of_src _ _
    · exact (hI r (by omega)).eq_of_tgt _ _
  haveI : (TC C I h).IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun α => ?_)))
    exact (hcoch U.unop n hn α).trans (hcoch U.unop n hn _).symm
  haveI : ∀ n, Injective ((TC C I h).X n) := hinj
  exact CochainComplex.isKInjective_of_injective _ 0
end UpperTheory
