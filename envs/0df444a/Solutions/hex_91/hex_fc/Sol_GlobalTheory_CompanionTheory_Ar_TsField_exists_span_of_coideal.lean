-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.exists_span_of_coideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:37.83602+00:00
-- url     : https://prove2.me/submissions/b58bf9f8-ed6b-4636-a2cc-05d5fa6618d5

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_f3.hex_2a.Thm_GlobalTheory_CompanionTheory_CommAlg_ker_eq_span_single_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
open AddMonoidAlgebra
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution (k X : Type) [Field k] [AddCommGroup X] (J : Ideal (AddMonoidAlgebra k X))
    (h1 : ∀ f ∈ J, Coalgebra.counit (R := k) f = 0)
    (h2 : ∀ f ∈ J, TensorProduct.map (J.restrictScalars k).mkQ (J.restrictScalars k).mkQ
      (Coalgebra.comul (R := k) f) = 0) :
    ∃ Y : AddSubgroup X, J = Ideal.span {f | ∃ y ∈ Y, f = AddMonoidAlgebra.single y (1 : k) - 1} := by
  haveI : (J.restrictScalars k).IsCoideal := ⟨fun x hx => h1 x hx, fun x hx => h2 x hx⟩
  haveI : Nontrivial (AddMonoidAlgebra k X ⧸ J) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have := h1 1 (h ▸ Submodule.mem_top)
    simp at this
  obtain ⟨Y, hY⟩ := GlobalTheory.CompanionTheory.CommAlg.ker_eq_span_single_sub_one k X (AddMonoidAlgebra k X ⧸ J)
    (Bialgebra.Quotient.mkBialgHom (R := k) J) Ideal.Quotient.mk_surjective
  refine ⟨Y, ?_⟩
  rw [← hY]
  exact (Ideal.mk_ker).symm
end GlobalTheory.CompanionTheory.Ar.TsField
