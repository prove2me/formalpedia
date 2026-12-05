-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.segDeg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:39.357272+00:00
-- url     : https://prove2.me/submissions/f5ccbcf3-12c0-4925-8090-78883f3cefdb

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_44.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfieldStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_f1.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericCharZeroStatement
import Definitions.hex_c4.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EmbedsGenericOfCharZeroStatement
import Definitions.hex_71.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoordsStatement
import Definitions.hex_3e.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsReindexedStatement
import Definitions.hex_ab.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsForComponentStatement
import Definitions.hex_ec.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsWithConstantsMapStatement
import Definitions.hex_e9.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReferenceGeometrySameGeneric
import Theorems.hex_16.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_segChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {y : (Σ k, J k) → Ω}
theorem solution {F : Type} [AddCommGroup F] [Module Ω F] {L : Lat ξ F} {a : K → ℤ} {e₀ : F}
    (h : L.IsDegOn Set.univ y a e₀) : L.IsDegOn Set.univ (segY y) (Sum.elim a 0) e₀ := by
  refine ⟨h.1, fun p _ c' hc => ?_⟩
  have h1 := h.2 p trivial (fun k => c' (Sum.inl k)) (segChart hc)
  have e : (∏ k, segY y ⟨k, c' k⟩ ^ (Sum.elim a 0 : K ⊕ Unit → ℤ) k) =
      ∏ k, y ⟨k, c' (Sum.inl k)⟩ ^ a k := by
    rw [Fintype.prod_sum_type]
    simp [segY]
  rw [e]
  exact h1
