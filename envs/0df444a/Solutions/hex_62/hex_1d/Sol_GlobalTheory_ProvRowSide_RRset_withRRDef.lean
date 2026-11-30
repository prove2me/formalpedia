-- Prove2me | solution 1 for GlobalTheory.ProvRowSide.RRset_withRRDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:54:02.696628+00:00
-- url     : https://prove2.me/submissions/40dd70ca-fc0e-4d4e-bfe0-f0c5fb5e354f

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Theorems.hex_93.hex_36.Thm_GlobalTheory_ProvRowSide_iota_withRRDef
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
open GlobalTheory GlobalTheory.ProvRowSide
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
namespace GlobalTheory.ProvRowSide
theorem _root_.solution (S : RowSide D EE) (μ : D.what₂.Tup) : (withRRDef S).RRset μ = S.RRset μ := by
  have hQ : (withRRDef S).Qsp μ = S.Qsp μ := by
    unfold RowSide.Qsp RowSide.Usp
    rw [iota_withRRDef]; rfl
  have key : ∀ (Q Q' : Submodule ℂ (S.Amb μ)) (i : Q.HasOrthogonalProjection) (i' : Q'.HasOrthogonalProjection),
      Q = Q' → @Submodule.starProjection ℂ _ _ _ _ Q i = @Submodule.starProjection ℂ _ _ _ _ Q' i' := by
    intro Q Q' i i' h; subst h; rfl
  have hL : (withRRDef S).LamSet μ = S.LamSet μ := by
    unfold RowSide.LamSet
    exact congrArg (fun f : S.Amb μ →L[ℂ] S.Amb μ =>
      (fun x => f x) '' ((S.Mtilde μ).carrier ∩ (S.V0 μ : Set (S.Amb μ)))) (key _ _ _ _ hQ)
  unfold RowSide.RRset
  rw [iota_withRRDef, hL]; rfl
end GlobalTheory.ProvRowSide
