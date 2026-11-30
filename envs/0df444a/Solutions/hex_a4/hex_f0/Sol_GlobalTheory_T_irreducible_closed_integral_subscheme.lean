-- Prove2me | solution 1 for GlobalTheory.T.irreducible_closed_integral_subscheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:25:43.714509+00:00
-- url     : https://prove2.me/submissions/a6d3ac68-efd9-4b8a-aaf0-a044e2b4b75e

import Mathlib
import Definitions.hex_61.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubscheme
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubschemeStatement
import Theorems.hex_54.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_exists_integral_closed_subscheme
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (F : Set S), IsClosed F → IsIrreducible F →
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (i : Z ⟶ S), IsClosedImmersion i ∧ Set.range i = F ∧
      ∀ (k : Type) [Field k] (x : Sp k ⟶ S), x (IsLocalRing.closedPoint k) ∈ F → ∃ x' : Sp k ⟶ Z, x' ≫ i = x := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TorusUnif.exists_integral_closed_subscheme | exact GlobalTheory.CompanionTheory.Ar.TorusUnif.exists_integral_closed_subscheme | (intros; apply GlobalTheory.CompanionTheory.Ar.TorusUnif.exists_integral_closed_subscheme <;> assumption)
end _root_.GlobalTheory.T
