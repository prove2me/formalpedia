-- Prove2me | solution 1 for GlobalTheory.T.torsion_iso_of_group_pullback_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:49.367848+00:00
-- url     : https://prove2.me/submissions/384d1d3c-9cc3-4d34-8ee3-bdacbb14178c

import Mathlib
import Definitions.hex_1d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGeneric
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGenericStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_5f.Thm_GlobalTheory_GroupBplus_Aff_exists_tors_mulEquiv_of_isGrpPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (G₀ : Over (Sp K)) [GrpObj G₀] [IsCommMonObj G₀] (F : G₀.left ⟶ G.left), IsGrpPullback G₀ G (spMap (algebraMap R K)) F → ∀ (N : ℕ) (B : Type) [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower R K B], ∃ τ : Tors G₀ N B ≃* Tors G N B, ∀ z', (τ z').1.left = z'.1.left ≫ F := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_tors_mulEquiv_of_isGrpPullback | exact GlobalTheory.GroupBplus.Aff.exists_tors_mulEquiv_of_isGrpPullback | (intros; apply GlobalTheory.GroupBplus.Aff.exists_tors_mulEquiv_of_isGrpPullback <;> assumption)
end _root_.GlobalTheory.T
