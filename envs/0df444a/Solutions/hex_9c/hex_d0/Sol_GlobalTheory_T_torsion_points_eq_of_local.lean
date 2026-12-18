-- Prove2me | solution 1 for GlobalTheory.T.torsion_points_eq_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:54.365217+00:00
-- url     : https://prove2.me/submissions/e27ba3a1-ecc1-4b39-866b-34e3449ef64b

import Mathlib
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentation
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentationStatement
import Theorems.hex_97.hex_00.Thm_GlobalTheory_GroupBplus_Aff_tors_ext_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (B : Type) [CommRing B] [Algebra R B], ∀ z z' : Tors G N B, (∀ P : PrimeSpectrum B, ∃ f : B, f ∉ P.asIdeal ∧ torsMap (IsScalarTower.toAlgHom R B (Localization.Away f)) z = torsMap (IsScalarTower.toAlgHom R B (Localization.Away f)) z') → z = z' := by
  first | exact @GlobalTheory.GroupBplus.Aff.tors_ext_of_local | exact GlobalTheory.GroupBplus.Aff.tors_ext_of_local | (intros; apply GlobalTheory.GroupBplus.Aff.tors_ext_of_local <;> assumption)
end _root_.GlobalTheory.T
