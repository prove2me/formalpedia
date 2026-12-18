-- Prove2me | solution 1 for GlobalTheory.T.torsion_point_generic_fibre_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:38.960491+00:00
-- url     : https://prove2.me/submissions/4dbf89e2-5e6c-4f53-9160-e9a4288cc548

import Mathlib
import Definitions.hex_ff.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLocalCovering
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLocalCoveringStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_00.Thm_GlobalTheory_GroupBplus_Aff_tors_point_range_fld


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (B : Type) [CommRing B] [Algebra R B] (z : Tors G N B) (P : PrimeSpectrum B), z.1.left P ∈ Set.range (torsMap (IsScalarTower.toAlgHom R B (FractionRing (B ⧸ P.asIdeal))) z).1.left := by
  first | exact @GlobalTheory.GroupBplus.Aff.tors_point_range_fld | exact GlobalTheory.GroupBplus.Aff.tors_point_range_fld | (intros; apply GlobalTheory.GroupBplus.Aff.tors_point_range_fld <;> assumption)
end _root_.GlobalTheory.T
