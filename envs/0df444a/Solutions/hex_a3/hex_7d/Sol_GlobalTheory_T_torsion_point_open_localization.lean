-- Prove2me | solution 1 for GlobalTheory.T.torsion_point_open_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:37.915479+00:00
-- url     : https://prove2.me/submissions/54f53edf-7d14-4b3c-9a81-7ecc9f61a0ae

import Mathlib
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpen
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpenStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_89.hex_92.Thm_GlobalTheory_GroupBplus_Aff_exists_away_range_torsMap_subset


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (C D : Type) [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (ψ : C →ₐ[R] D) (j : Tors G N C) (W : G.left.Opens) (P : PrimeSpectrum D), (torsMap ψ j).1.left P ∈ W → ∃ e : C, ψ e ∉ P.asIdeal ∧ Set.range (torsMap (IsScalarTower.toAlgHom R C (Localization.Away e)) j).1.left ⊆ W := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_away_range_torsMap_subset | exact GlobalTheory.GroupBplus.Aff.exists_away_range_torsMap_subset | (intros; apply GlobalTheory.GroupBplus.Aff.exists_away_range_torsMap_subset <;> assumption)
end _root_.GlobalTheory.T
