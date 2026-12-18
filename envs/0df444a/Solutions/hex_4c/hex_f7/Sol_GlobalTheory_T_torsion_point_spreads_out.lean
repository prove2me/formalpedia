-- Prove2me | solution 1 for GlobalTheory.T.torsion_point_spreads_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:59:12.215313+00:00
-- url     : https://prove2.me/submissions/b851b208-9e7a-422c-8b8a-6689b1493dcd

import Mathlib
import Definitions.hex_87.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOut
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_09.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOutStatement
import Theorems.hex_2f.hex_99.Thm_GlobalTheory_GroupBplus_Aff_exists_tors_lift_away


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (k : Type) [Field k] [Algebra R k] (z : Tors G N k), ∃ (r : R) (ψ : Localization.Away r →ₐ[R] k) (z' : Tors G N (Localization.Away r)), torsMap ψ z' = z := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_tors_lift_away | exact GlobalTheory.GroupBplus.Aff.exists_tors_lift_away | (intros; apply GlobalTheory.GroupBplus.Aff.exists_tors_lift_away <;> assumption)
end _root_.GlobalTheory.T
