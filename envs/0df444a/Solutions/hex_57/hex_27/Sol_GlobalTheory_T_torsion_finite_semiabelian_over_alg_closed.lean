-- Prove2me | solution 1 for GlobalTheory.T.torsion_finite_semiabelian_over_alg_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:57:26.380088+00:00
-- url     : https://prove2.me/submissions/2edcef68-84a9-4cf4-ba41-3baa70392880

import Mathlib
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosed
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_2f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosedStatement
import Theorems.hex_62.hex_5e.Thm_GlobalTheory_GroupBplus_Aff_TorsFin_finite_tors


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → Finite (Tors G N K) := by
  first | exact @GlobalTheory.GroupBplus.Aff.TorsFin.finite_tors | exact GlobalTheory.GroupBplus.Aff.TorsFin.finite_tors | (intros; apply GlobalTheory.GroupBplus.Aff.TorsFin.finite_tors <;> assumption)
end _root_.GlobalTheory.T
