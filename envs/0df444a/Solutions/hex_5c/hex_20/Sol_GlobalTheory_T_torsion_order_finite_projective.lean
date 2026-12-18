-- Prove2me | solution 1 for GlobalTheory.T.torsion_order_finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:26:52.966056+00:00
-- url     : https://prove2.me/submissions/6deed8fe-f8c1-4e9e-8309-d623035333f5

import Mathlib
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjective
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjectiveStatement
import Theorems.hex_5a.hex_a9.Thm_GlobalTheory_ord_finite_projective_span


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → Module.Finite R (ord G N K) ∧ Module.Projective R (ord G N K) ∧ ∀ f : Tors G N K → K, ∃ r : R, r ≠ 0 ∧ r • f ∈ ord G N K := by
  first | exact @GlobalTheory.ord_finite_projective_span | exact GlobalTheory.ord_finite_projective_span | (intros; apply GlobalTheory.ord_finite_projective_span <;> assumption)
end _root_.GlobalTheory.T
