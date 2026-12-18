-- Prove2me | solution 1 for GlobalTheory.T.torsion_functions_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:26.998195+00:00
-- url     : https://prove2.me/submissions/9cf602de-acc9-4d60-9d20-38ceed610b0d

import Mathlib
import Definitions.hex_c0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlue
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlueStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_8b.hex_c9.Thm_GlobalTheory_GroupBplus_Aff_Glue_exists_isNatFn_of_charts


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (Idx : Type) (q : Idx → PrimeSpectrum R) (c : ∀ i, PreChart G N (q i)), (∀ (k : Type) [Field k] [Algebra R k] (z : Tors G N k), ∃ i, Set.range z.1.left ⊆ (c i).W) → ∀ g : Tors G N K → K, (∀ i, ∃ a : (c i).C, ∀ ψ : (c i).C →ₐ[R] K, ψ a = g (torsMap ψ (c i).j)) → ∃ σ, IsNatFn G N σ ∧ ∀ x, σ K x = g x := by
  first | exact @GlobalTheory.GroupBplus.Aff.Glue.exists_isNatFn_of_charts | exact GlobalTheory.GroupBplus.Aff.Glue.exists_isNatFn_of_charts | (intros; apply GlobalTheory.GroupBplus.Aff.Glue.exists_isNatFn_of_charts <;> assumption)
end _root_.GlobalTheory.T
