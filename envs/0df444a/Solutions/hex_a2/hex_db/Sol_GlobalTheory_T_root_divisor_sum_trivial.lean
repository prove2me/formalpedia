-- Prove2me | solution 1 for GlobalTheory.T.root_divisor_sum_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:49.342456+00:00
-- url     : https://prove2.me/submissions/7a01f53f-1dad-4ffc-b5ef-8954e6c6f071

import Mathlib
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivial
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_74.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivialStatement
import Theorems.hex_c5.hex_c4.Thm_GlobalTheory_ShFam_toPic_sum_divOf_rootExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (τ : D.what₂.Tau), toPic (∑ i : Fin N, divOf (Φ.C k) (rootExp S (τ, i))) = 0 := by
  first | exact @GlobalTheory.ShFam.toPic_sum_divOf_rootExp | exact GlobalTheory.ShFam.toPic_sum_divOf_rootExp | (intros; apply GlobalTheory.ShFam.toPic_sum_divOf_rootExp <;> assumption)
end _root_.GlobalTheory.T
