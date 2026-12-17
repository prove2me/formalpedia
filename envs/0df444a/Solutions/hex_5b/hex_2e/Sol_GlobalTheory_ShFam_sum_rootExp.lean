-- Prove2me | solution 1 for GlobalTheory.ShFam.sum_rootExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:43:52.326756+00:00
-- url     : https://prove2.me/submissions/6c01918c-dcd0-4e75-b004-35f3c118f171

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivial
import Theorems.hex_54.hex_e9.Thm_GlobalTheory_ShFam_Pad_expo_finsetSum
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
namespace GlobalTheory.ShFam
theorem _root_.solution (τ : D.what₂.Tau) :
    ∑ i : Fin N, rootExp S (τ, i) = expo S.Dw (detSym S.Dw (fun _ => false) none (DV.tauEmb D τ)) := by
  rw [detSym, expo_finsetSum, S.rank_eq, Finset.sum_range]
  rfl
end GlobalTheory.ShFam
