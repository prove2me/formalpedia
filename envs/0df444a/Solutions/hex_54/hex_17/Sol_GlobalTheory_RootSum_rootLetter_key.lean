-- Prove2me | solution 1 for GlobalTheory.RootSum.rootLetter_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:48.050765+00:00
-- url     : https://prove2.me/submissions/a835d2f1-7638-40bf-b316-cc14df2323bf

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation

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
noncomputable section
open GlobalTheory GlobalTheory.RootSum
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
namespace GlobalTheory.RootSum
theorem _root_.solution (x : DV.Rt D.what₂.Tau N) :
    ((rootLetter S x).1, ((rootLetter S x).2 : ℕ)) =
      if (x.2 : ℕ) < S.Dw.p then (DV.tauEmb D x.1, (x.2 : ℕ))
      else (conjEmb (DV.tauEmb D x.1), S.Dw.p + S.Dw.q - 1 - x.2) := by
  by_cases h : (x.2 : ℕ) < S.Dw.p
  · rw [rootLetter, dif_pos h, if_pos h]
  · rw [rootLetter, dif_neg h, if_neg h]
end GlobalTheory.RootSum
