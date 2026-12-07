-- Prove2me | solution 1 for GlobalTheory.LinkKappa.map_ofAdj_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:57:29.36482+00:00
-- url     : https://prove2.me/submissions/978eccee-59e7-48c3-b8e8-54d08c11c9b9

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Theorems.hex_0f.hex_8b.Thm_GlobalTheory_MixModel_map_mul_eq_zero_left
import Theorems.hex_ac.hex_75.Thm_GlobalTheory_MixModel_map_mul_eq_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.LinkKappa
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7}
namespace GlobalTheory.LinkKappa
theorem _root_.solution {B : Type} [CommRing B] (φ : AE D →+* B) (hφ : ∀ z, φ z = 0 → φ (cA D z) = 0)
    (L S : HSp D) {z : Mx D L.rank S.rank} (hz : z.map φ = 0) : (ofAdj L S z).map φ = 0 := by
  have h1 : (adj z).map φ = 0 := by
    funext i j
    exact hφ (z j i) (congrFun (congrFun hz j) i)
  have h2 := map_mul_eq_zero_right φ (giA S) (map_mul_eq_zero_left φ h1 (gA L))
  funext i j
  have h3 : φ ((giA S ⬝ (adj z ⬝ gA L) : Mx D S.rank L.rank) i j) = 0 := congrFun (congrFun h2 i) j
  show φ (incA D (-D.host.xi0⁻¹) * (giA S ⬝ (adj z ⬝ gA L) : Mx D S.rank L.rank) i j) = 0
  rw [map_mul, h3, mul_zero]
end GlobalTheory.LinkKappa
