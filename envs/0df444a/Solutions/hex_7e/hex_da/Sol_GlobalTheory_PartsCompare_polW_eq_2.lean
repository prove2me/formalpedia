-- Prove2me | solution 2 for GlobalTheory.PartsCompare.polW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:26.267327+00:00
-- url     : https://prove2.me/submissions/f8864aed-a3db-45af-be46-40e196cb5375

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_94.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BaseSetLabels
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Theorems.hex_20.hex_e5.Thm_GlobalTheory_PartsCompare_dualPoly_map
import Theorems.hex_ec.hex_f0.Thm_GlobalTheory_PartsCompare_dualPoly_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev IsDedekindDomain NumberField Polynomial
open scoped Pointwise
open GlobalTheory GlobalTheory.PartsCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.PartsCompare
theorem _root_.solution (p : Pl0 → D.what₂.LL[X]) {P : Pl0} (hq : A.q P ≠ 0) :
    RealDat.polW (A := A) p P = dualPoly ((A.q P : ℂ) ^ (D.R.r - 1)) (RealDat.polE (A := A) p P) := by
  unfold RealDat.polW RealDat.polE
  rw [dualPoly_comp (pow_ne_zero _ (Nat.cast_ne_zero.2 hq)), dualPoly_map, map_pow, map_natCast, pow_add]
end GlobalTheory.PartsCompare
