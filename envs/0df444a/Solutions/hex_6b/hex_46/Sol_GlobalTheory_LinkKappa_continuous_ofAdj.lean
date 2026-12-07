-- Prove2me | solution 1 for GlobalTheory.LinkKappa.continuous_ofAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:57:26.159499+00:00
-- url     : https://prove2.me/submissions/9146db79-4dc5-4f41-b1fb-acc96e70bdfd

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_MixModel_continuous_adj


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
theorem _root_.solution (L S : HSp D) : Continuous (ofAdj L S) := by
  have h1 : Continuous fun z : Mx D L.rank S.rank => (adj z ⬝ gA L : Mx D S.rank L.rank) :=
    continuous_adj.matrix_mul continuous_const
  have h2 : Continuous fun z : Mx D L.rank S.rank => (giA S ⬝ (adj z ⬝ gA L) : Mx D S.rank L.rank) :=
    continuous_const.matrix_mul h1
  exact h2.const_smul (incA D (-D.host.xi0⁻¹))
end GlobalTheory.LinkKappa
