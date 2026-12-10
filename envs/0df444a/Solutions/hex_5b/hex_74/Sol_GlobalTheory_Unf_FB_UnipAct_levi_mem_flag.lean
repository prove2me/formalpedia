-- Prove2me | solution 1 for GlobalTheory.Unf.FB.UnipAct.levi_mem_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:27.369651+00:00
-- url     : https://prove2.me/submissions/141fa277-af39-4ce2-95d3-0a21e1782fb0

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePointStatement
import Definitions.hex_c6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharactStatement
import Definitions.hex_35.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleMixedModelValueAtZeroEquivariantStatement
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSchwartzTargetUnipotentConjBesselCharacter
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_MixModel_HypDec_levi_mem_NFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UnipAct
variable {D : D7}
namespace GlobalTheory.Unf.FB.UnipAct
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {u : GL (Fin ρ) (AE D)} (hu : u ∈ UX D ρ) :
    d.levi u ∈ flagN d :=
  d.levi_mem_NFlag hu
end GlobalTheory.Unf.FB.UnipAct
