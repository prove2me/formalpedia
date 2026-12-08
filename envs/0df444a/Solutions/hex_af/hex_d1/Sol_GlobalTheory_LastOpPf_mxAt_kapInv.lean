-- Prove2me | solution 1 for GlobalTheory.LastOpPf.mxAt_kapInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:37.239194+00:00
-- url     : https://prove2.me/submissions/085ffd16-04f0-4d42-b5dd-d922da12ebe2

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Theorems.hex_5d.hex_ca.Thm_GlobalTheory_LastOpPf_mxAt_adj
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_LastOpPf_mxAt_mul_l
import Theorems.hex_97.hex_e7.Thm_GlobalTheory_LastOpPf_mxAt_mul_r
import Theorems.hex_8a.hex_66.Thm_GlobalTheory_LastOpPf_mxAt_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastOpPf
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj starAdj)
variable {D : D7}
namespace GlobalTheory.LastOpPf
theorem _root_.solution {P : Pl D → Prop} {L L'' : HSp D} (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E) (S : HSp D)
    {b : WO L S} (hb : MxAt P b) : MxAt P (kapInv τ S b) :=
  mxAt_mul_l _ (mxAt_smul _ (mxAt_mul_l _ (mxAt_mul_r (mxAt_adj hb) _)))
end GlobalTheory.LastOpPf
