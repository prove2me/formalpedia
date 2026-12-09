-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TupModel.exists_of_lawsT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:04:19.567576+00:00
-- url     : https://prove2.me/submissions/30af9d64-d4c4-492c-a688-f023aebdfebe

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_ee.hex_cc.Thm_GlobalTheory_SeeSaw_TupModel_comm_is
import Theorems.hex_54.hex_0d.Thm_GlobalTheory_SeeSaw_TupModel_tup_is
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_SeeSaw_TupModel_realEq
import Theorems.hex_8a.hex_c0.Thm_GlobalTheory_SeeSaw_TupModel_kerX
import Theorems.hex_32.hex_77.Thm_GlobalTheory_SeeSaw_TupModel_rdX
import Theorems.hex_76.hex_68.Thm_GlobalTheory_SeeSaw_TupModel_perX
import Theorems.hex_88.hex_17.Thm_GlobalTheory_SeeSaw_TupModel_valLastX
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
namespace GlobalTheory.SeeSaw.TupModel
theorem _root_.solution (l : d.LawsT) (hg : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D)
    (hs : GlobalTheory.ChainOnto.ForStep D fun _ _ s s' p => GlobalTheory.Core.Mi.ItSpans s.M s'.M p.It) :
    ∃ (c : Comm D) (t : Tup c), c.Is ∧ t.Is ∧ c.X = D.sp.X ∧ (∀ j, Nonempty (t.Ch j)) ∧ t.cP ≠ 0 ∧ (∀ j, t.cV j ≠ 0 ∧ t.cK j ≠ 0) ∧
      RealEq (fun _ : Unit => t) ∧ KerX (fun _ : Unit => t) ∧ RdX (fun _ : Unit => t) ∧ PerX (fun _ : Unit => t) ∧
      ValLastX fun _ : Unit => t :=
  ⟨comm d l.base, tup d l.base, comm_is d l.base l.topOK hg hs, tup_is d l.base l.stab, rfl, fun _ => ⟨()⟩, one_ne_zero,
    fun _ => ⟨one_ne_zero, one_ne_zero⟩, realEq d _, kerX d _ l.kerLift, rdX d _ l.rdLaw, perX d _ l.perLast l.topOnto,
    valLastX d _ l.valLast⟩
end GlobalTheory.SeeSaw.TupModel
