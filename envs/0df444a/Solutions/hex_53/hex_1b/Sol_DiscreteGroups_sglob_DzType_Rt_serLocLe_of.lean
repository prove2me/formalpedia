-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Rt.serLocLe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:25.242477+00:00
-- url     : https://prove2.me/submissions/bce5a530-6ea1-4d45-babc-09c9556cb48f

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_f1.hex_2b.Def_Development_DiscreteGroups_GlobalIrreducibility_IneEqOfHasGreenLe
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
import Definitions.hex_11.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_SerLocOfTiesLe
import Theorems.hex_9f.hex_95.Thm_DiscreteGroups_sglob_DzType_Rt_locType_of_tiesLe
import Theorems.hex_e3.hex_49.Thm_GlobalTheory_SerLocal_serLoc
import Theorems.hex_8a.hex_ca.Thm_GlobalTheory_SerSys_Bridge_five_le
import Theorems.hex_40.hex_81.Thm_GlobalTheory_SerSys_LabTie_sysTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.TypeLeaf GlobalTheory.SerSys GlobalTheory.SerSys.Bridge
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.Bridge.factT
namespace DiscreteGroups.sglob.DzType.Rt
theorem _root_.solution (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) (hG : Green)
    (hL : LabTie D L) (hU : IneUnr D) (hC : LocComp D rc) (hP : LabParamLe D.R.nV D L rc) : SerLoc D :=
  have hS : ∀ k, (OfLabel.ofLabel (L k) (five_le D k) hG).IsOf (L k) := fun _ _ _ => rfl
  GlobalTheory.SerLocal.serLoc D _ (hL.sysTie hS) hU (locType_of_tiesLe hL hS hC hP)
end DiscreteGroups.sglob.DzType.Rt
