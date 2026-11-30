-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdx_Kg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:14.362262+00:00
-- url     : https://prove2.me/submissions/b5b1439d-0cac-4272-a1c0-ce10c8eeb838

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Theorems.hex_6d.hex_3d.Thm_PI_MassDataKppVolLemmas_LocIdx_g_ne
import Theorems.hex_52.hex_d4.Thm_PI_MassDataKppVolLemmas_Bridge_tfHom_apply
import Theorems.hex_d5.hex_0c.Thm_PI_MassDataKppVolLemmas_LocIdxLift_Kg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) (p : TypX X) :
    Kgv X.B.I.cm.sig X.B.I.J (lamS X) X.B.g p.1 ⊆
      (LocIdx_Asub X hb hK p : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) := by
  intro y hy
  obtain ⟨x, hxK, hxy⟩ := LocIdxLift_Kg X.B.I hb p.1 X.B.g (LocIdx_g_ne X) y hy
  exact (Subgroup.mem_map (f := (piV X.B.I p.1).comp (tfHom X.B.I hb))).2
    ⟨x, (hL.1 x hxK).1, by rw [MonoidHom.comp_apply, Bridge_tfHom_apply, hxy]⟩
end PI.MassDataKppVolLemmas
